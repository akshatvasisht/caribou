use crate::tool::{self, QUICK};
use crate::wire::Res;
use serde::Deserialize;
use serde::de::DeserializeOwned;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpStream};
use std::os::unix::fs::MetadataExt;

#[derive(Clone)]
pub enum Access {
    ThisMachine { owner: u32 },
    Tailscale { owner: u64 },
}

pub enum Caller {
    User(u32),
    Device(Device),
}

#[derive(Deserialize)]
struct Status {
    #[serde(rename = "BackendState")]
    state: String,
    #[serde(rename = "Self")]
    this: ThisDevice,
}

#[derive(Deserialize)]
struct ThisDevice {
    #[serde(rename = "TailscaleIPs")]
    addresses: Vec<IpAddr>,
    #[serde(rename = "UserID")]
    user: u64,
    #[serde(rename = "Tags")]
    tags: Option<Vec<String>>,
}

#[derive(Deserialize)]
struct WhoIs {
    #[serde(rename = "Node")]
    node: Device,
}

#[derive(Deserialize)]
#[serde(rename_all = "PascalCase")]
pub struct Device {
    name: String,
    user: u64,
    tags: Option<Vec<String>>,
    #[serde(default)]
    sharer: u64,
}

impl Device {
    /// The name this machine's worker must have. A worker's name has no dashes, and no machine's has a `_`.
    fn worker_name(&self) -> String {
        self.name.split('.').next().unwrap_or("").replace('-', "_")
    }
}

fn tailscale<T: DeserializeOwned>(args: &[&str]) -> Res<T> {
    let said = tool::ask("tailscale", args, QUICK)?.ok_or("tailscale is not installed")?;
    Ok(serde_json::from_str(&said)?)
}

/// A tagged machine belongs to nobody.
fn is_tagged(tags: Option<&Vec<String>>) -> bool {
    tags.is_some_and(|tags| !tags.is_empty())
}

/// An address as `/proc/net/tcp` writes it: each four bytes as one number of this machine.
fn as_listed(address: SocketAddr) -> String {
    let bytes = match address.ip() {
        IpAddr::V4(ip) => ip.octets().to_vec(),
        IpAddr::V6(ip) => ip.octets().to_vec(),
    };
    let (words, _) = bytes.as_chunks::<4>();
    let words = words
        .iter()
        .map(|w| format!("{:08X}", u32::from_ne_bytes(*w)));
    format!("{}:{:04X}", words.collect::<String>(), address.port())
}

/// The user whose connection goes from one address to the other.
fn user_of(list: &str, from: SocketAddr, to: SocketAddr) -> Option<u32> {
    let (from, to) = (as_listed(from), as_listed(to));
    list.lines().find_map(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        let ours = fields.get(1) == Some(&from.as_str()) && fields.get(2) == Some(&to.as_str());
        ours.then(|| fields.get(7)?.parse().ok())?
    })
}

impl Access {
    pub fn on(address: IpAddr) -> Res<Access> {
        if address.is_loopback() {
            let owner = std::fs::metadata("/proc/self")?.uid();
            return Ok(Access::ThisMachine { owner });
        }
        let Status { state, this } = tailscale(&["status", "--json", "--peers=false"])?;
        if state != "Running" || !this.addresses.contains(&address) {
            return Err(format!("{address} is not this machine's address in Tailscale").into());
        }
        if is_tagged(this.tags.as_ref()) {
            return Err("this machine has a Tailscale tag, so it has no owner".into());
        }
        Ok(Access::Tailscale { owner: this.user })
    }

    /// Without Tailscale the coordinator's address can lead to anyone's machine, and a local one to a program of
    /// another user. Whoever answers there would get the code and have commands run.
    pub fn check_coordinator(stream: &TcpStream) -> Res<()> {
        let (here, coordinator) = (stream.local_addr()?, stream.peer_addr()?);
        let Access::ThisMachine { owner } = Access::on(here.ip())? else {
            return Ok(());
        };
        let (list, anyone): (_, IpAddr) = match here {
            SocketAddr::V4(_) => ("tcp", Ipv4Addr::UNSPECIFIED.into()),
            SocketAddr::V6(_) => ("tcp6", Ipv6Addr::UNSPECIFIED.into()),
        };
        let list = std::fs::read_to_string(format!("/proc/net/{list}"))?;
        if user_of(&list, coordinator, SocketAddr::new(anyone, 0)) != Some(owner) {
            return Err("it belongs to another user".into());
        }
        Ok(())
    }

    /// Fails when nothing can say who the caller is, which is not a refusal.
    pub fn look_up(&self, caller: SocketAddr, here: SocketAddr) -> Res<Caller> {
        match self {
            Access::ThisMachine { .. } => {
                let list = if caller.is_ipv4() { "tcp" } else { "tcp6" };
                let list = std::fs::read_to_string(format!("/proc/net/{list}"))?;
                let user = user_of(&list, caller, here).ok_or("the caller has gone")?;
                Ok(Caller::User(user))
            }
            Access::Tailscale { .. } => {
                let WhoIs { node } = tailscale(&["whois", "--json", &caller.ip().to_string()])?;
                Ok(Caller::Device(node))
            }
        }
    }

    pub fn refusal(&self, caller: &Caller, worker: Option<&str>) -> Option<String> {
        match (self, caller) {
            (Access::ThisMachine { owner }, Caller::User(user)) if user == owner => None,
            (Access::Tailscale { owner }, Caller::Device(device))
                if device.user == *owner
                    && device.sharer == 0
                    && !is_tagged(device.tags.as_ref()) =>
            {
                let name = device.worker_name();
                worker
                    .is_some_and(|worker| worker != name)
                    .then(|| format!("the worker on this machine must be called {name}"))
            }
            (Access::ThisMachine { .. }, _) => Some("this is another user".into()),
            (Access::Tailscale { .. }, _) => Some("this is not one of the owner's devices".into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Access, Caller, user_of};
    use crate::wire::Res;
    use std::net::{TcpListener, TcpStream};
    use std::os::unix::fs::MetadataExt;

    #[test]
    fn only_the_user_who_started_it_is_answered_on_this_machine() -> Res<()> {
        let me = std::fs::metadata("/proc/self")?.uid();
        for address in ["127.0.0.1:0", "[::1]:0"] {
            let listener = TcpListener::bind(address)?;
            let caller = TcpStream::connect(listener.local_addr()?)?;
            let access = Access::on(listener.local_addr()?.ip())?;
            let seen = access.look_up(caller.local_addr()?, listener.local_addr()?)?;
            assert!(matches!(seen, Caller::User(user) if user == me));
            assert_eq!(access.refusal(&seen, None), None);
            assert!(access.refusal(&Caller::User(me + 1), None).is_some());
        }
        let list = "sl local_address rem_address st queue when retry uid
            0: 0100007F:9C40 0100007F:1D2A 01 0:0 0:0 0 1001 0 0";
        let (from, to) = ("127.0.0.1:40000".parse()?, "127.0.0.1:7466".parse()?);
        assert_eq!(user_of(list, from, to), Some(1001));
        assert_eq!(user_of(list, to, from), None);
        Ok(())
    }

    #[test]
    fn only_the_owners_own_devices_are_answered_and_each_for_itself() -> Res<()> {
        let access = Access::Tailscale { owner: 7 };
        for (device, answered) in [
            (r#"{"Name": "my-pc.example.ts.net.", "User": 7}"#, true),
            (
                r#"{"Name": "my-pc.example.ts.net.", "User": 7, "Tags": []}"#,
                true,
            ),
            (r#"{"Name": "my-pc.example.ts.net.", "User": 8}"#, false),
            (
                r#"{"Name": "my-pc.example.ts.net.", "User": 7, "Tags": ["tag:x"]}"#,
                false,
            ),
            (
                r#"{"Name": "my-pc.example.ts.net.", "User": 7, "Sharer": 8}"#,
                false,
            ),
        ] {
            let caller = Caller::Device(serde_json::from_str(device)?);
            assert_eq!(
                access.refusal(&caller, None).is_none(),
                answered,
                "{device}"
            );
            assert_eq!(access.refusal(&caller, Some("my_pc")).is_none(), answered);
            assert!(access.refusal(&caller, Some("mypc")).is_some());
        }
        Ok(())
    }
}
