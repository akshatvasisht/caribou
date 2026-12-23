use crate::wire::Res;
use serde_json::Value;
use std::net::IpAddr;
use std::process::Command;

/// Who may talk to the coordinator: this machine, and through Tailscale the owner's other devices.
#[derive(Clone)]
pub enum Access {
    ThisMachine,
    Tailscale { owner: u64 },
}

fn tailscale(args: &[&str]) -> Res<Value> {
    let out = Command::new("tailscale").args(args).output();
    let out = out.map_err(|e| format!("tailscale: {e}"))?;
    if !out.status.success() {
        let said = String::from_utf8_lossy(&out.stderr);
        return Err(format!("tailscale {}: {}", args[0], said.trim()).into());
    }
    Ok(serde_json::from_slice(&out.stdout)?)
}

/// Tailscale leaves the list out when it is empty. A tagged machine belongs to nobody.
fn is_tagged(machine: &Value) -> bool {
    machine["Tags"].as_array().is_some_and(|t| !t.is_empty())
}

/// The name a machine's worker must have, since a worker's name has no dashes.
fn worker_name(machine: &Value) -> String {
    let name = machine["Name"].as_str().unwrap_or("");
    name.split('.').next().unwrap_or("").replace('-', "")
}

impl Access {
    pub fn on(address: IpAddr) -> Res<Access> {
        if address.is_loopback() {
            return Ok(Access::ThisMachine);
        }
        let this = tailscale(&["status", "--json", "--peers=false"])?["Self"].take();
        let mine = this["TailscaleIPs"].as_array().into_iter().flatten();
        if !mine
            .filter_map(Value::as_str)
            .any(|ip| ip.parse() == Ok(address))
        {
            return Err("listen must be this machine's own address, local or in Tailscale".into());
        }
        if is_tagged(&this) {
            return Err("the coordinator's machine has a Tailscale tag, so it has no owner".into());
        }
        let owner = this["UserID"].as_u64().ok_or("tailscale gave no owner")?;
        Ok(Access::Tailscale { owner })
    }

    /// What Tailscale knows about a caller. Fails when it cannot say, which is not a refusal.
    pub fn look_up(&self, caller: IpAddr) -> Res<Value> {
        match self {
            Access::ThisMachine => Ok(Value::Null),
            Access::Tailscale { .. } => {
                Ok(tailscale(&["whois", "--json", &caller.to_string()])?["Node"].take())
            }
        }
    }

    /// Why this request is refused, if it is. A worker speaks only for the machine it is on.
    pub fn refusal(&self, caller: &Value, request: &Value) -> Option<String> {
        let Access::Tailscale { owner } = self else {
            return None;
        };
        let shared = caller["Sharer"].as_u64() > Some(0);
        if caller["User"].as_u64() != Some(*owner) || is_tagged(caller) || shared {
            return Some("this is not one of the owner's devices".into());
        }
        let name = worker_name(caller);
        let speaks_for = request["worker"].as_str().unwrap_or(&name);
        (speaks_for != name).then(|| format!("the worker on this machine must be called {name}"))
    }
}
