use crate::protocol::{Amounts, Attempt, Config, Ended, Mode, Needs};
use crate::wire::{Res, TIMEOUT};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::io::{BufRead, BufReader, Write};
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::path::PathBuf;
use std::process::{Child, Command};
use std::time::Duration;

const ANSWERS_IN: Duration = Duration::from_secs(2);
const TRIES: u32 = 2;
const _: () = assert!(ANSWERS_IN.as_millis() * (TRIES as u128) < TIMEOUT.as_millis());

/// The kernel gets back exactly what it gave, so a part that is not known here must not be dropped.
#[derive(Clone, Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct State {
    pub nodes: Vec<Node>,
    pub queue: Vec<Spec>,
    pub alloc: Vec<Alloc>,
    pub next: i64,
    pub clock: u64,
}

impl State {
    /// The clock moves with every event.
    pub fn same_but_for_the_clock(&self, other: &State) -> bool {
        (&self.nodes, &self.queue, &self.alloc, self.next)
            == (&other.nodes, &other.queue, &other.alloc, other.next)
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Node {
    pub id: i64,
    pub cap: Amounts,
    pub mode: Mode,
    pub speed: u64,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Spec {
    pub id: i64,
    pub demand: Amounts,
    pub each: Amounts,
    pub attempts: i64,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Part {
    pub node: i64,
    pub demand: Amounts,
    pub deadline: u64,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Alloc {
    pub spec: Spec,
    pub since: u64,
    pub parts: [Part; 1],
}

impl Alloc {
    pub fn attempt(&self) -> Attempt {
        (self.spec.id, self.spec.attempts)
    }
    pub fn node(&self) -> i64 {
        self.parts[0].node
    }
}

#[derive(Serialize)]
#[serde(tag = "type", rename_all = "camelCase")]
pub enum Event {
    Submit {
        job: i64,
        wish: Wish,
        named: Option<i64>,
    },
    Cancel {
        job: i64,
    },
    Join {
        node: Node,
    },
    Leave {
        node: i64,
    },
    Renew {
        node: i64,
        running: Vec<Attempt>,
    },
    Fill {
        facts: Facts,
    },
    #[serde(untagged)]
    End(Ended),
}

#[derive(Serialize)]
pub struct Wish {
    pub given: Needs,
    pub least: Amounts,
    pub learned: Amounts,
    pub each: Amounts,
    pub only: Option<Vec<i64>>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Facts {
    pub asks: Vec<Waiting>,
    pub going: Vec<Going>,
    pub seen: Vec<Seen>,
    pub drained: Vec<i64>,
    pub trouble: Vec<(i64, (i64, i64))>,
    pub step: u64,
    pub least_disk: u64,
    pub patience: u64,
    pub pause: u64,
    pub too_many: u64,
    pub most_lost: u64,
    pub rest: u64,
}

#[derive(Serialize)]
pub struct Waiting {
    pub job: i64,
    pub who: i64,
    pub submitted: i64,
    pub only: Option<Vec<i64>>,
    pub failures: Vec<Failure>,
    pub erred: Vec<i64>,
    pub runs: Vec<(i64, Vec<u64>)>,
}

#[derive(Serialize)]
pub struct Failure {
    pub node: i64,
    pub time: i64,
    pub lost: bool,
}

#[derive(Serialize)]
pub struct Going {
    pub job: i64,
    pub who: i64,
    pub placed: u64,
    pub runs: Vec<u64>,
}

#[derive(Serialize)]
pub struct Seen {
    pub node: i64,
    pub quiet: u64,
    pub busy: u64,
    pub ram: Option<u64>,
    pub disk: Option<u64>,
}

#[derive(Serialize)]
struct Step<'a> {
    now: u64,
    state: &'a State,
    event: &'a Event,
}

#[derive(Deserialize)]
pub struct Decision {
    pub state: State,
    pub closed: Vec<i64>,
    pub expired: Vec<i64>,
    #[serde(flatten)]
    pub told: Option<Told>,
}

#[derive(Clone, Default, Deserialize)]
pub struct Told {
    pub waiting: Vec<(i64, Why)>,
    pub resting: Vec<i64>,
    pub silent: Vec<i64>,
}

#[derive(Clone, Copy, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Shut {
    Drained,
    Owner,
    Silent,
    Memory,
    Disk,
}

#[derive(Clone, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Why {
    TooBig,
    Pausing,
    Room,
    Next(i64),
    Behind(i64),
    Shut(Vec<(i64, Shut)>),
}

const SOURCE: &str = concat!(
    include_str!("../lean/Kernel.lean"),
    include_str!("../lean/Order.lean"),
    include_str!("../lean/Config.lean"),
    include_str!("../lean/Main.lean")
);

pub struct Kernel {
    path: PathBuf,
    process: Option<(Child, BufReader<UnixStream>)>,
}

impl Kernel {
    pub fn new(path: PathBuf) -> Kernel {
        Kernel {
            path,
            process: None,
        }
    }

    /// A kernel from another version could refuse every job, or go by other rules.
    pub fn config(&mut self) -> Res<Config> {
        let reply: Value = self.ask(&serde_json::json!({"config": true}))?;
        if reply["source"] != SOURCE {
            return Err(format!(
                "{} is from another version than this program: build and install both again",
                self.path.display()
            )
            .into());
        }
        Ok(serde_json::from_value(reply)?)
    }

    pub fn step(&mut self, now: u64, state: &State, event: &Event) -> Res<Decision> {
        self.ask(&Step { now, state, event })
    }

    fn ask<T: DeserializeOwned>(&mut self, request: &impl Serialize) -> Res<T> {
        let line = serde_json::to_string(request)? + "\n";
        let mut tries = 1;
        let reply = loop {
            match self.exchange(&line) {
                Ok(reply) => break reply,
                Err(e) => {
                    self.stop();
                    if tries == TRIES {
                        return Err(e);
                    }
                    tries += 1;
                }
            }
        };
        match reply["error"].as_str() {
            Some(e) => Err(format!("kernel: {e}").into()),
            None => Ok(serde_json::from_value(reply)?),
        }
    }

    fn exchange(&mut self, line: &str) -> Res<Value> {
        if self.process.is_none() {
            let (ours, theirs) = UnixStream::pair()?;
            ours.set_read_timeout(Some(ANSWERS_IN))?;
            ours.set_write_timeout(Some(ANSWERS_IN))?;
            let child = Command::new(&self.path)
                .stdin(OwnedFd::from(theirs.try_clone()?))
                .stdout(OwnedFd::from(theirs))
                .spawn()
                .map_err(|e| format!("{}: {e}", self.path.display()))?;
            self.process = Some((child, BufReader::new(ours)));
        }
        let (_, link) = self.process.as_mut().ok_or("kernel")?;
        link.get_mut().write_all(line.as_bytes())?;
        let mut reply = String::new();
        link.read_line(&mut reply)
            .map_err(|e| format!("the kernel did not answer: {e}"))?;
        Ok(serde_json::from_str(&reply)?)
    }

    fn stop(&mut self) {
        if let Some((mut child, ..)) = self.process.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}
