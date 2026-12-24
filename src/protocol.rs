use crate::wire::SECOND_MS;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::PathBuf;

pub const PART: &str = "{part}";

/// A job's number, then the attempt's.
pub type Attempt = (i64, i64);

/// Ties each request to its reply, so that both ends are checked when they are built.
pub trait Ask: Clone + Into<Request> {
    type Reply: Serialize + DeserializeOwned;
}

macro_rules! requests {
    ($($kind:ident => $reply:ty,)*) => {
        #[derive(Clone, Serialize, Deserialize)]
        #[serde(tag = "do", rename_all = "lowercase")]
        pub enum Request {
            $($kind($kind),)*
        }
        $(
            impl From<$kind> for Request {
                fn from(request: $kind) -> Request {
                    Request::$kind(request)
                }
            }
            impl Ask for $kind {
                type Reply = $reply;
            }
        )*
    };
}

requests! {
    Submit => Submitted,
    Cancel => Cancelled,
    Status => Shown,
    Follow => Option<Followed>,
    Delivered => Done,
    Forget => Done,
    Join => Joined,
    News => Heard,
    Renew => InPool<Assigned>,
    Output => InPool<Stored>,
    Ended => InPool<Accepted>,
    Save => Saved,
    Load => Loaded,
    Git => Done,
}

impl Request {
    pub fn worker(&self) -> Option<&str> {
        match self {
            Request::Join(Join { worker, .. })
            | Request::News(News { worker, .. })
            | Request::Renew(Renew { worker, .. })
            | Request::Output(Output { worker, .. })
            | Request::Save(Save { worker, .. })
            | Request::Ended(Ended { worker, .. }) => Some(worker),
            Request::Submit(_)
            | Request::Cancel(_)
            | Request::Status(_)
            | Request::Follow(_)
            | Request::Delivered(_)
            | Request::Forget(_)
            | Request::Load(_)
            | Request::Git(_) => None,
        }
    }
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Done {}

/// Nothing for a worker that is not in the pool, which must join first.
pub type InPool<T> = Option<T>;

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Amounts {
    pub cores: u64,
    pub ram_mb: u64,
    pub vram_mb: u64,
    pub local: u64,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Needs {
    pub cores: Option<u64>,
    pub ram_mb: Option<u64>,
    pub vram_mb: Option<u64>,
    pub paths: Vec<String>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Source {
    pub commit: String,
    pub tree: String,
    pub top: PathBuf,
    pub folder: String,
    pub out: Vec<String>,
    pub resume: Vec<String>,
}

/// Parts are saved with the same command, so that they learn from each other's runs.
pub fn fill_in(text: &str, part: Option<u32>) -> String {
    match part {
        Some(part) => text.replace(PART, &part.to_string()),
        None => text.into(),
    }
}

/// The key makes a repeated request the same job, so it cannot run twice.
#[derive(Clone, Serialize, Deserialize)]
pub struct Submit {
    pub request: String,
    pub command: Vec<String>,
    pub part: Option<u32>,
    pub needs: Needs,
    pub submitter: String,
    pub project: String,
    pub source: Option<Source>,
    pub on: Option<String>,
}

#[derive(Serialize, Deserialize)]
pub struct Submitted {
    pub job: i64,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Cancel {
    pub job: i64,
}

#[derive(Serialize, Deserialize)]
pub struct Cancelled {
    pub cancelled: bool,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Forget {
    pub machine: String,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Delivered {
    pub job: i64,
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Mode {
    Up,
    OwnerBusy,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Join {
    pub worker: String,
    pub joins: i64,
    pub capacity: Amounts,
    pub mode: Mode,
}

/// `Again` gives the number that the next join must have.
#[derive(Serialize, Deserialize)]
#[serde(untagged)]
pub enum Joined {
    Again { joins: i64 },
    Yes { config: Config },
}

#[derive(Clone, Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Config {
    pub worker_lease: u64,
    pub coordinator_lease: u64,
    pub stop_time: u64,
    pub hang_limit: u64,
    pub heartbeat: u64,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Load {
    pub job: i64,
}

/// The saved progress follows, if there is any.
#[derive(Serialize, Deserialize)]
pub struct Loaded {
    pub bytes: Option<u64>,
}

/// The progress follows once this is answered, and then a second answer says if it was saved.
#[derive(Clone, Serialize, Deserialize)]
pub struct Save {
    pub worker: String,
    pub job: i64,
    pub attempt: i64,
    pub bytes: u64,
    #[serde(skip)]
    pub received: PathBuf,
}

#[derive(Serialize, Deserialize)]
pub struct Saved {
    pub saved: bool,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Git {
    pub service: String,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Usage {
    pub busy_percent: u64,
    /// What programs outside the pool leave.
    pub ram_for_jobs_mb: u64,
    pub disk_free_mb: u64,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Renew {
    pub worker: String,
    pub running: Vec<Attempt>,
    pub load: Option<Usage>,
}

#[derive(Serialize, Deserialize)]
pub struct Assigned {
    pub jobs: Vec<Order>,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Order {
    pub job: i64,
    pub attempt: i64,
    /// How long after asking the worker must stop it, unless a newer answer says otherwise.
    pub lease: u64,
    pub command: Vec<String>,
    pub project: String,
    pub source: Option<Source>,
    pub booked: Amounts,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Output {
    pub worker: String,
    pub job: i64,
    pub attempt: i64,
    pub at: u64,
    pub text: String,
}

#[derive(Serialize, Deserialize)]
pub struct Stored {
    pub later: bool,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Report {
    /// Nothing if it was stopped for using more memory than it booked.
    pub exit: Option<i64>,
    pub result: Option<String>,
    #[serde(flatten)]
    pub measured: Measured,
}

#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Measured {
    pub run_ms: Option<u64>,
    pub cpu_ms: Option<u64>,
    pub peak_mb: Option<u64>,
    pub busy_percent: Option<u64>,
}

/// `Complete` is a command that ended by itself, whatever its exit code. `Fail` is any other end, and `lost`
/// means that its machine was cut off, which is rarely the job's fault.
#[derive(Clone, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "camelCase")]
pub enum Outcome {
    Complete(Report),
    Fail {
        why: String,
        lost: bool,
        #[serde(flatten)]
        measured: Measured,
    },
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Ended {
    pub worker: String,
    pub job: i64,
    pub attempt: i64,
    #[serde(flatten)]
    pub outcome: Outcome,
}

#[derive(Serialize, Deserialize)]
pub struct Accepted {
    pub accepted: bool,
}

/// Held open until the worker's jobs are no longer the ones it has seen, or a job needs a path it has not
/// looked for.
#[derive(Clone, Serialize, Deserialize)]
pub struct News {
    pub worker: String,
    pub seen: Option<Vec<Attempt>>,
    pub paths: BTreeMap<String, bool>,
}

#[derive(Serialize, Deserialize)]
pub struct Heard {
    pub seen: Vec<Attempt>,
    pub look_for: Vec<String>,
}

/// Held open until the job has changed since what this says. The answer is empty if nothing did.
#[derive(Clone, Serialize, Deserialize)]
pub struct Follow {
    pub job: i64,
    pub key: Option<String>,
    pub attempt: Option<i64>,
    pub at: u64,
    pub state: Option<String>,
}

#[derive(Serialize, Deserialize)]
pub struct Followed {
    #[serde(flatten)]
    pub job: Job,
    pub at: u64,
    pub text: String,
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Status {
    pub job: Option<i64>,
}

#[derive(Serialize, Deserialize)]
pub struct Shown {
    pub nodes: Vec<Machine>,
    pub jobs: Vec<Job>,
    pub notes: Vec<String>,
    pub full: bool,
}

#[derive(Serialize, Deserialize)]
pub struct Machine {
    pub name: String,
    pub mode: String,
    pub lends: Amounts,
    pub resting: bool,
    pub load: Option<Usage>,
    pub heard_seconds_ago: Option<u64>,
}

#[derive(Serialize, Deserialize)]
pub struct PastAttempt {
    pub attempt: i64,
    pub machine: String,
    pub how: String,
    pub exit: Option<i64>,
    pub run_ms: Option<i64>,
    pub peak_mb: Option<i64>,
}

impl std::fmt::Display for PastAttempt {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let took = self.run_ms.map(|ms| ms / SECOND_MS as i64);
        let took = took.map(|seconds| format!(" after {seconds} s"));
        let exit = self.exit.map(|code| format!(", exit code {code}"));
        let more: String = [took, exit].into_iter().flatten().collect();
        write!(f, "{}{more}", self.how)
    }
}

#[derive(Serialize, Deserialize)]
pub struct Job {
    pub job: i64,
    pub key: String,
    pub command: Vec<String>,
    pub state: String,
    pub closed: bool,
    pub submitter: String,
    pub project: String,
    pub source: Option<Source>,
    pub result: Option<String>,
    pub delivered: bool,
    pub attempts: Vec<PastAttempt>,
    /// The one placed now, else the last that ended.
    pub attempt: Option<i64>,
    pub placed_seconds_ago: Option<i64>,
    pub output: Option<PathBuf>,
    pub tail: Option<String>,
}
