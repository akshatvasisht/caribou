use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::PathBuf;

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
            Complete(Ended),
            Fail(Failed),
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
            | Request::Complete(Ended { worker, .. })
            | Request::Fail(Failed { worker, .. }) => Some(worker),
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

/// What a worker is answered. One that is not in the pool must join first.
#[derive(Serialize, Deserialize)]
#[serde(untagged)]
pub enum InPool<T> {
    No { join: bool },
    Yes(T),
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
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

/// The code a job runs on, and where its results go.
#[derive(Clone, Serialize, Deserialize)]
pub struct Source {
    pub commit: String,
    pub tree: String,
    pub top: PathBuf,
    pub folder: String,
    pub out: Vec<String>,
    pub resume: Vec<String>,
}

/// The key makes a repeated request the same job, so it cannot run twice.
#[derive(Clone, Serialize, Deserialize)]
pub struct Submit {
    pub request: String,
    pub command: Vec<String>,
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
    #[serde(default = "Mode::up")]
    pub mode: Mode,
}

impl Mode {
    fn up() -> Mode {
        Mode::Up
    }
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
    pub kinds: Vec<String>,
    pub worker_lease: u64,
    pub coordinator_lease: u64,
    pub stop_time: u64,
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
    /// A worker learns the lease when it joins, and the kernel's may have changed since.
    pub lease: u64,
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
    #[serde(default)]
    pub later: bool,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Report {
    pub exit: Option<i64>,
    pub out_of_memory: bool,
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

#[derive(Clone, Serialize, Deserialize)]
pub struct Ended {
    pub worker: String,
    pub job: i64,
    pub attempt: i64,
    #[serde(flatten)]
    pub report: Report,
}

/// An attempt that did not end by itself. `lost` means that its machine was cut off, which is rarely the job's fault.
#[derive(Clone, Serialize, Deserialize)]
pub struct Failed {
    pub worker: String,
    pub job: i64,
    pub attempt: i64,
    pub why: String,
    #[serde(default)]
    pub lost: bool,
    #[serde(flatten)]
    pub measured: Measured,
}

/// `Complete` is a command that ended by itself, whatever its exit code. `Fail` is any other end.
#[derive(Clone)]
pub enum Ending {
    Complete(Ended),
    Fail(Failed),
}

impl From<Ending> for Request {
    fn from(ending: Ending) -> Request {
        match ending {
            Ending::Complete(ended) => Request::Complete(ended),
            Ending::Fail(failed) => Request::Fail(failed),
        }
    }
}

#[derive(Serialize, Deserialize)]
pub struct Accepted {
    pub accepted: bool,
}

impl Ask for Ending {
    type Reply = InPool<Accepted>;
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
pub struct Job {
    pub job: i64,
    pub key: String,
    pub command: Vec<String>,
    pub state: String,
    pub closed: bool,
    pub fails: i64,
    pub submitter: String,
    pub project: String,
    pub source: Option<Source>,
    pub result: Option<String>,
    pub delivered: bool,
    pub machine: Option<String>,
    pub attempt: Option<i64>,
    pub exit: Option<i64>,
    pub last_attempt: Option<String>,
    pub run_ms: Option<i64>,
    pub peak_mb: Option<i64>,
    pub placed_seconds_ago: Option<i64>,
    pub output: Option<PathBuf>,
    pub tail: Option<String>,
}
