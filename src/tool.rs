use crate::wire::Res;
use std::io::{ErrorKind, Read};
use std::process::{Command, Output, Stdio};
use std::sync::mpsc;
use std::time::Duration;

/// For tools that only look at this machine.
pub const QUICK: Duration = Duration::from_secs(2);

/// Runs a program and waits no longer than this, since a broken driver, disk or service can keep its own
/// tools waiting for ever. Nothing if this machine does not have the program.
pub fn output(tool: &str, args: &[&str], limit: Duration) -> Res<Option<Output>> {
    let started = Command::new(tool)
        .args(args)
        .env_remove("NOTIFY_SOCKET")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let mut child = match started {
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        started => started?,
    };
    let (mut out, mut err) = (child.stdout.take(), child.stderr.take());
    let (done, said) = mpsc::channel();
    std::thread::spawn(move || {
        let (mut stdout, mut stderr) = (Vec::new(), Vec::new());
        let _ = out.as_mut().map(|o| o.read_to_end(&mut stdout));
        let _ = err.as_mut().map(|e| e.read_to_end(&mut stderr));
        let _ = done.send((stdout, stderr));
    });
    let Ok((stdout, stderr)) = said.recv_timeout(limit) else {
        let _ = child.kill();
        std::thread::spawn(move || child.wait());
        return Err(format!("{tool} does not answer").into());
    };
    Ok(Some(Output {
        status: child.wait()?,
        stdout,
        stderr,
    }))
}

/// What a program prints when it succeeds.
pub fn ask(tool: &str, args: &[&str], limit: Duration) -> Res<Option<String>> {
    let Some(out) = output(tool, args, limit)? else {
        return Ok(None);
    };
    if !out.status.success() {
        let said = String::from_utf8_lossy(&out.stderr);
        return Err(format!("{tool} failed: {}", said.trim()).into());
    }
    Ok(Some(String::from_utf8(out.stdout)?))
}

#[cfg(test)]
mod tests {
    use super::{QUICK, Res, ask};
    use std::time::Duration;

    #[test]
    fn a_tool_may_be_missing_fail_or_hang() -> Res<()> {
        assert_eq!(ask("no-such-tool", &[], QUICK)?, None);
        assert_eq!(ask("echo", &["8"], QUICK)?, Some("8\n".into()));
        assert!(ask("false", &[], QUICK).is_err());
        assert!(ask("sleep", &["60"], Duration::ZERO).is_err());
        Ok(())
    }
}
