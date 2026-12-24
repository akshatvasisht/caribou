---
name: dhole
description: Runs shell commands on whichever of the user's machines suits them best, using the dhole command. Use for builds, full test suites, benchmarks, model training, GPU work, or any command that is slow or needs a lot of memory, and when the user mentions dhole or running something on another machine.
---

Put `dhole run --` before the command. It sends the current code, uncommitted changes included, and shows the
output. Run quick commands, and ones that change this machine or need its running services, directly instead.

- **Ignored files are not sent.** Whatever the command needs from them must come from the project's setup script.
- **Environment variables are not sent.** Put them in the command: `dhole run -- env NAME=value COMMAND`.
- **Errors and output come back together,** both on standard output.
- **Nothing comes back unless named:** `--out PATH` for each file or folder it makes.
- **Exit code 125 is not the command's.** The code may be fine: read the reason Dhole printed. If it was memory,
  run again with a higher `--ram-mb`.
- **Stopping `dhole run` does not stop the job.** Use `dhole attach JOB` to follow it again, not a second `run`,
  or `dhole cancel JOB` to stop it.
- **Long jobs that save their progress:** add `--resume PATH`. The command must continue from that path if it
  exists, and write each save under another name before renaming it.

`dhole help` has the rest.
