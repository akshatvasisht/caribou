---
name: caribou
description: Runs shell commands on whichever of the user's machines suits them best, using the caribou command. Use for builds, full test suites, benchmarks, model training, GPU work, or any command that is slow or needs a lot of memory, and when the user mentions caribou or running something on another machine.
---

Put `caribou run --` before the command. It sends the current code, uncommitted changes included, and shows the
output. Run quick commands, and ones that change this machine or need its running services, directly instead.

- **For `&&`, `|`, `>` or `cd`,** use `caribou run -- sh -c '...'`. Otherwise what follows runs on this machine.
- **Files Git ignores are not sent.** Name what the command reads with `--in PATH`, or let the setup script in the
  project's `t3.json` make it. That runs once in each copy of the project. After changing dependencies, install them
  in the command: `caribou run -- sh -c 'npm ci && npm test'`.
- **Large datasets and models stay out of the project,** at the same full path on each machine that has them. Give
  that path with `--in` and use it in the command. The job then runs only where it exists, and `caribou status` says
  so if no machine has it.
- **Environment variables are not sent.** Put them in the command: `caribou run -- env NAME=value COMMAND`. Never put
  a secret there: commands are kept and shown in `caribou status`. Read it from a file on the machine.
- **Errors and output come back together,** both on standard output. To read only the end, add `2>&1 | tail -c 4000`:
  the last line has the exit code. `caribou status JOB` shows the end again.
- **Nothing comes back unless named:** `--out PATH` for each file or folder it makes.
- **Exit code 125 is not the command's.** The code may be fine: read the reason Caribou printed. If it was memory,
  run again with a higher `--ram-mb`.
- **Stopping `caribou run` does not stop the job.** Use `caribou attach JOB` to follow it again, not a second `run`,
  or `caribou cancel JOB` to stop it.
- **Work that divides into independent parts,** such as a slow test suite, runs on several machines at once:
  `caribou run --parts 4 --out report -- pytest --splits 4 --group {part} --junitxml=report/{part}.xml`. The command
  must do only its share, and each result needs `{part}` in its name. Not worth it for parts of a few seconds. To
  run one part again, write its number and leave out `--parts`.
- **Long jobs that save their progress:** add `--resume PATH`. The command must continue from that path if it
  exists, and write each save under another name before renaming it.

`caribou help` has the rest.
