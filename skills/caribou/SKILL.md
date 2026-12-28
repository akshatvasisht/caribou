---
name: caribou
description: Builds, full test suites, benchmarks, model training, GPU jobs, slow or memory-heavy commands. Runs them on the best of the user's machines instead of directly.
---

Put `caribou run --` before the command, for example:

```
caribou run --in .env --out dist -- sh -c 'npm test && npm run build' | tail -c 4000
```

The command runs in a copy of the project as it is now, uncommitted changes included. Run quick commands, servers, and
commands that change this machine directly instead.

- **Files that Git ignores are not in the copy.** Name those that the command reads with `--in`, and those that it
  makes with `--out` to get them back.
- **Data outside the project is not sent.** Name its full path with `--in`: only machines that have it are used.
  Its content is not compared, so give changed data a new name.
- **Packages** go into a folder that Git ignores, such as `node_modules` or `.venv`, never into the system. The copy
  keeps it for later jobs. A setup script in the project's `t3.json` installs them, or else the command must:
  `{"scripts": [{"name": "Setup", "command": "npm ci", "runOnWorktreeCreate": true}]}`. If a copy has bad leftovers,
  change that script, even by a comment: every copy then starts clean.
- **Environment variables are not sent.** Set them in the command: `sh -c 'NAME=value COMMAND'`. Never put a secret
  there, as commands are kept and shown.
- **A new command gets 1 GB of memory** and is stopped if it uses more. Add `--ram-mb N` if it may need more.
- **A command sees no GPU** without `--vram-mb N`. That is booked but not enforced: using more can make others fail.
- **Docker containers** do not obey the job's limits. Use `docker run --init` without `-d`, so that they stop with the
  job.
- **Stopping `caribou run` does not stop the job.** `caribou attach JOB` follows it again.
- **To split work over machines,** use `--parts`. Here each of 4 jobs takes every fourth test file:
  `caribou run --parts 4 -- sh -c 'pytest $(ls tests/test_*.py | sed -n "{part}~4p")'`

`caribou help run` has the rest.
