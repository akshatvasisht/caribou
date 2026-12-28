---
name: caribou
description: Runs a slow or heavy shell command on the best of the user's machines, so that this one stays free. Use it, instead of running the command directly, for any build, full test suite, benchmark, model training, GPU work or other command that takes about a minute or more or needs much memory, even if the user does not mention it.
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
- **Packages** go into a folder that Git ignores, such as `node_modules` or `.venv`, never into the system. The copy
  keeps it for later jobs. The setup script in `t3.json` installs them, or else the command must. If a copy has
  bad leftovers, change that script, even by a comment: every copy then starts clean.
- **Environment variables are not sent.** Set them in the command: `sh -c 'NAME=value COMMAND'`. Never put a secret
  there, as commands are kept and shown.
- **A new command gets 1 GB of memory** and is stopped if it uses more. Add `--ram-mb N` if it may need more. If it was
  stopped for this, run it again with more memory: the code is not at fault.
- **A command sees no GPU** without `--vram-mb N`, the GPU memory that it needs.
- **Stopping `caribou run` does not stop the job.** `caribou status` lists it, and `caribou attach JOB` follows it
  again.
- **To run tests or other work in parallel,** split it over machines. Here each of 4 jobs takes every fourth test file:
  `caribou run --parts 4 -- sh -c 'pytest $(ls tests/test_*.py | sed -n "{part}~4p")'`

`caribou help run` has the rest.
