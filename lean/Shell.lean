/-!
# Machine agent: designs to lift from HTCondor

HTCondor is mostly C++ under Apache 2.0. Copy how these four work and write fresh code. None of
this is proved. It is mechanism that the kernel assumes works.

1. Owner detection. No keyboard or mouse input plus low CPU load, held for some minutes, means the
   machine is free. Decide it on the machine itself so it never depends on the network.
2. Vacate ladder: suspend, then checkpoint and exit, then kill at a deadline. The deadline must be
   enforced. It is `Config.stopTime`, and the hand-over proof relies on it.
3. Checkpoint and restart. Interval from `Ckpt.young_daly_first_order`. Resume when the job is
   placed again.
4. File transfer for job inputs, outputs and checkpoints. Restartable, checked by hash, limited in
   bandwidth.

Skip: ClassAds and matchmaking, the negotiator and collector daemons, fair-share between users, and
its scheduling policy.
-/
