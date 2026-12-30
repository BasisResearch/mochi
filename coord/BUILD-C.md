# Build C at 2237

aws-dev, 32 CPUs, load 138–157 at start and finish, LEAN_NUM_THREADS=4.
Cold Lean 4.34.1 default libraries took 879.49 s wall, 1459 s user and 891 s system.
Lake built 957 modules. The statement check needs 133 more. Adding them took
770 s, including 620 s in Search.Check evaluating 300 cases (zero mismatches).
Keep that coverage when scheduling. Native linking and regressions are separate.

Lake imports gave 2,338 edges, 152 levels, peak level 20 and maximum antichain 134.
Rounded Lake job times gave 3,020 module-seconds and a 579 s longest path through
145 modules. That limits average parallelism to about 5.2 on this run. Schedule
by remaining path cost. CliProof (34 s, 531 downstream modules) precedes
Remote.Idem, Daemon, Rix and Flat. LandRead took 28 s and LocalRefreshPair 39 s.
Git.Hash.Vectors (77 s, kernel decide), BootAnc (41 s) and Forge.Tests (30 s,
mostly interpretation) were off that path. The copied DaemonF/DaemonRd proofs
also sat off it. Their entire modules cost 6.7 and 5.8 s.

| Proof change | Median user seconds before → after |
| --- | --- |
| LocalRefreshPair handles refresh before trying reflexivity | 31.48 → 1.21 |
| ReplanAlign uses congruence for filterMap and flatMap directly | 29.01 → 1.11 |
| HeadCk reduces the projections and empty cases explicitly | 20.10 → 2.33 |
| HeadCkW exposes ckSrc when applying ckText | 11.58 → 0.60 |

Three interleaved runs with tools/proof_census.py, one thread, same compiled
imports, async off. HeadCk now imports LogF directly. Flat enters at HeadCkW.
This cut the six-module rebuild median from 55.68 to 51.17 s in isolation.
Reweighting the original DAG with the four rebuilt jobs gives 533 s, a modeled
46 s path saving. Other host load varied. The changes remove one 2M heartbeat
override. No statement or production build setting changed.

Lean 4.37.1 needs proof repairs and a decision on generic pointer equality.
The first build stopped with six diagnostics in four files. Across later
modules, 20 original diagnostics in ten files include cascades. Ten concern
the Lean pointer API, four rewrites under let bindings, four simp/tactic
changes, and a timeout plus its dependent error. No package dependencies.
The scratch port uses structural equality for the polymorphic list and tree.
Benchmark the runtime cost before upgrading. Keep the pin for now.

Scratch evidence on aws-dev is under ~/tmp/mochi-build-c-astra. The TLC
Checkpoint model checks only the four-module dependency order, two workers,
one possible loss and weak step fairness. All 34 states passed readiness,
deadlock and completion checks. Ready.lean proves dependency readiness and
exclusion in Veil with arbitrary graphs and losses. Neither checks the fleet
scheduler or artifact store. No protocol changes here.
