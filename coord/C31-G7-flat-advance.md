# Complete incremental historical flat-table advancement

P5 owns the pure per-landing updater; Gates owns persistence and its shell
integration. The shared line table remains `TabI`, keyed on the historical
change, independently of `headIs`.

`FlatIncremental.lean` reuses an old positive entry when the current last
landing has exactly the previous landing as its parent and does not write
that file. Missing entries, changed files, other ancestry and failed frame
checks use the original reader. The result traverses the canonical current
live-file order, including new files and excluding removed files. This makes
the complete map equal to `buildFlatTab`, including its insertion order.
The older `stepParentRd` traverses only existing positive entries: its sparse
`TabI.OK` result is safe for consumers, but is not this complete batch table.

`incrementalFlatFile_eq`, `buildFlatIncrementalFiles_eq`,
`buildFlatIncremental_eq` and `buildFlatIncrementalKeys_eq` identify the new
reads/builders with the old functions. `advanceFlatIncremental_eq` targets
the old complete builder, rather than asserting a false equality with the
older sparse advance. `advanceFlatIncremental_ok` supplies the existing
consumer contract. Existing load/invariant/read agreement and key-cache
validity suffice; the old table needs only `TabI.OK`, including a sparse or
empty map. No new store-health or hash-injectivity premise is introduced.

A separately certified historical file order can avoid rebuilding the tree
as well. `flatFilesIncremental_eq` reuses that order on an unchanged-tree
one-parent landing; `flatFilesRd_extend` carries it across append.
`buildFlatIncrementalMemo_eq` identifies both outputs exactly with
`(buildFlatTab R n, flatFilesRd R n)`. The order is an optional in-memory
input, not a required new persistence format. Gates may retain ordered
historical inode/path rows and project their inodes. An exact-store merged
head cache cannot be substituted for that historical order without a
view-equality proof. Same-base cache hits can be kept directly by the shell.

All ten printed proof dependencies are standard (`propext`,
`Classical.choice`, `Quot.sound`). Every prior statement/spec remains
unchanged. No existing definition is edited, no compiler substitution is
added, and this change introduces no trusted I/O. Gates owns wiring the
persisted table to these functions. P5's earlier duplicate persistence
prototype has been retired outside public source and is not part of this
change.

Validation at base1251: native shipping targets1334 jobs and normal build
pass, elaborated statement gate protects9049 old theorems and173 specs with
exact unchanged meanings, no_sorry_text0, TCB91entries/110files unchanged.
All eleven isolated loaded/mapped runtime suites pass; private shell copies
change only root/port, preserving original assertions. The native differential
has18 cases covering additions, removal, sparse caches, a fork, a merge and
headIs=none. Mismatches0. Three mapped copy differentials also pass with exact complete-table equality,
including insertion order, and unchanged raw object/log hashes:

| Genuine store / last change | Batch | Incremental lines | With optional file order |
| --- | ---: | ---: | ---: |
| Full production1175, deps[1172,1173,1174] | 5.812s | 6.442s | 6.980s |
| Production prefix1172, deps[1171] | 5.870s | 1.285s | 1.919s |
| Full Cove16894, deps[16893] | 6.820s | 0.780s | 1.018s |

The full production store exercises the safe multi-parent fallback; it shows
no improvement and is reported as such. The linear production store is the
actual original log byte prefix through1172, prepared on a scratch copy and
checked byte-for-byte before measuring; the objects are intact. No reader
was manufactured by changing its main array. Production's headIs remains
none in both cases. New files are present:2418->2420 on the linear prefix,
2419->2423 on the merge; Cove1268->1271. Every map entry/order matches the
batch builder, mismatches0. Both final linear cases write the tree, so the
optional historical-order shortcut correctly misses; its unchanged-tree
branch is exercised by the small fixture. Timing is one pass per variant,
with old-table preparation outside the term timer, not an isolated restart
measurement. The copied full production store has1175 landings, not the
current production head.

The complete oracle process includes cold table/old-prefix construction.
Its peak is2,379,520KiB on the full production store, 2,358,976KiB on
the production prefix, and 766,788KiB on Cove. These are not warm
incremental peaks or a sub1GB claim. No production store/process changed.
No new daemon/CLI hook is introduced here; full wire/boot improvements are
for Gates's persistence integration to measure. The producer's exact
value equality preserves existing consumers without changing their contracts.

The final native driver is
`/tmp/flat-p5-advance-final1251-bin/flatcheck`, SHA256
`2cc98dd8013e811b2d345f1bc98a552989b41598ec3566dc36caae93a432db37`.
The earlier full-production run used the same producer and a driver before
the prefix-preparation command was added (SHA recorded in the JSON).
All runs were serialized under both shared fleet memory locks.

Full evidence: `coord/C31-G7-flat-advance-evidence.json`.
