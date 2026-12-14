# Non-empty Bob resolve confirmation

Bob's non-empty side survives the client-ux findings 7–9 sequence on source
head 1185, also the code at head 1186 (1186 changed only board items). Both
`mochi` and `mochid` were rebuilt locally from that head. These are private
scratch-repository correctness tests, not production requests or timings.

The available board item and notes record the outcomes rather than a complete
shell transcript. The regression follows their operation order explicitly:

1. Initialize a store and snapshot `a.txt` containing `base\n` as change 1.
2. Create Alice and Bob with `workspace new NAME --base head`, before either
   lands. Write `alice\n` in Alice's file and **non-empty `bob\n`** in Bob's.
3. Land Alice (change 2), then Bob (change 3, exit 3, conflicted).
4. Run `resolve FID L3 --workspace bob` before refresh. Leave Bob's original
   bytes intact: do not empty or amend the file. The text and JSON attempts
   both exit 5 and change neither the store nor any workspace file. No flag
   is added.
5. Run `refresh bob`. The working file selects Alice's side, while the side
   directory contains all three exact byte strings below. A repeated refresh
   retains Bob's recovery copy.
6. Write Bob's original bytes back to the working file, resolve the same file
   and landing IDs, and refresh. Both IDs close; the working file still
   contains exactly `bob\n`.

| File immediately after the first refresh | Bytes |
|---|---|
| `a.txt` | `alice\n` |
| `.mochi/conflicts/a.txt.2` | `alice\n` |
| `.mochi/conflicts/a.txt.3` | `bob\n` |
| `.mochi/conflicts/a.txt.workspace-3` | `bob\n` |

`FID` is read from `conflicts --json`, not guessed: F1 in the single-file
fixture, F2 for the nested path, and F4 in a separate two-file probe. An
earlier board assumption that adding README would produce F2 was incorrect.
The nested binary variant uses Bob bytes `62 6f 62 00 ff 0a`, including NUL
and invalid UTF-8, and checks them without decoding.

The new `nonempty` case is part of the default suite in
`tools/remote/resolve_atomic_test.py`. Unlike the earlier `failed` case it
does not amend Bob before the rejected resolve. Unlike the earlier `sides`
case it tries the rejected resolve before refresh and ultimately selects
Bob's own version, rather than a merged version. Each run checks both the
numbered versions and the exact workspace recovery copy.

```sh
python3 tools/remote/resolve_atomic_test.py --case nonempty --mode local
python3 tools/remote/resolve_atomic_test.py --case nonempty --mode loaded
python3 tools/remote/resolve_atomic_test.py --case nonempty --mode mapped
python3 tools/remote/resolve_atomic_test.py --case nonempty --mode socket
```

The complete suite, including all eight cases, passed in all four modes,
both plain and `--binary --nested`: 140 checks per run, 1,120 total,
`mismatches 0`. The native build (1,205 jobs), default `nice lake build`
(614 jobs), text scanner (0 found), TCB check and board check passed.

No implementation, spec definition, theorem statement, assumption or TCB
entry changes in this follow-up. The admission and byte-preservation proofs
from 1176 remain the implementation's justification.

For provenance, the separate two-file probe also ran on unchanged source
1163. Its failed resolve incorrectly committed change 4, as already reported,
but after refresh **both** numbered Alice and Bob sides existed. Thus the
original observation of only `a.txt.2` and lost non-empty Bob content remains
unreproduced; this evidence does not claim to have reproduced that old loss.
The head probe rejects that premature resolve without committing and retains
Bob in both `.3` and `.workspace-3`.

Structured results, binary hashes and raw-log hashes are in
`C27-R-resolve-nonempty-evidence.json`. The P6 handoff is separately landed
in 1186 as `coord/tasks/C27-R-small-1181-handoff.json`, with all five timing
rows and the 10.507 s full-HTTP median; P6 owns further small-land work.
