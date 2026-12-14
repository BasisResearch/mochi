# C27-R-status-clone — small status requests and faster full clone

The actual published Linux **930** client passed one production sample each:
show **0.966001 s**, log **0.465226 s**, diff **0.865605 s**; all exit 0.
Its unmodified download SHA-256 is
`f51ecf931d781fe8fcf15d00d9cbfe65c8b405adaad13f6eaf6225816ebe109a`.
On NixOS it was executed with the glibc loader/library path, without changing
its ELF bytes. Production status with that same client took **20.553764 s**,
uploading **21,699,105 bytes**. Transfer, rather than planning, dominated.

## Loaded status

A new additive loaded-only status endpoint accepts exact path references to a
canonical numbered dictionary. The client compares full file bytes before using
a reference. Its dictionary is learned from the server, with an atomic small
overlay when the base changes. The full 21 MB helper stays immutable; a status
after land/refresh writes approximately 77 KB of metadata. The bounded server
cache keeps at most four numbered dictionaries / 128 MiB across publications.
Old endpoints and mapped handlers retain their behavior.

On the private production-copy **Mochi repository prefix 897** (1,916 files,
21,244,241 content bytes), using locally rebuilt source based on 952 plus this
change, **20/20** complete status subprocesses finished below one second:

| Status case | Samples | Median s | Maximum s |
| --- | ---: | ---: | ---: |
| Clean | 5 | 0.214255 | 0.314565 |
| Edited / added / removed / binary | 5 | 0.164312 | 0.214512 |
| Immediately after land | 5 | 0.264566 | 0.665218 |
| Immediately after refresh | 5 | 0.164388 | 0.715530 |

Overall range: **0.114281–0.715530 s**;
maximum client RSS **164.37 MiB**. Typical clean upload
is **68,631 bytes**, edited upload **76,621 bytes**, versus 21.7 MB before.
JSON/text, binary bytes, edits, additions, removals, invalid bases and malformed
root/overlay helpers agree with the original native client/server. The
comparison covers **33 cases × 4 client/server combinations**, plus a 15-read
burst and authentication rejection; **mismatches 0**.

The earlier whole-helper rewrite design had a **1.266891 s** first status after
refresh. That run is retained in `/tmp/c27-status-refs-final`; the overlay fixed
its 0.68 s system-time write. The final run is `/tmp/c27-status-tip-final`.
New workspaces prime their dictionary during creation; an existing workspace
needs one canonical download on its first upgraded status. Bootstrap, arbitrary
large edits, unavailable bases and old/mapped-server fallbacks are outside the
20-call steady/lifecycle timing claim. Production status still needs the new
client and loaded server deployed before its WAN latency can be confirmed.

## Full-history clone

The old 250 s scoreboard predates the bounded-client fix. The current control
was about 23 s. Forced phase timing found the largest remaining phase was object
hash/index construction: **14.909 s** with linear lookups. Reusing the proved
hash index reduced replay from about **4.1 to 1.8 s**, while hashing still cost
about 12 s. The new SHA-256 loop carries eight scalar words instead of building
a vector on each round; its equality to the existing hash is proved. Literal
rotations and Boolean word functions are inlined with individual equality
proofs. Client validation still builds only the small scan state.

The controlled test held the daemon binary and exact immutable Cove input
constant, alternating old/new order for three pairs:

| Client | Samples | Median wall s | Maximum client MiB |
| --- | ---: | ---: | ---: |
| Before | 3 | 23.264380 | 778.04 |
| After | 3 | 14.568227 | 919.11 |

That is **1.60× faster**, with higher client RSS remaining below
1 GB. Every clone exactly reproduced both store files. The fixture has 16,894
changes and 291,350,845 store bytes. The controlled daemon was rebuilt from 936;
the new client from 946 plus this change. These are local native builds
(`version --build` 0), not published binaries.

After the final status-overlay edit, a separate exact-binary clone against
the matching source-952 rebuilt daemon took **14.814807 s**, peak
**841.57 MiB**, **mismatches 0**. Its identities are
recorded separately from the controlled pairs. Earlier full clone, no-op pull
and delta pull tests also all produced exact objects/log bytes and left no dirty
marker. Both input fixtures remained unchanged. No Git comparisons were run.

## Proofs and assumptions

* `StatusRefs.unpack_pack`, `hint_roundtrip`, `basis_roundtrip`,
  `tip_roundtrip`, `envelope_roundtrip`: exact request, dictionary, overlay and
  original response-body reconstruction, including arbitrary bytes/duplicates.
* `StatusBasis.full_plan_eq`, `referenced_plan_eq`: the old complete status plan
  under explicit snapshot success, parsed numbered base, main membership and
  canonical dictionary agreement premises.
* `Sha256R.rounds_eq`, `compressR_eq`, `sha256_eq`, `objHash_eq`, `build_eq`:
  scalar implementation equals the existing hash and object builder.
* `Foot.hashStep_eq`, `hashFold_eq`, `bootScanHash_eq`: the entire original scan,
  including every error, for arbitrary object/log bytes.
* `PullHash.checkLoad_eq_hash`, `request_eq_hash`, `apply_eq_hash`: compile the
  original bounded request and full-history application through equal functions.

All use only the standard axioms; the SHA round/compression/hash equalities use
only `propext` and `Quot.sound`. No existing spec definition or theorem statement
changed. Cache persistence, snapshot pinning and immutable numbered dictionary
agreement are explicit trusted-shell invariants in [TCB](../docs/TCB.md), rather
than Lean axioms. No hash-injectivity or clean-workspace premise is introduced.

## Validation and reproduction

Native and default `nice lake build` passed with `LEAN_NUM_THREADS=6`. The remote,
retry, daemon-crash and limits suites passed; the independent pull-client tests
passed **15/15**. Text/TCB/board results are in the evidence JSON. Source, binary,
fixture identities, raw timings, RSS and checks are in
[C27-R-status-clone-evidence.json](C27-R-status-clone-evidence.json).

The status harness uses `perf_counter_ns` around a fully waited subprocess,
GNU time RSS, and curl upload/TTFB/total measurements. The clone harness uses a
blocking process wait and the same forced clock/RSS. RSS is GNU time's maximum,
not a sum of simultaneously resident processes. Loaded mode was explicitly
selected; this is not a claim that the loaded daemon's resident state is under
1 GB. Every private daemon/process group was stopped by its harness.

```sh
# From this workspace; TIME is GNU time, SEED is a read-only fixture.
PYTHONDONTWRITEBYTECODE=1 python3 tools/diag/c27-loaded-reads/replay.py \
  spec/.lake/build/bin/mochi spec/.lake/build/bin/mochid "$SEED" "$OUT" \
  --time "$TIME" --status-only --status-samples 5 --status-lifecycle
PYTHONDONTWRITEBYTECODE=1 python3 tools/diag/c27-scoreboard/transfer.py \
  --mochi spec/.lake/build/bin/mochi --mochid "$DAEMON" \
  --baseline-client "$BEFORE" --clone-only --clone-samples 3 \
  --seed "$COVE" --out "$OUT" --gnu-time "$TIME" \
  --daemon-arg=--no-mapped --daemon-arg=--hot
```

Final integration refreshed to 953 through Mochi, preserving the peer mapped
refresh changes and rerunning native/gates. Timings above remain explicitly
at their recorded source bases and binary identities. The peer removal of
`Mochid.lean.orig` arrived through that refresh; no files were copied between
workspaces.

Use the shared `/tmp/c27s4-footcheck.lock` for heavy runs on this host.
