# Wasm spike: Mochi's read side in the browser

Time-boxed spike, December 2026. The question: could the forge's reads (store
load, `forge changes|files|conflicts|bundle|blame`, `search`) run in the
browser from the store bytes (4.9 MB), instead of a `mochid` process per
`/api/` request (about 3 CPU-s and 1 GB on the server)?

## Follow-up (branch `index-mem`, 2026-12-07): recommendations 2 and 3 done

Both changes are in the verified code, with equality proofs. They add no
`sorry`, axiom or `native_decide`; the new theorems use only `propext`,
`Classical.choice` and `Quot.sound`.

* **No `past` lists on the read path** (`Forge/Thin.lean`). No forge query
  reads an op's `past`. `thin c` empties every op's past. `answer_thin` proves
  that every query answers the same on the thinned source. `storeOfT`
  expands the compact changes directly into thin changes, one `List.map` per
  change, with no accumulator and no base lists. `answer_srcOfT` proves
  `answer (srcOfT st) q = answer (Src.ofF st) q`.

  `serveSt`, used by `mochid` and `mochi forge`, now reads `srcOfT`. It also
  builds the owner index only for `blame`, `bundle` and `search`
  (`usesIx`). `serveSt_eq`, `serveC_eq` and `answerIx_eq` still hold
  unchanged.
* **No per-element recursion.** Each function below gets a loop twin and a
  `@[csimp]` lemma `@f = @fTR`. Proofs keep the reference definition, and the
  compiler runs the loop:
  * `Codec.decN_eq_decNTR`
  * `Agent.expandEditsF_eq_TR`
  * `Repo.group_eq_groupTR`
  * `FL.withRank_eq_withRankTR`
  * `Json.enc_eq_encFast`
  * `Wire.encode_eq_encodeS`: writes the JSON directly into a `String` via
    `Json.encS`, with no `List Char` the size of the answer.

  The JSON encoder still recurses on nesting depth, which is 5 here, but no
  longer on array length.
* **Evidence:**
  * `impl_check` has a new check. On every random repository state it
    compares `serveSt q st` with `encode (Api.answer (Src.ofF st) q)` for
    every query: changes, files, conflicts, bundle, histories, raws, tree,
    search, and blame/raw/history/tree of each file and change of each id.
  * `impl_check` results: seed 1 N=30 gave 87,106 checks (42,481 before
    this check existed); seeds 1–3 with N=200 gave 586,593, 578,850 and
    590,733 checks. All had 0 failures.
  * On the live store, all 20 `mochi forge` queries and all 8 `mochid`
    endpoints are byte-identical between main (dc66a5e) and this branch.

### `mochid`, per read, on the live store

The store is `/srv/mochi/.mochi` as of 2026-12-07 19:48 UTC: objects
8,994,603 B, log 1,404 B, 26 changes, no checkpoint. The measurements are
`mochid serve` on the MBP, with HTTP requests via curl:
* time is the median of 3 requests;
* footprint is the macOS peak memory footprint (it includes compressed and
  swapped pages) of a fresh daemon after those 3 requests.

The machine was swapping, so RSS samples were not usable. Boot (the loaded
snapshot) is 1.68–1.75 GB in both versions.

| `GET /api/forge/…` | main: time | main: peak | `index-mem`: time | `index-mem`: peak |
| --- | --- | --- | --- | --- |
| `changes` | 2.74 s | 3.79 GB | **0.012 s** | 1.68 GB |
| `files` | 1.93 s | 3.79 GB | **0.045 s** | 1.68 GB |
| `blame/README.md` | 2.65 s | 3.79 GB | **0.63 s** | 1.68 GB |
| `search/theorem` | 2.50 s | 3.79 GB | **0.84 s** | 1.71 GB |
| `bundle` | 4.66 s | 3.83 GB | **1.43 s** | 1.97 GB |
| `change/1` | 6.60 s | 3.79 GB | **2.16 s** | 1.71 GB |
| `histories` | 7.57 s | 3.79 GB | **3.21 s** | 1.74 GB |
| `raws` | 4.66 s | 4.21 GB | **0.86 s** | 2.97 GB |

Each read used to add about 2 GB on top of the snapshot; now it adds 0–0.3 GB.
`raws` still adds about 1.3 GB because its answer is one JSON number per
byte (21 M `J.num` nodes); fixing that means changing the wire format.

The per-read work on a loaded state (`mochiwasm DIR stagesF|stages`, the
same binary with the old and the new source) is in the next table. The
"before" column already uses the new encoder; with the old one, bundle took
2.04 s and peaked at 2.14 GB.

| step | before (`srcOfF`) | after (`srcOfT`) |
| --- | --- | --- |
| source | 468 ms, +1.07 GB | 12 ms, +2 MB |
| `ownerIx` | 996 ms | 437 ms |
| `bundle` answer and encode | 1403 ms, to 2.36 GB peak | 601 ms, +1 MB |
| process peak | 2.47 GB | 0.51 GB |

What is left is the load itself: 488 MB for the full replay, of which 288 MB
is the objects file as `List UInt8`. The daemon also keeps the snapshot's
bytes as lists. Next targets:
* a checkpoint on the server (recommendation 1);
* `Bytes` as `ByteArray` in the daemon's snapshot;
* caching `srcOfT` and `ownerIx` per snapshot in `mochid`, so a read stops
  costing 0.4 s of index building.

### Browsers and wasm

The module is 2.55 MB at -O2 (297 KB brotli) and 1.49 MB at -Oz (236 KB
brotli). In node, the whole checkpoint session runs on the main thread with
V8's default stack:
* load, index and all 7 queries succeed;
* the outputs equal native byte for byte;
* the wasm heap is 311 MB at the end.

Medians of 3 runs, in ms:

| | native ck | wasm (node) ck | native full | wasm (node) full |
| --- | --- | --- | --- | --- |
| load | 138 | 199 | 821 | 1743 |
| index (`srcOfT`, `ownerIx`) | 605 | 824 | 618 | 912 |
| `changes` | 4.6 | 8.2 | 5.0 | 9.0 |
| `files` | 37 | 52 | 39 | 67 |
| `conflicts` | 47 | 65 | 53 | 85 |
| `blame README.md` | 3.7 | 5.2 | 3.6 | 6.3 |
| `bundle` | 629 | 1038 | 625 | 1137 |
| `search defs answer` | 556 | 937 | 551 | 959 |
| `search sorries` | 1.9 | 1.8 | 1.9 | 7.5 |
| peak memory (MB) | 421 | 311 | 601 | 515 |

**Stack.** All 7 queries pass with V8's main-thread stack cut to 250 KB
(`node --stack-size=250`) and in a Worker with a 0.5 MB stack. At 120 KB
only `search defs` overflows. The spike needed 12 MB; Chrome gives about
1 MB on the main thread.

**Not yet measured in a browser:**
* **Chrome.** The installed Chrome is broken: version 158's binary is
  present with only version 151's framework, apparently an update
  interrupted when the disk filled on 2026-12-07. It aborts at launch with
  a missing `libaperitif.dylib`. Downloading Chrome for Testing was not
  permitted in this session.
* **Firefox 153.** Headless Firefox now starts and fetches the module. It
  then stalls inside the first `mochi_js_load` at 0% CPU, on the main thread
  and in a Worker, with no error raised. This is not a stack overflow, since
  Firefox would throw a catchable error for that. Not investigated further.

## Verdict (the spike, before the follow-up)

* **It builds.** Lean v4.34.1's C output plus the Lean runtime compile to
  wasm32 with emscripten. The module is **2.1 MB (252 KB brotli)**. Every
  answer is **byte-identical** to native `mochi forge` and `mochi search` on
  the live store (7 queries, node and Chrome).
* **Loading the store works in the browser today, through the checkpoint:**
  **0.47 s and 84 MB** of wasm heap in headless Chrome, with unmodified
  verified code.
* **The forge queries do not run in any browser today.** Several verified
  functions recurse once per list element. One change in the store has 75k
  edits and some files have 8k lines, so these functions need about 12 MB of
  engine stack. Browsers give about 1 MB, and the limit can't be raised from
  a page. In node, the queries run with a 12–16 MB stack.
* **Memory is the bigger problem.** After indexing, the wasm heap is
  **1.29 GB**, and **1.58 GB** after `bundle`. Desktop Chrome allows it (the
  wasm32 limit is 4 GB). Phones would not. Most of it is not the store: it is
  the quadratic `past` lists of the expanded (Level A) changes, **51 M list
  cells**. The same thing explains most of the ~1 GB `mochid` uses natively.
* **With two functions made tail-recursive** (an unproved experiment,
  since superseded by the proved loops above), **everything runs on
  Chrome's main thread**: checkpoint load 0.47 s, index 1.5–1.7 s, then
  `changes` 7–11 ms, `files` 34 ms, `bundle` 0.82 s, `blame` 5 ms,
  `search defs` 0.63 s. That is about 1.0–1.7× native. Web Workers have a
  smaller stack and need more such rewrites.

So the browser path is feasible only after two changes in the verified code.
Each comes with its own equality proof, and neither is build glue:

1. Make the per-element recursions iterative, with equality proofs. The list
   is below; `BCodec.decNB_ok` is the model.
2. Build the forge's index without materialising each edit's `past` list.

Without (2), a browser tab holds 1.3–1.6 GB.

## What was built

| Piece | Where | Notes |
| --- | --- | --- |
| Entry module | `spec/MochiWasm.lean` | Build glue: `load` (as `Main.forge`: `loadCB`, objects only if asked), a session caching `srcOfF`/`ownerIx` (as `serveSt`), `forge`/`search` queries, checkpoint encoding, `@[export]` C entry points, and a benchmark `main`. Listed in `docs/TCB.md`. |
| C glue | `spec/c/mochi_wasm.c` | `mochi_js_init/load/index/query/ckpt` for JavaScript, plus memory probes. |
| Native twin | `lake build mochiwasm` | The same module natively, so both sides run identical code. |
| Runtime for wasm | `tools/wasm/build-runtime.sh` | `src/runtime/*.cpp` of v4.34.1 with `em++ -DLEAN_EMSCRIPTEN -fwasm-exceptions`. No threads, GMP, mimalloc or libuv. |
| libuv stand-ins | `tools/wasm/uv_stubs.c` | POSIX versions of the 11 `uv_*` calls in `io.cpp` (stat, strerror, temp files). In `docs/TCB.md`. |
| Init/Std C | `tools/wasm/gen-core-c.sh` | The toolchain's `lean -c` on v4.34.1's own sources: 835 modules, ~95 s with 8 jobs. |
| Module closure | `tools/wasm/closure.py` | `MochiWasm` imports 649 Init, 186 Std and 127 Mochi modules. None from `Lean`/`Lake`. |
| Link | `tools/wasm/build-wasm.sh` | `mochi-node.js` (NODERAWFS, for the driver) and `mochi-web.js` (bytes passed in). `MODULARIZE`, memory growth up to 4 GB. |
| Node runner | `tools/wasm/run-node.mjs` | Runs the driver's `main` in wasm, in a Worker with a chosen stack size. |
| Browser bench | `tools/wasm/web/` | `index.html` + `bench.js` (page or Worker), `serve.mjs`, `run-browsers.sh` (headless Chrome/Firefox). |

### What had to change or be stubbed

* **No official wasm build exists for v4.34.1.** The release has no wasm
  asset, and the "Web Assembly" CI job is commented out in `ci.yml`. The
  `LEAN_EMSCRIPTEN` branches in the runtime have bitrotted:
  * `thread.h` uses `std::adopt_lock_t` without `<mutex>` when single-threaded.
    Fixed with `-include mutex`.
  * `io.cpp` now includes `<uv.h>` unconditionally and uses libuv for stat,
    errors and temp files. Fixed with libuv 1.48.0's headers plus
    `uv_stubs.c`.
  * The emscripten stubs in `runtime/uv/event_loop.cpp` and `system.cpp` no
    longer match their headers, so `runtime/uv/*.cpp` is left out. Nothing
    Mochi runs uses sockets, timers or signals.
* **Single-threaded, no `-pthread`.** Threads would need `SharedArrayBuffer`,
  which needs COOP/COEP headers on the static page. Lean's own (disabled)
  CI used `-pthread`.
* **The IO ABI changed in 4.34:** `IO` functions take no world argument. The
  C glue calls the exports accordingly.
* **Upstream inconsistency:** `lean_io_create_tempfile` and
  `lean_io_create_tempdir` are declared with one argument in `io.cpp` but
  called with none from `Init.System.IO`. wasm-ld warns about it. Harmless
  natively, and never called here, but it would trap in wasm.
* **Nothing in the verified code changed.** All measurements below use HEAD,
  except the section marked as an experiment.

## Measurements

The store is `/srv/mochi/.mochi` as of 2026-12-07: objects 5,027,628 B, log
324 B, 6 changes, one of them the 74,984-edit base import. The server has
**no `.mochi/head`**. Checkpoints are written only after a write command with
16 or more records pending, so `mochid` always replays in full. For the
checkpoint runs I generated the checkpoint `mochi` would write
(`MochiWasm.ckpt` = `ckptActsB`), 5,246,674 B. Measured on an M-series
MacBook Pro running macOS 26.6 and node 22.23 (V8), with Chrome stable
headless. Each number is the median of 3 runs. The native numbers are
macOS, where RSS is about 1.8× what the lead reports for `mochid` on Linux.

### Per step (ms), same code native and in node

The query outputs were byte-identical in every run.

| Step | native, full | wasm (node), full | native, checkpoint | wasm (node), checkpoint |
| --- | --- | --- | --- | --- |
| load (state only) | 716 | 1294 | 338 | 512 |
| index (`srcOfF`, `ownerIx`) | 1514 | 2143 | 1584 | 1585 |
| `forge changes` | 8 | 11 | 7 | 9 |
| `forge files` | 28 | 44 | 24 | 36 |
| `forge conflicts` | 36 | 54 | 34 | 47 |
| `forge bundle` (5.2 MB JSON) | 506 | 873 | 495 | 859 |
| `forge blame spec/Main.lean` | 3 | 6 | 3 | 5 |
| `search defs Mochi.Forge.Fast.serveC` (builds the search index) | 415 | 702 | 403 | 695 |
| `search sorries` (index cached) | 1 | 1 | 2 | 1 |

wasm in node ran in a Worker with a 16 MB stack (`run-node.mjs BUILD 16 ...`).
At node's default ~1 MB stack it fails; it needs 12 MB.

For comparison, today's path is one native `mochi forge Q` process per
request: **2.5–3.4 s wall and 1.8–2.2 GB max RSS on macOS** for each of
`changes`, `files`, `conflicts` and `bundle`, because every query reloads
and re-indexes. Instantiating the wasm module takes 6–15 ms and Lean's
module initialisers 20–25 ms.

### Memory peaks (MB)

Native is process RSS; wasm is linear memory, which never shrinks.

| After | native, full | wasm, full | native, checkpoint | wasm, checkpoint |
| --- | --- | --- | --- | --- |
| load | 374 | 297 | **95** | **83** |
| index | 1711 | 1283 | 1692 | 1286 |
| `bundle` | 1870 | 1571 | 1840 | 1576 |

### Browsers

| | Chrome page | Chrome Worker | Firefox |
| --- | --- | --- | --- |
| checkpoint load, HEAD code | **472 ms, 84 MB heap** | 471 ms, 84 MB | not measured |
| index, HEAD code | stack overflow (`expandEditsF`) | stack overflow | — |
| full load, HEAD code | stack overflow (`Codec.decN`) | stack overflow | — |
| experiment: `expandEditsF` + `group` tail-recursive, checkpoint | **all 7 queries**; index 1.53–1.70 s, `bundle` 0.82 s, `search defs` 0.63 s, `files` 34 ms, `blame` 5 ms; heap 1.58 GB; SHA-256 equal to native | index ok, `changes` ok, then overflow in `files` | — |
| experiment + `withRank` | all queries | through `conflicts`, then overflow in the JSON encoder (`bundle`) | — |

`--js-flags=--stack-size=N` does not help. At 4000 and 7000 nothing changes,
because the limit is the real thread stack. At 16000 the renderer crashes
outright.

Firefox 153 (release) hangs at startup in headless mode on this machine,
with no child processes and nothing written to its profile, even outside the
command sandbox, so it was not measured. I expect the same overflows there, since
SpiderMonkey also has a fixed per-thread stack, but that is untested.

## Where native load memory goes (why ~1 GB for a 4.9 MB store)

These are the stages of `FState.load` and the forge index, run one at a
time natively (`mochiwasm DIR stages` / `ckstages`; RSS-based, single run):

| Stage | ms | peak RSS | What allocates |
| --- | --- | --- | --- |
| objects file → `List UInt8` | 54 | 162 MB | 5.03 M cons cells, 24 B each natively (`Bytes := List UInt8`) |
| `readFrames` | 86 | 342 MB | a second list copy, one per framed object |
| `FObjs.put` (SHA-256 of each object) | 186 | 347 MB | |
| decode and submit the 75k-edit change | 91 + 440 | 361 MB | |
| the other 5 changes, 6 lands | ~25 | 361 MB | |
| **`srcOfF`** (expand every change to Level A) | 338 | **1103 MB** | the edits' `past` lists, below |
| `ownerIx` | 809 | 1164 MB | |
| `bundle` answer and encode | 1104 | 1688 MB | `String.ofList (toJ a).enc`: 5.2 M `Char`s as a list, plus the `J` tree |

Through the checkpoint (`readCkptB`, `ByteArray` codec): `readCkptB` takes
43 ms (47 MB) and `Ckpt.toState` 284 ms (**82 MB**). So the checkpoint and
`ByteArray` path cut the store load from ~360 MB to ~80 MB and from ~720 ms
to ~340 ms. After that, `srcOfF` still adds **~1.27 GB**, and `ownerIx`
reaches 1.5 GB. The load itself is not the problem.

**Why `srcOfF` is so big.** `expandEditsF` gives every expanded edit a
`past` list: the base's op ids at its key plus the ids of every earlier edit
at the same key in the change (`past := x.1 ++ x.2.toList`). A key with
*n* edits in one change costs *n(n−1)/2* cells. On this store that is
**51,441,073 list cells**; the largest single key has 8,686 edits in one
change. At 24 B per cell natively that is up to 1.2 GB, and 16 B per cell in
wasm32. This matches the measured jumps. It grows quadratically with file
size, so a bigger import makes it worse. The forge's answers (owners of line
ids, documents, change metadata) do not read `past`. It is there because the
forge is specified on the reference `Src`, and `srcOfF` builds that `Src`
literally.

## Recursion depth (the browser blocker)

These functions are verified and non-tail-recursive, with depth proportional
to the data. Each one surfaced as an overflow below ~1 MB of engine stack:

| Function | Depth | Hit by |
| --- | --- | --- |
| `Codec.decN` (`Impl/Codec.lean`) | elements of a list, here 75k edits | full load (`FState.load` → `cobjC`) |
| `Agent.expandEditsF` (`Impl/Agent/Expand.lean`) | edits of a change | `srcOfF`, every forge query |
| `Repo.group` (`Forge/Repo.lean`) | lines of a file | `blame`, `bundle` |
| `FL.withRank` (`Impl/Fast/Lines.lean`) | lines of a file | `files`/`bundle` in a Worker |
| `Json.J.enc` / `encTail` / `decimal` (`Forge/Json.lean`) | array elements | `bundle` in a Worker |
| `Codec.decNat`, `BCodec.decNatB` | bytes of one number | shallow; fine |

The checkpoint decoders (`BCodec.decNB`) are already tail-recursive, which
is why the checkpoint load works in browsers today. Each fix is a fold with
an accumulator plus an equality lemma, like `decNB_ok`. Alternatively, a
`@[csimp]` lemma keeps the reference definition for proofs and swaps in the
iterative one at compile time. The experiment patch uses
`@[implemented_by]` with no proof, so it only shows what the fixes buy.

## Recommendations

1. **Write a checkpoint on the server now.** The store has none, so every
   `mochid` request replays in full. With `.mochi/head`, load drops from
   ~720 ms to ~340 ms and from ~360 MB to ~95 MB. This is independent of wasm.
2. **Build the forge index from the fast state, not the reference `Src`**,
   with a proof that its answers equal `answer (Src.ofF st)`. The owner of a
   line, the documents and the files are all in `FState` (`lineOps`,
   `head`, `texts`), so the 51 M `past` cells disappear. This is the change
   that makes a browser tab, or `mochid`, small.
3. **Make the five recursions in the table iterative**, with proofs. Two of
   them (`expandEditsF`, `group`) are enough for Chrome's main thread; all
   five are needed for a Worker, which keeps the page responsive.
4. Then ship `mochi-web.wasm` (250 KB brotli) and the checkpoint plus log
   (1.08 MB brotli; the objects file is 0.99 MB) as static files. Load and
   index once (~2 s), and answer queries locally in milliseconds; `bundle`
   and `search` take under 1 s. This replaces the per-request process for
   every read.
5. Simpler alternative for the read-only page: every answer is a pure
   function of the store, so `mochid` could write `bundle` as a static file
   at each landing (5.2 MB, 843 KB brotli). The browser then needs no
   compute at all, but per-file `blame` and `search` would need their own
   files or the wasm path.

## Reproducing

```sh
# toolchains: elan (v4.34.1), emsdk latest (emcc 7.0.3 here), node 22
source ~/emsdk/emsdk_env.sh
S=/tmp/wasm; mkdir -p $S
git clone --depth 1 --branch v4.34.1 https://github.com/leanprover/lean4 $S/lean4-src
curl -sL https://github.com/libuv/libuv/archive/refs/tags/v1.48.0.tar.gz | tar xz -C $S
(cd spec && lake build mochiwasm)                       # native twin + Mochi C
tools/wasm/build-runtime.sh $S/lean4-src $S/libuv-1.48.0 $S/rt
python3 tools/wasm/closure.py MochiWasm spec $S/lean4-src/src > $S/closure.txt
tools/wasm/gen-core-c.sh $S/lean4-src $S/closure.txt $S/core
tools/wasm/build-wasm.sh $S/closure.txt $S/core $S/rt $S/out   # NAMES= OPT=-Oz to shrink

# a store copy in D/.mochi; D/head.ck from: spec/.lake/build/bin/mochiwasm D mkck
spec/.lake/build/bin/mochiwasm D full  $'forge\tbundle' ...      # native
spec/.lake/build/bin/mochiwasm D stages                         # memory breakdown
node tools/wasm/run-node.mjs $S/out 16 D full $'forge\tbundle' ...  # wasm; 16 = worker stack MB
# browser: copy mochi-web.{js,wasm}, objects, log, head.ck and tools/wasm/web/* to W, then
tools/wasm/web/run-browsers.sh W results.jsonl
```

The stage comparison: `spec/.lake/build/bin/mochiwasm D stagesF` (old source) and
`... D stages` (thin source).
