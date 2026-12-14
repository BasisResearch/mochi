# C27-R-compat-cost: the StringTrim dependency

Owner codex-s4p5; isolated workspace compat-cost-p5, base965.

Change944 added `Mochi.Compat.StringTrim` to KeyWrite for Kraken's pinned
nightly, which removed `String.trim`. The shim's `import Lean` made the
ordinary runtime dependency chain `Mochid -> Mochi.Disk.KeyWrite ->
Mochi.Compat.StringTrim -> Lean`. Its generated C explicitly called
`initialize_Lean`. This pulled command elaboration, meta programming,
compiler and their initializers into both the daemon and client.

The shim now imports only Init. Its local macro uses Init's existing
`Macro.hasDecl`, retains an existing String.trim, and otherwise emits the
same definition `value.trimAscii.copy` under the same exact global name.
The original `string_trim_eq` statement and proof are byte-for-byte unchanged.
No runtime planner, spec definition, FFI, axiom or TCB entry changes.

A modern-module meta import was rejected as insufficient here: a legacy
importer's full initializer still calls the imported module's meta initializer.
The Init macro removes the elaborator dependency through the whole legacy
import graph. Generated native code has no initialize_Lean dependency and
the resulting executable has no Lean.Elab implementation symbols.

P2 observed11849912 ->127477576 bytes at941/946 on aws-dev. To attribute
this fix independently of later work, both comparison arms use the exact
same head965 sources and Lean4.34.1/compiler/link flags on Vibux. Only the
shim differs. Unstripped daemon123286976 ->11670064 bytes (-90.53%);
ELF text/data/BSS total87249228 ->8674045 bytes. `.text`71921504 ->6764000
bytes proves this is executable weight, rather than debug information.
The client shrinks too. Hashes, measurements and gate results are in the
companion evidence JSON.

Compatibility is checked on both the production4.34.1 toolchain and the
actual pinned nightly2026-10-20 (4.37.0). Both old and new shim compile on
the nightly, produce identical whitespace/Unicode trim outputs and report
only propext, Classical.choice and Quot.sound for string_trim_eq. A separate
native34 missing-name probe exercises the emitted-definition branch as well.

Twelve alternating initialized empty-input exec pairs give median41.833 ->4.467 ms,
with median peak69974 ->20596 KiB. This includes all module initializers and
rejects the same empty request in both arms (exit1).

The four production-prefix794 arms alternate control/new/new/control, each
booting a fresh reflink copy, landing generated A/B edits and forcing B to
replan after A. Full A/B replies, whole objects, whole log and non-clock event
records match in every arm: mismatches0. Both requests land in all arms.
This is the retained actual production prefix, not the latest live history.

| Loaded-copy measure | Control | Init macro |
|---|---:|---:|
| External boot-ready seconds (two arms) |20.843 /19.443|19.442 /21.445|
| Mean parent RSS at ready, KiB |4541288|4494818|
| Mean ready file-backed RSS, KiB |57178|9080|
| First planning fork syscall, ms |3.178 /2.342|2.721 /2.969|
| Concurrent B fork syscall, ms |4.822 /5.034|4.535 /8.732|
| Replan fork syscall, ms |15.036 /16.194|17.200 /17.386|
| Peak individual process RSS, KiB |7623488|7614708|

The saved parent RSS is46470 KiB (45.38 MiB), chiefly file-backed executable
pages. Store replay still dominates loaded boot; this pair count establishes
no loaded-boot or planning-fork speedup. Fork timings trace the actual clone
syscalls used by mochid_plan_child and include tracing/scheduling overhead.
Children inherit shared mappings and copy-on-write pages; their RSS must not
be added to the parent's. Loaded planning peaks remain about7.27 GiB.
No own builds overlap timing; other fleet activity is uncontrolled.

All gates pass: native1096/default525 jobs; four runtime suites;8183 existing
theorem statements and173 Spec definitions unchanged, meaning_exact true;
standard three axioms only; no_sorry_text0; TCB74 entries/92 files. Crash
suite60 edits/60 attempts/one injected kill/six quiet checks, every acknowledged
landing exactly once. Board253 items valid with its two existing missing-ord
notices. Reproduction uses tools/diag/c27-compat/startup.py and the existing
production-copy replay rig with optional --fork-trace; diagnostics do not ship.

Main/base965 contain the unrelated C27-S4-P0-reads board conflict introduced960.
Default landing procedure preserves that path and every peer flag: use the
supported workspace new --base957 --from compat-cost-p5 to carry exactly the
six edited paths into a normal clean checkout, land that delta, then check that
the merged main's source matches the measured965 tree plus this shim cleanup.
Base markers are written by Mochi; no other source is carried or rewritten.
The lead owns production deployment.
