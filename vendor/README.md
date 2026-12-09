# Vendored code

## lean-zip and lean-zip-common (C28)

A formally verified DEFLATE/zlib codec in Lean 4 by Kim Morrison and contributors,
vendored for compressing Mochi's cold history (board item C28; design and numbers in
`docs/history-compression.md`). Both are under the Apache License 2.0; each directory
keeps its upstream `LICENSE`, and the upstream `README.md` of lean-zip keeps its
attribution and history.

| directory | upstream | commit |
|---|---|---|
| `lean-zip/` | https://github.com/kim-em/lean-zip | `2f7a63f38195bc667a926881b55d10c9f8a88eeb` (2026-09-23) |
| `lean-zip-common/` | https://github.com/kim-em/lean-zip-common | `a9ffa91f53ff542c3ce96619d7b455d676e8ebc9` (lean-zip's pinned dependency) |

**Left out** (not needed to build or check the library): lean-zip's `graphs/` (benchmark
charts), `references/` (reference material), `conformance/` (a dev-only test package that
needs the system zlib), both `shell.nix` files, and the upstream dotfiles (`.github/` CI
workflows, `.gitignore`, `.envrc`, and lean-zip's `.claude/` agent instructions, which
would otherwise steer agents working in Mochi).

**Changed** (each changed file says so in its first lines):

- `lean-toolchain` in both: Lean `v4.34.1`, Mochi's pin (upstream: `v4.35.0-rc2`). The Lean
  builds as it is. One C file did not: `lean-zip/c/bytearray_wide_ffi.c` calls
  `lean_sarray_ensure_exclusive`, which v4.34.1's `lean.h` lacks. Its two calls now use
  v4.34.1's own idiom from `lean_byte_array_uset` (write in place when exclusive, else
  `lean_copy_byte_array` first), with the same behaviour. Only programs that link lean-zip
  (`vendor/zipbench`) compile the C.
- `lean-zip/lakefile.lean`: requires `zipCommon` from `../lean-zip-common` instead of git
  (same commit); `lake-manifest.json` regenerated accordingly.
- **No `bv_decide`.** Upstream calls `bv_decide` 94 times, in bit-level lemmas whose proofs
  then rest on compiled evaluation (`_native.bv_decide.ax_*` axioms, the same trust as
  `native_decide`); 49 such lemmas were under the round-trip theorem and the two codec
  functions. Mochi admits no such
  axioms (decision C28-D2), so every one is re-proved in the kernel (bit-index case
  splits over `Nat.testBit`, `BitVec` lemmas, `omega`), in 14 files. Checked:
  - `#print axioms` of `Zip.Native.zlib_decompressSingle_compress`,
    `Zip.Native.ZlibEncode.compress` and `Zip.Native.ZlibDecode.decompressSingle`: only
    `propext`, `Classical.choice`, `Quot.sound`; no `bv_decide`/`native_decide` is left in
    either package.
  - Every upstream theorem (2,418) has exactly the same elaborated statement in the port,
    and every upstream definition (1,576) the same type and value (compared by expression
    hash, both built with v4.34.1). The port adds only private helper lemmas and two
    file-local tactic macros. A few upstream doc comments still say a proof uses
    `bv_decide`; they describe the upstream proofs.

The five small C files (`lean-zip/c/*.c`, `lean-zip-common/c/io_ffi.c`) are as upstream;
what they are trusted for is in `docs/TCB.md` ("lean-zip").

These are their own Lake packages, not dependencies of `spec/` (decision C28-D1): building
lean-zip takes about 4.5 minutes on the MBP. Build with
`cd vendor/lean-zip && lake build Zip`.
