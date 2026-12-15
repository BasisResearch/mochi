# C4: workspace creation and its base checkout

`spec/Mochi/Impl/Agent/WorkspaceCheckout.lean` proves workspace creation's
file-write intent over reference `runAOn` and S0's `writesOf` from
`ReplyEffect.lean` (present at head1299). It is imported by `Mochi.lean`.

All public theorem names below are in `Mochi.Impl.Agent.WorkspaceCheckout`.

| Theorem | Guarantee |
|---|---|
| `wsNew_is_checkout` | Every base-checkout lookup entry is written at `underDir (wsDir name) p`, with the same bytes. |
| `wsNew_writes_only` | Every write is a checkout entry with matching bytes or one of four exact workspace metadata paths. |
| `wsNew_checkout_iff` | Away from those four paths, writes are exactly the checkout entries whose paths exclude `.mochi`. |
| `reserved_checkout_counterexample` | A concrete successful creation omits a `.mochi` entry present in its base checkout; the original unrestricted forward draft is false. |

The common premises are an explicit base `some i`, exit `exitOk`, and a clean
base checkout `some W`. The forward theorem additionally requires that every
lookup entry of `W` has `p.contains ".mochi" = false`. Tests acknowledged this
missing premise on the family board; the family document records the correction.
The converse needs no path-admissibility premise. No state invariant, collision
hypothesis, imported-store certificate, or shell assumption is added.

The four exceptions are precisely `.mochi/created`, `.mochi/start`,
`.mochi/base`, and `.mochi/reads` under the workspace directory. This is not an
arbitrary `.mochi` prefix exemption. Clean checkout cannot emit conflict-side
writes: `checkout_fileActs` proves its complete file actions equal to the
checkout entries' actions, with the reserved-path filter. Theorems concern
planned `Action.write` effects; filesystem execution remains the existing shell
boundary. Runtime behavior and existing statements/definitions are unchanged.

Validation: package Lean4.34.1; `LEAN_NUM_THREADS=6 nice lake build` passes623
jobs. The four capstones use only `propext`, `Classical.choice`, and `Quot.sound`.
The counterexample is kernel checked, including successful exit and omitted
write. Official refresh1301 is conflict-free; the proof is unchanged. The all-module
build passes785 jobs. Against an official clean1301 control, all9308 existing
theorems and173 Spec definitions retain their exact statements and meanings;
precisely22 theorems are added, all in this module. Text0; TCB94/113; board318.
Structured results are in `coord/tasks/C27-R-spec-C4.json`.

The earlier1290->1299 comparison passed9283/173. Across1290->1301 the checker
flags a separate producer change to `flatSavedData_roundtrip` (list to optional
list). This is recorded for gates/P5 on the board; C4 does not edit `FlatStore`.

Mapped-resolve memory is handed off separately in `C27-R-resolve-memory`:
4.146GiB median after1290, with fixture and next profiling leads. C4 makes no
runtime or performance change.

Landing1304 had only a stale read of concurrent1302 `Shell/Store.lean`.
Official refresh1305 has no conflicts and leaves C4 unchanged; both builds pass
again (623/785 jobs). The stale flag is handled from that fresh base.

Final refresh1308 incorporates the concurrent S0 additions and is conflict-free.
C4 is unchanged and both builds pass again. The resolution explicitly records
the reviewed Store path as read again, as required by `Reread`.
