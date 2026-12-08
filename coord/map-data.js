const META={title:'Mochi: verified VCS for agents',sub:'<a href="/experiment.html">experiment progress →</a> · Board coord/tasks.json · developed in Mochi (mochi.kirancodes.me) · examples copied from spec/',now:"<b>Now (Dec 7):</b> the fleet develops in Mochi: agents land their own work through mochid (C23) and the box deploys from Mochi's head. Live: the mochid daemon with DoS limits (C18), fast landing (C19), the GitHub-style forge (C16), Lean facts at landing (C17). Active: fewer tokens for agents (C24: precise stale flags for Python, self-contained land reports), index memory for the browser (C21), mochid bugs (C18). E1 pilot 2/4 runs, paused for C24. <b>Hover</b> a task or stage; <b>click</b> to pin."};
const S=[
{id:1,t:"Level A/B semantics",s:"repo = set of changes; main = CAS log",ev:["V"],
 what:"The top-level meaning: a repository is a set of immutable changes, content at a path is the file kind's view of every op touching it, and main is a single compare-and-swap log with read sets, stale flags and gates.",
 evid:[tg("V","<code>serializable</code> (S1): a non-stale change ran on the state it read. <code>content_order_independent</code> (T2). <code>pinned_invariant</code> (restated 2026-11-28; the first version was vacuous).")],
 ex:`<div class="k">spec/Mochi/Spec/Landing.lean:97</div><pre>theorem serializable {r : Repo R} (c : Change R) (hn : c.id ∉ r.main)
    (past : List (Change R))
    (hpast : ∀ c', c' ∈ past ↔ c' ∈ r.store ∧ InPast r.store c.id c'.id)
    (hsub : ∀ c' ∈ past, c'.id ∈ r.main)</pre>`},
{id:2,t:"Merge theory",s:"lines + trees, Pijul-faithful",ev:["V","T"],
 what:"Each file kind's merge is proved equal to a serial specification: clean iff no deletion/name conflict and every hb-respecting serial explanation gives the same result.",
 evid:[tg("V","<code>graggle_iff_spec</code>, <code>tree_iff_spec</code>, incremental <code>commute</code>/<code>adequacy</code>/<code>unrecord</code>."),tg("T","111k (lines) and 35k (trees) brute-force histories agree with the Lean definitions.")],
 ex:`<div class="k">spec/Mochi/Lines/Main.lean:18</div><pre>theorem graggle_iff_spec {ops : List Op} (h : Hist ops) (d : Doc) :
    GraggleDenotes ops d ↔ SpecDenotes ops d</pre>`},
{id:3,t:"Store refinement",s:"snapshots + pushouts = the spec's content",ev:["V"],
 what:"Snapshots per landed change, merged by pushout (Mimram–Di Giusto universal property), equal the Level A content at every path.",
 evid:[tg("V","<code>union_isPushout</code> (no axioms), <code>graggle_merge_isPushout</code>, <code>head_eq_content</code>.")],
 ex:`<div class="k">spec/Mochi/Store/Snapshot.lean:314</div><pre>theorem head_eq_content {g : Gate R} {s : SnapStore R} (h : SRun M g (init M) s) (p : Path) :
    s.head p = s.repo.content p</pre>`},
{id:4,t:"Executable core",s:"mochi CLI, object store, fast layer",ev:["V","M"],
 what:"Executable Lean: content-addressed object store (proved SHA-256), changeset log, snapshot builder, the <code>mochi</code> CLI, and a fast layer proved to give the same outputs. Only file/process I/O is unproved (docs/TCB.md).",
 evid:[tg("V","<code>objHash_spec</code>, <code>built_ok</code>, <code>twin_outputs</code> (fast = proved CLI, unless a hash collision is reported)."),tg("M","one-line edit to a 6,000-line file: 50–70 ms (was 32 s).")],
 ex:`<div class="k">spec/Mochi/Impl/Fast/CliRefine.lean:104</div><pre>theorem twin_outputs {fd rd : Disk} (h : Twin fd rd) (c : Cmd) (files : List (List String × Bytes))
    (hf : Action.err "hash collision\\n" ∉ Fast.run c fd.objs fd.log files)
    (hr : Action.err "hash collision\\n" ∉ Cli.run c rd.objs rd.log files) :
    outputs (Fast.run c fd.objs fd.log files) = outputs (Cli.run c rd.objs rd.log files)</pre>`},
{id:5,t:"Landing engine",s:"CAS main, stale/conflict flags, undo, gates",ev:["V"],
 what:"The executable engine that lands changes: indexed stale detection, flags recorded as log data, op log with undo, proof gates (P1–P3).",
 evid:[tg("V","refines Spec/Landing; <code>land_cost</code>: a landing costs the change plus the merge, never the history.")],
 ex:`<div class="k">spec/Mochi/Impl/LandingIndexed.lean:1297</div><pre>theorem land_cost_single ... (h1 : c.deps.length ≤ 1) :
    (is.landC G c.id e).ops ≤ 9 * (1 + c.deps.length + c.reads.length + c.writes.length)</pre>`},
{id:6,t:"mogi (git interop)",s:"import/export as a lens",ev:["V","T"],
 what:"git object codec, SHA-1/SHA-256 (copied from lean4-hash and kim-em, proved against FIPS 180-4), import into Mochi trees and export back.",
 evid:[tg("V","<code>put_get</code>: exporting an imported tree gives back git's hash and objects."),tg("T","HEAD of 173 repos and 1,383 commits (last 10 per repo): 0 mismatches.")],
 ex:`<div class="k">spec/Mochi/Git/Lens.lean:75</div><pre>theorem put_get {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {fuel : Nat} {h : Bytes} {s : Snap} (hi : importTree H fetch fuel h = .ok s) :
    ∃ objs, exportTree H fuel s = some (h, objs) ∧ ∀ p ∈ objs, fetch p.1 = some p.2</pre>`},
{id:7,t:"Crash safety (T10)",s:"acked writes survive any crash",ev:["V","T"],
 what:"Perennial crashfs-style crash relation over a durable/volatile file model with syscall failures; recovery returns an acknowledged prefix.",
 evid:[tg("V","t10, t10_stable, cli_recover_*; every mochi command runs the store protocol (Q7)."),tg("T","brute-force crash injection: tens of millions of executions, 0 violations; macOS swap model in progress (Q8).")],
 ex:`<div class="k">docs/TCB.md</div><pre>appends aren't fsynced; a torn final frame isn't modelled</pre>`},
{id:8,t:"Forge API for agents",s:"typed queries, UI is a client",ev:["V"],
 what:"Changes, conflicts, stale flags, per-hunk provenance, obligations and proof facts as typed queries over the proved core.",
 evid:[tg("V","all queries proved against the spec; <code>mochi forge</code> JSON round-trip proved; HTML viewer is an untrusted client.")],ex:`<div class="k">docs/plan-m1.md §4</div><pre>Forge UI optimised for agents. API first; the UI is a client.</pre>`},
{id:9,t:"Search beyond files",s:"index = f(log)",ev:["V"],
 what:"Search over declarations, provenance and proof dependencies; the index is derived data with a theorem that it is a function of the log.",
 evid:[tg("V","index = f(log) proved; queries proved against the index; routed through the store protocol.")],ex:`<div class="k">docs/plan-m1.md §5</div><pre>Index = derived data (G7), so index = f(log) is a theorem.</pre>`},
{id:10,t:"Binary level",s:"L → x86 (Kraken), Arm (GDM), Mach-O",ev:["N"],
 what:"Port the proved core to con-agua's L and prove the binaries; replaces the I/O TCB with syscall models.",
 evid:[tg("N","back burner by owner's ordering (C10).")],ex:`<div class="k">docs/design.md §5</div><pre>Lean spec ⇑ refinement ⇒ L programs ⇓ compile_correct (x86) / compile_correct_a64 / compile_correct_mac</pre>`}
];
