const META={title:'Mochi: verified VCS for agents',sub:'<a href="/experiment.html">experiment progress →</a> · Board coord/tasks.json · developed in Mochi (mochi.kirancodes.me) · examples copied from the repo at change 64',now:"<b>Now (Dec 8):</b> Mochi develops itself: agents land through the mochid daemon at mochi.kirancodes.me, the forge rebuilds after every landing, GitHub gets an hourly mirror, and the box deploys from Mochi's head (deployed: change 61, protocol 3). New since Dec 6: the daemon (DoS limits, idempotent landing, <code>mochi upgrade</code>), refresh and self-contained land reports, Lean facts and the P1-P3 gate (C17), P4-P6 (C14), build-graph read sets (C15b), the shared build cache (C15a), typed manifest merges (C15c), index memory (C21). Not yet: the gate on Mochi's own landings, the read side in a browser, the box's cache filled after landing. E1 pilot: 3 of 4 runs, over budget (18.17% of 15%). <b>Hover</b> a task or stage; <b>click</b> to pin."};
const S=[
{id:1,t:"Level A/B semantics",s:"repo = set of changes; main = CAS log",ev:["V"],
 what:"The top-level meaning: a repository is a set of immutable changes, content at a path is the file kind's view of every op touching it, and main is a single compare-and-swap log with read sets, stale flags and gates.",
 evid:[tg("V","<code>serializable</code> (S1): a non-stale change ran on the state it read. <code>content_order_independent</code> (T2). <code>pinned_invariant</code>, <code>axiom_invariant</code>, <code>noSilentLoss_invariant</code> (P1-P3 along every run, undo included).")],
 ex:`<div class="k">spec/Mochi/Spec/Landing.lean:97</div><pre>theorem serializable {r : Repo R} (c : Change R) (hn : c.id ∉ r.main)
    (past : List (Change R))
    (hpast : ∀ c', c' ∈ past ↔ c' ∈ r.store ∧ InPast r.store c.id c'.id)
    (hsub : ∀ c' ∈ past, c'.id ∈ r.main)
    (fresh : ¬ Stale r c) :</pre>`},
{id:2,t:"Merge theory",s:"lines + trees, Pijul-faithful",ev:["V","T"],
 what:"Each file kind's merge is proved equal to a serial specification: clean iff no deletion/name conflict and every hb-respecting serial explanation gives the same result.",
 evid:[tg("V","<code>graggle_iff_spec</code>, <code>tree_iff_spec</code>, incremental <code>commute</code>/<code>adequacy</code>/<code>unrecord</code>; compacted heads (C11)."),tg("T","111k (lines) and 35k (trees) brute-force histories agree with the Lean definitions.")],
 ex:`<div class="k">spec/Mochi/Lines/Main.lean:18</div><pre>theorem graggle_iff_spec {ops : List Op} (h : Hist ops) (d : Doc) :
    GraggleDenotes ops d ↔ SpecDenotes ops d</pre>`},
{id:3,t:"Typed merges for Lake files",s:"lean-toolchain, lake-manifest.json per field (C15c)",ev:["V","T","N"],
 what:"A fields kind: an op sets one field, and a field conflicts only when two writers that did not see each other disagree. <code>mochi land</code> runs it on the base, main and the workspace of <code>lean-toolchain</code> and <code>lake-manifest.json</code> (packages keyed by name) and reports <code>field_conflicts</code>, or <code>field_merged</code>, the merged text to write.",
 evid:[tg("V","<code>fields_iff_spec</code> (the view is every serial explanation), <code>value_local</code>, <code>conflict_local</code>, <code>disjoint_clean</code>, <code>manifest_roundtrip</code>, <code>hist3_hist</code>, <code>printFields_denotes</code>; Lake's whitespace read untrusted-but-checked (<code>manifestOfFile_wsEq</code>). Changes 45, 48-50, 52."),tg("T","<code>tools/fields_check.py</code>: 111,453 histories, 0 mismatches. <code>tools/fields_land_test.sh</code> on the real binary: different deps bumped land clean, the same dep to two revisions conflicts on that field only."),tg("N","the files' bytes are still merged as lines; storing them as fields needs the kind chosen per path from the tree (.gitattributes plan).")],
 ex:`<div class="k">spec/Mochi/Fields/Main.lean:102</div><pre>theorem fields_iff_spec {ops : List Op} (h : Hist ops) (d : Doc) :
    (render ops).Denotes d ↔ SpecDenotes ops d</pre>`},
{id:4,t:"Store refinement",s:"snapshots + pushouts = the spec's content",ev:["V"],
 what:"Snapshots per landed change, merged by pushout (Mimram–Di Giusto universal property), equal the Level A content at every path.",
 evid:[tg("V","<code>union_isPushout</code> (no axioms), <code>graggle_merge_isPushout</code>, <code>head_eq_content</code>.")],
 ex:`<div class="k">spec/Mochi/Store/Snapshot.lean:314</div><pre>theorem head_eq_content {g : Gate R} {s : SnapStore R} (h : SRun M g (init M) s) (p : Path) :
    s.head p = s.repo.content p</pre>`},
{id:5,t:"Crash safety (T10)",s:"acked writes survive any crash; lock-free reads",ev:["V","T"],
 what:"Perennial crashfs-style crash relation over a durable/volatile file model with syscall failures; recovery returns an acknowledged prefix. Read-only commands on a store the daemon has locked read without the lock: log, objects, the dirty marker, log again.",
 evid:[tg("V","<code>t10</code>, <code>t10_stable</code>, <code>cli_recover_*</code>; every mochi command runs the store protocol (Q7); store creation on ext4 and macOS (Q8). <code>lockFree_clean</code>: an accepted lock-free read is a clean store (change 29)."),tg("T","crash injection: tens of millions of executions, 0 violations. <code>tools/lockfree_check.py</code> over every interleaving with the writer (variants without the marker or second log read fail); <code>lockfree_test.sh</code>: 579 local reads during 200 daemon landings, none blocked.")],
 ex:`<div class="k">spec/Mochi/Crash/LockFree.lean:60</div><pre>theorem lockFree_clean {l1 o l2 co cl : Bytes} {m : Ret} (h : lockFree l1 o m l2 = some (co, cl)) :
    fastOK (some co) (some cl) .enoent = some (co, cl)</pre>`},
{id:6,t:"Executable core",s:"mochi CLI, object store, fast layer",ev:["V","M"],
 what:"Executable Lean: content-addressed object store (proved SHA-256), changeset log, snapshot builder, the <code>mochi</code> CLI, and a fast layer proved to give the same outputs. Only file/process I/O is unproved (docs/TCB.md).",
 evid:[tg("V","<code>objHash_spec</code>, <code>built_ok</code>, <code>twin_outputs</code> (fast = proved CLI, unless a hash collision is reported); <code>merge-heads</code> proved at every layer (<code>good_mergeHeads</code>, <code>mh_ok</code>)."),tg("M","one-line edit to a 6,000-line file: 50–70 ms (was 32 s).")],
 ex:`<div class="k">spec/Mochi/Impl/Fast/CliRefine.lean:104</div><pre>theorem twin_outputs {fd rd : Disk} (h : Twin fd rd) (c : Cmd) (files : List (List String × Bytes))
    (hf : Action.err "hash collision\\n" ∉ Fast.run c fd.objs fd.log files)
    (hr : Action.err "hash collision\\n" ∉ Cli.run c rd.objs rd.log files) :
    outputs (Fast.run c fd.objs fd.log files) = outputs (Cli.run c rd.objs rd.log files)</pre>`},
{id:7,t:"Landing engine",s:"CAS main, flags, undo, fast landing",ev:["V","M"],
 what:"The executable engine that lands changes: indexed stale detection, flags recorded as log data, op log with undo, read sets sliced from the workspace's base (C20), and fast spans for large landings (C19).",
 evid:[tg("V","refines Spec/Landing; <code>land_cost</code>: a landing costs the change plus the merge, never the history. <code>reportData_spec</code>: the flags <code>mochi land</code> prints are the spec's (<code>FlagsOK</code>)."),tg("M","on the box, a 20,723-edit landing took 26 s through mochid (C19).")],
 ex:`<div class="k">spec/Mochi/Impl/LandingIndexed.lean:1297</div><pre>theorem land_cost_single {g : Gate R} (G : CGate B g) {is : IState B} {s : State B}
    (H : Rel is s) (I : Inv s) {c : Change R} (hc : c ∈ s.store) (e : Option Nat)
    (h1 : c.deps.length ≤ 1) :
    (is.landC G c.id e).ops ≤ 9 * (1 + c.deps.length + c.reads.length + c.writes.length)</pre>`},
{id:8,t:"Agent workflow",s:"workspaces, stale flags, reports, refresh",ev:["V","T","M","N"],
 what:"What an agent runs: <code>workspace new</code>, <code>land</code> (never blocks), <code>refresh</code>, <code>conflicts</code>, <code>resolve</code>. Stale flags at three grains: files read, declarations used (P5), and modules a built Lean file imports (C15b). A stale or conflicted report carries the changed hunks and both sides, so the agent need not reread files.",
 evid:[tg("V","files: <code>mem_staleBy</code>, <code>staleBy_iff</code>. Declarations: <code>land_decl_same_block</code>, <code>declFlags_ok</code> (C14). Build graph: <code>land_graph_sound</code>, <code>graph_cover</code>, <code>mem_importClosure</code> (change 43, wire v3). Reports: <code>segsOld_segsOf</code>, <code>segsNew_segsOf</code> (24). Refresh: <code>refresh_store</code>, <code>refresh_reads</code> (24), <code>refresh_open</code> (40). Resolve: <code>resolvedBy_sound</code>, <code>resolvedBy_complete</code> (23)."),tg("T","<code>agent_workflow_test.sh</code> (macOS and the box), <code>report_check.py</code>, <code>graph_reads_check.py</code>, <code>graph_reads_spec_test.sh</code> on spec/ (267 modules, 1,099 import edges, about 3 s)."),tg("M","E1 pilot: 2.3M of arm C's 4.2M tokens went to flags <code>resolve</code> could not close, fixed in change 23. Python flags at function level would have raised the same 3 of 3 (change 35), so finer Python read sets were not built."),tg("N","build-graph reads need the agent to run <code>tools/lake_imports.py</code>; Lake's import graph is trusted. C13-Q1: fanotify reads not yet fed into <code>land</code>.")],
 ex:`<div class="k">spec/Mochi/Impl/Agent/CliProof.lean:493</div><pre>theorem refresh_reads (inp : Input) (j : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId)
    (hx : exitOf (refreshOn inp j ws o l st n h) = some exitOk) :
    ∀ p ∈ parseReads inp.reads, fileAt (st.changeView n) p = fileAt (st.changeView h) p</pre>`},
{id:9,t:"Lean facts and proof gates",s:"elaborator in process; P1-P6",ev:["V","T","M","N"],
 what:"Mochi runs Lean's elaborator in its own process (<code>leanfacts</code>) and reads declarations, statement hashes, uses, axioms and <code>sorry</code> off the Environment. <code>mochi land</code> flags a landing that changes a pinned statement, gains an axiom or loses a theorem (P1-P3, C17). C14: two proofs of one statement are not a conflict (P4), declaration read sets (P5), <code>sorry</code> obligations as a claimable queue (P6).",
 evid:[tg("V","C17 (change 16): <code>extractB_mem</code>, <code>exprHash_inj</code>, <code>incrRaw_eq</code>, <code>verdict_ok_iff</code>, <code>verdict_is_spec_gate</code>. C14: <code>p4Rebase_spec</code>, <code>mem_obligations</code>, <code>holder_snoc_claim</code>, <code>queue_store</code>."),tg("T","<code>factscheck</code> on spec/ (16 Lean programs, all <code>Keyed</code>); <code>p4_race_check.sh</code> (2-6 agents racing: main always clean); 4 parallel claims, exactly one wins."),tg("M","Lean leaks about 570 MB per <code>importModules</code>; with an 8,000 MB budget spec/ is 266 modules in 18 processes, 7 min 48 s, peak 9,619 MB (change 38)."),tg("N","nothing on the box writes <code>.mochi/facts</code> at landing, so Mochi's own landings are not gated yet.")],
 ex:`<div class="k">spec/Mochi/Facts/Land.lean:265</div><pre>theorem verdict_ok_iff (hon : pf.on = true) (htip : some b.at? = tip) (hbase : some a.at? = base) :
    (gateVerdict pf (some b) (some a) tip base flags).report.ok = true ↔
      ProofGate pf.pol b.facts a.facts</pre>`},
{id:10,t:"Shared build cache",s:"Lake outputs addressed by input hashes (C15a)",ev:["V","T","M","N"],
 what:"<code>mochi build-cache get/put</code>: .olean, .ilean, traces and C files stored by content, with an index of build steps keyed by their input hashes. A fresh workspace fills <code>.lake/build</code> from the cache instead of rebuilding (change 44).",
 evid:[tg("V","<code>valid_recorded</code>, <code>get_sound</code> (any index text, even hostile: every file written belongs to an entry whose inputs match), <code>plan_nodup</code>, <code>put_get</code>."),tg("T","<code>build_cache_check.py</code> (random indexes with cycles and clashes), <code>build_cache_test.sh</code> (an edit invalidates exactly the module and its importers; corrupt blobs never written)."),tg("M","box: 46.8 s cold, 2.9 s from the cache. MBP: 48.6 s cold, 5.4 s from a local dir; over the home link the 253 MB download is slower than a cold build. 257 of 257 Linux module entries valid on macOS."),tg("N","the box's cache is filled by hand, not after each landing; no garbage collection; executables are relinked.")],
 ex:`<div class="k">spec/Mochi/BuildCache/Proof.lean:202</div><pre>theorem get_sound (ws : WS) (text : String) {o : String × String} (ho : o ∈ getPlan ws text) :
    ∃ k e, find (keyed (decodeIndex text)) k = some e ∧ o ∈ e.outs ∧
      ∀ ph, Recorded (keyed (decodeIndex text)) k ph → ws ph.1 = some ph.2</pre>`},
{id:11,t:"mochid and remote landing",s:"one daemon, a cache of the durable log",ev:["V","T","N"],
 what:"<code>mochid serve</code> holds the canonical store and serves clone, pull, the forge API and landings over HTTPS. Its in-memory state is a cache of the durable log; landings go one at a time through the proved engine and store protocol; reads run in parallel. Workspaces live on the agent's machine (<code>--remote</code>), with output identical to a local command. Retried landings are answered with the original change. Wire protocol versions are checked, and <code>mochi upgrade</code> installs the matching client.",
 evid:[tg("V","<code>remote_eq_local</code>; <code>reply_survives</code>; <code>land_twice</code>, <code>resolve_twice</code>; <code>daemon_run</code> (T10 unchanged), <code>daemon_snaps</code>, <code>load_append</code>, <code>planOn_forge</code>; limits: <code>admit_bounded</code>, <code>landing_reserved</code>, <code>checkHead_cap</code>, <code>checkHead_auth</code>; versions: <code>decodeRespAt_respFor</code>, <code>versionError_encodeResp</code> (29); upgrade: <code>accept_sound</code>, <code>upgradeNeeded_refusal</code> (60)."),tg("T","<code>remote_test.sh</code>: 18 commands local vs remote (also <code>DAEMON=1</code>), identical bytes and output; <code>crash_test.sh</code> and <code>daemon_crash_test.sh</code> (SIGKILL during landings: no acked change lost, none landed twice); <code>limits_test.sh</code>; <code>upgrade_test.sh</code>. Live: deployed change 61, protocol 3."),tg("N","<code>restart_extends</code> is proved, but that only the in-flight batch follows the cache's bytes is checked, not proved. Retries are matched by content, and a P4-rewritten landing is not matched. No memory watchdog on macOS.")],
 ex:`<div class="k">spec/Mochi/Remote/Limits.lean:147</div><pre>theorem landing_reserved (L : Limits) (ld : Load) (h : ld.lands &lt; L.lands) : (admit L ld .land).isSome := by
  simp [admit, h]

/-- Reads never take landing slots. -/
theorem read_keeps_lands {L ld ld'} (h : admit L ld .read = some ld') : ld'.lands = ld.lands := by</pre>`},
{id:12,t:"The forge",s:"static site of proved forge answers",ev:["V","T"],
 what:"mochi.kirancodes.me: files, changes with agent and intent, landings and their flags, conflicts and sides, per-line provenance, history, proofs. Every fact is a proved forge query written to static files at build time; change pages load lazily (28), raw files are served byte for byte, colours come from Pygments at build time, Lean files get outlines. <code>merge heads</code> changes are folded out of the change list (57, 59), and conflicts count only files in main's tree (31).",
 evid:[tg("V","<code>blame_sound</code>, <code>serve_twin</code>; <code>Repo.mem_conflicts</code>, <code>conflicts_nil</code>; <code>fold_path_iff</code>, <code>changes_past_iff</code>, <code>mergeIds_thin</code>."),tg("T","<code>tools/site_check.py</code> opens every view in headless Firefox and reports 4xx/5xx and page errors; <code>forge_check.py</code>.")],
 ex:`<div class="k">spec/Mochi/Forge/Fold.lean:157</div><pre>theorem fold_path_iff {M : List α} {E : List (α × α)} {V : List α} (hV : ∀ e ∈ E, e.1 ∈ V)
    {a b : α} (ha : a ∉ M) (hb : b ∉ M) :
    Path' (foldEdges M E V) a b ↔ Path' E a b</pre>`},
{id:13,t:"Publishing and deploy",s:"forge CI, GitHub mirror, deploy from Mochi",ev:["V","T"],
 what:"After every landing, <code>mochi-after-land</code> rebuilds the forge from a snapshot of the store (the daemon holds the lock) and swaps it in. An hourly timer exports main with <code>mogi export</code> and fast-forwards GitHub's main. <code>deploy-from-mochi.sh</code> builds the box from Mochi's head in a throwaway read-only clone and publishes matching clients under <code>/dl/vN</code>.",
 evid:[tg("V","<code>exportCheck_sound</code>: the exported commit's tree reads back as exactly main's files."),tg("T","live: GitHub's main has <code>mochid</code> mirror commits for changes 34, 50 and 60; <code>/dl/version</code> is 3, built from change 61. Deploys no longer land <code>merge heads</code> changes on the store (13, 15, 17 were; fixed in 30).")],
 ex:`<div class="k">tools/site/mochid/mochi-github-sync:3</div><pre># Mochi at mochi.kirancodes.me is the source of truth; GitHub is a copy for dissemination.
# \`mogi export\` (checked: exportCheck_sound) writes main's files as a commit on branch
# mochi-export of the mirror clone; that commit's tree becomes a new commit whose parent
# is GitHub's current main, pushed to origin main as a fast-forward (never forced).</pre>`},
{id:14,t:"Search, index memory, wasm",s:"index = f(log); reads without op pasts",ev:["V","T","M","N"],
 what:"Search over declarations, provenance and proof dependencies. C21: forge reads no longer build per-op past lists, and deep recursions became loops, so reads use far less memory and the read side runs as wasm (a spike, not deployed).",
 evid:[tg("V","index = f(log); <code>answer_thin</code>, <code>answer_srcOfT</code>, and <code>@[csimp]</code> loop twins (<code>decN_eq_decNTR</code>, <code>Wire.encode_eq_encodeS</code>, ...) (changes 32, 34)."),tg("T","<code>impl_check</code> compares every query against the reference: seeds 1-3, N=200, about 586k checks each, 0 failures. All 20 forge queries and 8 endpoints byte-identical on the live store."),tg("M","mochid per read: <code>changes</code> 2.74 s / 3.79 GB → 0.012 s / 1.68 GB; <code>bundle</code> 4.66 s → 1.43 s. Wasm module 2.55 MB (297 KB brotli); in node every query equals native, 311 MB heap, works on a 250 KB stack."),tg("N","not yet run in a browser (Chrome install broken, Firefox stalls in load); the forge still serves prebuilt files. <code>raws</code> still adds about 1.3 GB per read.")],
 ex:`<div class="k">spec/Mochi/Forge/Thin.lean:240</div><pre>theorem answer_srcOfT (st : FState) (q : Query) : answer (srcOfT st) q = answer (Src.ofF st) q := by
  rw [srcOfT_eq, answer_thin, Agent.srcOfF_eq]</pre>`},
{id:15,t:"mogi (git interop)",s:"import/export as a lens",ev:["V","T","N"],
 what:"git object codec, SHA-1/SHA-256 (copied from lean4-hash and kim-em, proved against FIPS 180-4), import into Mochi trees and export back. The full-history sweep found that every mochi command overflowed the stack once <code>.mochi/objects</code> passed about 20 MB (core's list equality at boot); fixed with a proved tail-recursive equality (change 47).",
 evid:[tg("V","<code>put_get</code>: exporting an imported tree gives back git's hash and objects. <code>listEqTR_iff</code> with <code>@[csimp]</code>, no new axioms."),tg("T","HEAD of 173 repos and 1,383 commits: 0 mismatches. Full-history sweep: 37 MISMATCHes, all this one overflow; old vs fixed on langlib (1,031 files byte-identical), kirancodes.me, vibemacs (change 56)."),tg("N","full-history import with GetPut (C6) and the monorepo import (C7).")],
 ex:`<div class="k">spec/Mochi/Git/Lens.lean:75</div><pre>theorem put_get {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {fuel : Nat} {h : Bytes} {s : Snap} (hi : importTree H fetch fuel h = .ok s) :
    ∃ objs, exportTree H fuel s = some (h, objs) ∧ ∀ p ∈ objs, fetch p.1 = some p.2</pre>`},
{id:16,t:"E1 eval harness",s:"Mochi vs git with Claude Code agents",ev:["T","M","X"],
 what:"Preregistered experiment (tools/experiment/PREREG.md): CooperBench tasks, three agents and a resolver per run, arm A on git, arm C on Mochi, run as Claude Code agents on the box. Guards keep the arms honest and a meter keeps the run inside the token budget.",
 evid:[tg("T","<code>vcs_guard.py</code>: arm C refuses git in any form and logs the attempt; no arm can edit the guards, Claude settings or <code>.mochi/objects</code>/<code>log</code>; an unreadable call is refused. <code>budget_watch.py</code>: hard stop every 5 s with a rate margin (62); price-weighted tokens (39)."),tg("M","pilot: 3 of 4 runs. First pair: arm A 2.05M tokens, arm C 4.20M, of which 2.3M was the resolve bug fixed in change 23. Budget 18.17% used of 15% allowed: the old 60 s watcher let Haiku overshoot on A-r1."),tg("X","whether Mochi saves tokens or faults: pilot C-r1 not run (over budget); the full run is not sized.")],
 ex:`<div class="k">tools/experiment/guard/vcs_guard.py:4</div><pre>Arm C (Mochi, no git): refuses any Bash command that runs git (git, /usr/bin/git,
\`command git\`, \`env git\`, \`xargs git\`, \`sh -c "git ..."\`, ...) and logs a git_attempt
event when E1_RUN is set. Every arm: refuses edits to the guard itself, to Claude
settings, and (arm C) to Mochi's store internals (.mochi/objects, .mochi/log), so an
agent cannot switch the guard off or forge history.</pre>`},
{id:17,t:"Binary level",s:"L → x86 (Kraken), Arm (GDM), Mach-O",ev:["N"],
 what:"Port the proved core to con-agua's L and prove the binaries; replaces the I/O TCB with syscall models.",
 evid:[tg("N","back burner by owner's ordering (C10).")],ex:`<div class="k">docs/design.md:141</div><pre>Lean spec (§3)                               theorems T*, S1, C1
   ⇑ refinement, per function (con-agua's three-layer method)
L programs: mochid, mochi, mochi-fuse
   ⇓ compile_correct     (exists)  x86-64 Linux ELF       Kraken x64      → vibux
   ⇓ compile_correct_a64 (NEW)     AArch64 Linux ELF      GDM semantics   → Linux arm64, Asahi
   ⇓ compile_correct_mac (NEW)     AArch64 Mach-O, Apple ABI, libSystem hooks → macOS</pre>`}
];
