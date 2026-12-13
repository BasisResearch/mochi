const META={title:'Mochi: verified VCS for agents',sub:'<a href="/experiment.html">experiment progress →</a> · Board coord/tasks/ (one file per item) · developed in Mochi (mochi.kirancodes.me) · examples copied from the repo at change 96',now:"<b>Now (Dec 8, evening):</b> M1 (base Mochi, dogfoodable) is done (change 96); the box runs build 85. In progress: E1's fresh comparison on build 85 (the Mochi run is done: 3/3 landed, 1.51M tokens; the git run waits for budget, 37.3% of the 40% cap used). E2's PFR workload is built and self-tested; its git dry run is waiting for budget. The Cove link: every L1 statement is proved (93), the Claude Code adapter is being built (L2, 95), the daemon (L3) and decisions D5/D6 are open. Cove is registered as a second project with an empty store. Landed but not live yet: Markdown preview on the forge (87). Still open: the read side in a browser (C21), the gate on Mochi's own landings. <b>Hover</b> a task or stage; <b>click</b> to pin."};
const S=[
{id:1,t:"Level A/B semantics",s:"repo = set of changes; main = CAS log",ev:["V"],
 what:"A repository is a set of immutable changes; main is one compare-and-swap log with read sets, flags and gates.",
 evid:[tg("V","<code>serializable</code> (S1), <code>content_order_independent</code> (T2), P1-P3 invariants. M1.")],
 ex:`<div class="k">spec/Mochi/Spec/Landing.lean:97</div><pre>theorem serializable {r : Repo R} (c : Change R) (hn : c.id ∉ r.main)
    (past : List (Change R))
    (hpast : ∀ c', c' ∈ past ↔ c' ∈ r.store ∧ InPast r.store c.id c'.id)
    (hsub : ∀ c' ∈ past, c'.id ∈ r.main)
    (fresh : ¬ Stale r c) :</pre>`},
{id:2,t:"Merge theory",s:"lines + trees, Pijul-faithful",ev:["V","T"],
 what:"Each file kind's merge equals a serial specification.",
 evid:[tg("V","<code>graggle_iff_spec</code>, <code>tree_iff_spec</code>; design decisions accepted by Kiran (H1, change 92). M1."),tg("T","111k (lines) and 35k (trees) brute-force histories.")],
 ex:`<div class="k">spec/Mochi/Lines/Main.lean:18</div><pre>theorem graggle_iff_spec {ops : List Op} (h : Hist ops) (d : Doc) :
    GraggleDenotes ops d ↔ SpecDenotes ops d</pre>`},
{id:3,t:"Typed merges for Lake files",s:"lean-toolchain, lake-manifest.json per field (C15c)",ev:["V","T","N"],
 what:"<code>lean-toolchain</code> and <code>lake-manifest.json</code> merge per field (packages keyed by name); <code>mochi land</code> reports <code>field_conflicts</code> or <code>field_merged</code>.",
 evid:[tg("V","<code>fields_iff_spec</code>, <code>disjoint_clean</code>, <code>printFields_denotes</code> (changes 45-52)."),tg("T","<code>fields_check.py</code>: 111,453 histories; <code>fields_land_test.sh</code>."),tg("N","the bytes still merge as lines; storing them as fields needs a per-path kind.")],
 ex:`<div class="k">spec/Mochi/Fields/Main.lean:102</div><pre>theorem fields_iff_spec {ops : List Op} (h : Hist ops) (d : Doc) :
    (render ops).Denotes d ↔ SpecDenotes ops d</pre>`},
{id:4,t:"Store refinement",s:"snapshots + pushouts = the spec's content",ev:["V"],
 what:"Snapshots merged by pushout equal the Level A content at every path.",
 evid:[tg("V","<code>union_isPushout</code>, <code>head_eq_content</code>. M1.")],
 ex:`<div class="k">spec/Mochi/Store/Snapshot.lean:314</div><pre>theorem head_eq_content {g : Gate R} {s : SnapStore R} (h : SRun M g (init M) s) (p : Path) :
    s.head p = s.repo.content p</pre>`},
{id:5,t:"Crash safety (T10)",s:"acked writes survive; lock-free reads; EINTR",ev:["V","T"],
 what:"Recovery returns an acknowledged prefix. Read-only commands read the daemon's store without the lock. Every store system call is retried when a signal interrupts it (change 73): the lock is taken in C, because Lean's <code>Handle.tryLock</code> crashes on EINTR, and writes continue after a partial write.",
 evid:[tg("V","<code>t10</code>, <code>t10_stable</code>, <code>lockFree_clean</code>. M1."),tg("T","crash injection, tens of millions of executions. <code>eintr_test.sh</code>: a shim fails a quarter of the <code>.mochi</code> calls with EINTR and makes writes partial, and the output and store stay the same; a pull stays byte-identical; the lock is taken under SIGALRM every 200 µs.")],
 ex:`<div class="k">spec/c/mochi_fs.c:12</div><pre>static int open_r(const char *p, int flags, int mode) {
  int fd;
  do fd = open(p, flags, mode); while (fd &lt; 0 && errno == EINTR);
  return fd;
}</pre>`},
{id:6,t:"Executable core",s:"mochi CLI, object store, fast layer",ev:["V","M"],
 what:"Executable Lean: object store, log, snapshots, the <code>mochi</code> CLI, and a fast layer with the same outputs. Only I/O is trusted.",
 evid:[tg("V","<code>twin_outputs</code>, <code>built_ok</code>. M1."),tg("M","one-line edit to a 6,000-line file: 50–70 ms.")],
 ex:`<div class="k">spec/Mochi/Impl/Fast/CliRefine.lean:104</div><pre>theorem twin_outputs {fd rd : Disk} (h : Twin fd rd) (c : Cmd) (files : List (List String × Bytes))
    (hf : Action.err "hash collision\\n" ∉ Fast.run c fd.objs fd.log files)
    (hr : Action.err "hash collision\\n" ∉ Cli.run c rd.objs rd.log files) :
    outputs (Fast.run c fd.objs fd.log files) = outputs (Cli.run c rd.objs rd.log files)</pre>`},
{id:7,t:"Landing engine",s:"CAS main, flags, undo, fast landing",ev:["V","M"],
 what:"Indexed stale detection, flags as log data, undo, read sets sliced from the base (C20), fast spans (C19).",
 evid:[tg("V","<code>land_cost</code>, <code>reportData_spec</code>. M1."),tg("M","a 20,723-edit landing in 26 s through mochid.")],
 ex:`<div class="k">spec/Mochi/Impl/LandingIndexed.lean:1297</div><pre>theorem land_cost_single {g : Gate R} (G : CGate B g) {is : IState B} {s : State B}
    (H : Rel is s) (I : Inv s) {c : Change R} (hc : c ∈ s.store) (e : Option Nat)
    (h1 : c.deps.length ≤ 1) :
    (is.landC G c.id e).ops ≤ 9 * (1 + c.deps.length + c.reads.length + c.writes.length)</pre>`},
{id:8,t:"Agent workflow",s:"flags, reports, refresh, no silent drops",ev:["V","T","M","N"],
 what:"<code>workspace new</code>, <code>land</code>, <code>refresh</code>, <code>conflicts</code>, <code>resolve</code>. Stale flags on files, declarations (P5) and imported modules (C15b). Reports carry changed hunks and both sides. <b>No silent drops</b> (change 84): an edit to a file that a landing removed without seeing it is listed as a dropped <code>F</code> item, with its lines, until a change that saw it settles it. Conflicts count only files in main's tree (31), plus dropped and tree items (84). A land from a conflicted base is refused; <code>workspace new</code> works on a conflicted tree.",
 evid:[tg("V","<code>no_silent_drop</code>, <code>settles_sound</code>, <code>mem_dropped</code>, <code>treeConflicts_nil</code>, <code>lenientTree_clean</code> (84); <code>Repo.mem_conflicts</code>, <code>conflicts_nil</code> (31); <code>refresh_reads</code>, <code>segsOld_segsOf</code> (24); <code>resolvedBy_sound</code> (23); <code>land_graph_sound</code> (43)."),tg("T","<code>tools/drop_check.py</code>; the E1 r3 scenario in <code>agent_workflow_test.sh</code>; <code>report_check.py</code>, <code>graph_reads_check.py</code>."),tg("M","found by E1 pilot C-r3: a resolve silently dropped another agent's <code>IsRegex</code> and left main's tree conflicted with no item listed."),tg("N","build-graph reads need <code>lake_imports.py</code> first; fanotify reads not yet fed into <code>land</code> (C13-Q1).")],
 ex:`<div class="k">spec/Mochi/Impl/Agent/Dropped.lean:160</div><pre>theorem no_silent_drop (src : Repo.Src) {c : Change R} (hc : c ∈ src.landed) {f : Nat}
    (hw : fileKey f ∈ c.writes) :
    gone src f = false ∨ (∃ r ∈ src.landed, settles src f c r = true) ∨
      ∃ cs, (f, cs) ∈ dropped src ∧ c.id ∈ cs</pre>`},
{id:9,t:"Lean facts and proof gates",s:"elaborator in process; P1-P6",ev:["V","T","M","N"],
 what:"<code>leanfacts</code> runs Lean's elaborator in process; <code>mochi land</code> flags a changed pinned statement, a new axiom or a lost theorem (C17). P4: two proofs of one statement do not conflict; P6: <code>sorry</code> obligations as a queue (C14). <code>LEANFACTS_BUDGET_MB</code> extracts a Mathlib-sized project one module per pass (83).",
 evid:[tg("V","<code>extractB_mem</code>, <code>verdict_is_spec_gate</code>, <code>p4Rebase_spec</code>, <code>mem_obligations</code>. M1."),tg("T","<code>factscheck</code> on spec/; <code>p4_race_check.sh</code>; the E2 self-test (a weakened pinned statement lands flagged)."),tg("M","spec/ under an 8,000 MB budget: 266 modules, 18 processes, 7 min 48 s."),tg("N","Mochi's own landings are not gated: nothing on the box writes <code>.mochi/facts</code> at landing.")],
 ex:`<div class="k">spec/Mochi/Facts/Land.lean:265</div><pre>theorem verdict_ok_iff (hon : pf.on = true) (htip : some b.at? = tip) (hbase : some a.at? = base) :
    (gateVerdict pf (some b) (some a) tip base flags).report.ok = true ↔
      ProofGate pf.pol b.facts a.facts</pre>`},
{id:10,t:"Build cache and disk",s:"shared Lake cache; copy-on-write workspaces",ev:["V","T","M","N"],
 what:"<code>mochi build-cache get/put</code> (C15a, 44). Since change 68, workspace files of 8 KB or more and build outputs are copy-on-write clones from one per-machine cache (<code>~/.cache/mochi/cas</code>; <code>clonefile</code> on APFS, <code>FICLONE</code> on btrfs/XFS, written normally on ext4). Also <code>workspace status</code>, <code>workspace gc</code>, <code>workspace list</code> (with the server's stale list), a free-space floor (default 10G), and <code>mochi status</code>.",
 evid:[tg("V","<code>get_sound</code>, <code>valid_recorded</code>, <code>put_get</code>; <code>statusActs_all</code> (status only prints)."),tg("T","<code>disk_test.sh</code>: files equal <code>mochi show --at BASE</code> for cloned, uncloned and fallback workspaces, after edits, landing, refresh and a damaged blob; ten workspaces of a 4 MB file take no extra space on APFS. <code>build_cache_test.sh</code>."),tg("M","box: 46.8 s cold, 2.9 s cached; MBP: 48.6 s cold, 5.4 s from a local cache."),tg("N","the box's cache is filled by hand; no GC of the cache itself.")],
 ex:`<div class="k">spec/Mochi/BuildCache/Proof.lean:202</div><pre>theorem get_sound (ws : WS) (text : String) {o : String × String} (ho : o ∈ getPlan ws text) :
    ∃ k e, find (keyed (decodeIndex text)) k = some e ∧ o ∈ e.outs ∧
      ∀ ph, Recorded (keyed (decodeIndex text)) k ph → ws ph.1 = some ph.2</pre>`},
{id:11,t:"mochid, projects, upgrade",s:"one daemon per project; build-aware clients",ev:["V","T","N"],
 what:"Each project's <code>mochid serve</code> holds its store; memory is a cache of the durable log; landings go one at a time, reads in parallel; DoS limits; retried landings get the original change. <b>Multi-project hosting</b> (81): a registry, one daemon per project at <code>/NAME/api</code> (mochi stays the bare URL), per-project tokens, forge pages and mirrors; Cove is registered. <b>Build-aware upgrade</b> (75): deploys stamp the change into the client, and <code>mochi upgrade</code> fetches a newer build of the same protocol.",
 evid:[tg("V","<code>remote_eq_local</code>, <code>daemon_run</code>, <code>land_twice</code>, <code>landing_reserved</code>; <code>route_project</code>, <code>route_sound</code>, <code>route_injective</code>, <code>parse_valid</code> (81); <code>needsFetch_build</code>, <code>needsFetch_sound</code>, <code>acceptBuild_sound</code> (75)."),tg("T","<code>remote_test.sh</code>, <code>daemon_crash_test.sh</code>, <code>limits_test.sh</code>, <code>upgrade_test.sh</code>; <code>projects_test.sh</code>: Caddy agrees with <code>route</code> on 400 paths, two daemons with separate tokens stay apart. Live: protocol 3, build 85; <code>/cove/api</code> answers."),tg("N","only the in-flight batch follows the cache's bytes: checked, not proved. Cove's store is empty and it has no forge page yet.")],
 ex:`<div class="k">spec/Mochi/Remote/Projects.lean:187</div><pre>theorem route_project {ps : List Project} (hv : Valid ps) {p : Project} (hp : p ∈ ps) (r : String)
    (rest : List String) :
    route ps (p.name :: "api" :: r :: rest) = some (p.port, "api" :: r :: rest)</pre>`},
{id:12,t:"The forge",s:"static site of proved forge answers",ev:["V","T","N"],
 what:"Files, changes, landings and flags, conflicts and sides, per-line provenance, history, proofs. Everything comes from proved queries and is written to static files: lazy change pages, raw files, Pygments colours, Lean outlines, <code>merge heads</code> folded out. Change 87 renders Markdown like GitHub, with a Preview | Code toggle and coloured fenced blocks, for files and READMEs.",
 evid:[tg("V","<code>blame_sound</code>, <code>serve_twin</code>, <code>fold_path_iff</code>, <code>conflicts_nil</code>."),tg("T","<code>site_check.py</code> opens every view in headless Firefox, including a Markdown file rendered, as code and at a line range."),tg("N","the live forge (built 20:06 UTC) does not have the Markdown preview yet.")],
 ex:`<div class="k">spec/Mochi/Forge/Fold.lean:157</div><pre>theorem fold_path_iff {M : List α} {E : List (α × α)} {V : List α} (hV : ∀ e ∈ E, e.1 ∈ V)
    {a b : α} (ha : a ∉ M) (hb : b ∉ M) :
    Path' (foldEdges M E V) a b ↔ Path' E a b</pre>`},
{id:13,t:"Publishing and deploy",s:"forge CI, GitHub mirror, deploy from Mochi",ev:["V","T"],
 what:"After each landing a project's forge is rebuilt from a snapshot of its store. An hourly timer per project mirrors main to GitHub as a fast-forward, also from a snapshot (81 fixed it hanging on the daemon's lock). <code>deploy-from-mochi.sh</code> builds from Mochi's head and publishes clients under <code>/dl/vN</code>.",
 evid:[tg("V","<code>exportCheck_sound</code>."),tg("T","live: GitHub's main carries <code>mochid</code> mirror commits; <code>/dl/v3/head</code> is build 85.")],
 ex:`<div class="k">tools/site/mochid/projects</div><pre>mochi 7878 BasisResearch/mochi main
cove  7879 kiranandcode/cove   cove</pre>`},
{id:14,t:"Search, index memory, wasm",s:"index = f(log); reads without op pasts",ev:["V","T","M","N"],
 what:"Search over declarations, provenance and proof dependencies. C21: forge reads build no per-op past lists, and deep recursions are now loops.",
 evid:[tg("V","index = f(log); <code>answer_srcOfT</code>, <code>@[csimp]</code> loop twins (32, 34)."),tg("T","<code>impl_check</code>: about 586k checks per seed, 0 failures."),tg("M","mochid <code>changes</code>: 2.74 s / 3.79 GB → 0.012 s / 1.68 GB; wasm in node equals native."),tg("N","not yet run in a browser; <code>raws</code> still adds 1.3 GB per read.")],
 ex:`<div class="k">spec/Mochi/Forge/Thin.lean:240</div><pre>theorem answer_srcOfT (st : FState) (q : Query) : answer (srcOfT st) q = answer (Src.ofF st) q := by
  rw [srcOfT_eq, answer_thin, Agent.srcOfF_eq]</pre>`},
{id:15,t:"mogi (git interop)",s:"import/export as a lens",ev:["V","T","N"],
 what:"git codec and SHA-1/SHA-256, import into Mochi trees and export back. Stack overflow on stores over about 20 MB fixed with a proved loop (47).",
 evid:[tg("V","<code>put_get</code>, <code>listEqTR_iff</code>."),tg("T","HEAD of 173 repos: 0 mismatches; all 37 full-history MISMATCHes were the overflow (56)."),tg("N","full-history GetPut (C6), monorepo import (C7).")],
 ex:`<div class="k">spec/Mochi/Git/Lens.lean:75</div><pre>theorem put_get {H : HashFn} {fetch : Bytes → Option ByteArray} (hv : Verified H fetch)
    {fuel : Nat} {h : Bytes} {s : Snap} (hi : importTree H fetch fuel h = .ok s) :
    ∃ objs, exportTree H fuel s = some (h, objs) ∧ ∀ p ∈ objs, fetch p.1 = some p.2</pre>`},
{id:16,t:"E1: Mochi vs git",s:"pilot closed; fresh comparison on build 85",ev:["T","M","X"],
 what:"Preregistered: CooperBench task sets, three agents and a resolver, arm A on git, arm C on Mochi, Claude Code on the box. The PREREG amendment of Dec 8 evening (89, Kiran: D1 option a) puts change 84 in arm C, makes every earlier run a pilot, and starts a fresh comparison on build 85 in schedule order. The experiment page shows the comparison and the pilot separately (90).",
 evid:[tg("T","guards: arm C refuses git in any form; no arm edits the guards or Mochi's log; <code>budget_watch.py</code> stops runs within 5 s."),tg("M","comparison: e1-0589-C done, 3/3 landed, 2/3 pass (2/2 without the IsEmail task defect, 94), 0 handoffs, nothing dropped, 1.51M tokens. Pilot: arm A 3 Opus runs (8/9 pass), arm C 4 (C-r3 hit the bug fixed in 84). Budget 37.29% used of the 40% cap."),tg("X","e1-0933-A not run: 1.54M tokens left, a git run takes 1.68-2.05M. No result yet.")],
 ex:`<div class="k">tools/experiment/PREREG.md:162</div><pre>### 2026-12-08 (evening): Mochi change 84 in arm C; the runs so far are the pilot (approved by Kiran, D1 option a)</pre>`},
{id:17,t:"E2: PFR Lean workload",s:"parallel proof filling (W4)",ev:["T","N"],
 what:"Workload 4 (83): PFR at <code>6569112</code> (Lean v4.34.0) with proofs replaced by <code>sorry</code> along its blueprint (218 nodes, 497 edges). Arm C lands through the facts gate; a grader checks statements and axioms. Same harness and guards as E1.",
 evid:[tg("T","<code>selftest.sh</code> with scripted agents: in git, a proof race conflicts and a weakened pinned statement lands silently; in Mochi, the second proof is dropped (<code>p4_dropped</code>) and the weakening is flagged. Arm C dry run on Opus: 3/3 proved and graded, gate exact."),tg("N","arm A's dry run and every real run wait for budget (E2 blocked on E1).")],
 ex:`<div class="k">tools/experiment/w4/README.md:9</div><pre>- **PFR** (github.com/teorth/pfr, Apache-2.0) at **\`6569112\`** (2026-09-17, "bump mathlib to db1c574"),
  Lean **v4.34.0**, Mathlib **\`db1c5741\`**. Not PFR's head (\`33488bf\`, v4.37.0-rc1): C17's elaborator</pre>`},
{id:18,t:"Cove link",s:"native protocol for remote sessions",ev:["V","T","N","X"],
 what:"A protocol for Cove's remote sessions over UDP on the tailnet, everything in Lean (<code>docs/link-protocol.md</code>). Designed in 80 and revised after Kiran's review in 91: a timed model with a grace period, client and daemon restarts, sleep, Tailnet Lock, the session lifecycle. Every statement proved in 93 (L1). The Claude Code adapter (L2, 95) has typed events and a typed send, with a message table whose operations are steps of the model.",
 evid:[tg("V","<code>reliable_no_loss</code>, <code>latency</code>, <code>good_no_loss</code>, <code>rr_wait</code>, <code>no_vanish</code>, <code>reboot_resumes</code>, <code>Idem.handle_twice</code>; adapter <code>deliver_step</code>, <code>hook_step</code>. Standard axioms only."),tg("T","<code>tools/link_check.py</code>: 5,000 schedules of 80 steps per seed, and each of 14 broken designs rejected; <code>cove_link_test.sh</code>."),tg("N","L2 in progress; the daemon and UDP carrier (L3), mochid over the link (L4) and Tailnet Lock (L5) not started."),tg("X","D5 (a session killed while attached) and D6 (the C shim in the TCB) await Kiran.")],
 ex:`<div class="k">spec/Mochi/Link/Spec.lean:54</div><pre>theorem reliable_no_loss {α} {s : Stream α} (h : Reachable s) (hm : s.cfg.policy = .reliable) :
    s.tx.lost = [] :=
  Stream.reliable_no_loss h hm</pre>`},
{id:19,t:"Binary level",s:"L → x86 (Kraken), Arm (GDM), Mach-O",ev:["N"],
 what:"Port the proved core to con-agua's L and prove the binaries.",
 evid:[tg("N","back burner (C10).")],
 ex:`<div class="k">docs/design.md:143</div><pre>L programs: mochid, mochi, mochi-fuse
   ⇓ compile_correct     (exists)  x86-64 Linux ELF       Kraken x64      → vibux</pre>`}
];
