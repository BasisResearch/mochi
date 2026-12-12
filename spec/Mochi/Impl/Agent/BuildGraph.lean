import Mochi.Search.Proof.Closure
import Mochi.Impl.Agent.Engine
import Mochi.Impl.WorkspaceDefs

/-!
# C15b: build-graph read sets

A change built its Lean files against the modules they import, so it read
those modules even if it never opened them. `mochi land` adds them to the
change's read set: the files reachable, by Lake's import edges, from the Lean
files the change writes (and those files themselves). The engine then flags
the landing stale when an unseen landing changed any of them (`FlagsOK`), at
the file level, with no new engine (`docs/proof-plan-c15b.md`).

* **The graph is Lake's.** `tools/lake_imports.sh WS` asks Lake
  (`lake query +M:imports`) for every module of every Lake package in the
  workspace and writes `WS/.mochi/imports`: one line per module, its file and
  the files of its direct imports, tab-separated, workspace-relative. A module
  outside the workspace (Lean's own, or a dependency's) is replaced by the
  package's `lake-manifest.json` and `lean-toolchain`, which pin it. Lake's
  answer is trusted (`docs/TCB.md`); everything below quantifies over the
  graph.
* `importClosure g roots`: the roots and every file reachable from one by
  import edges, by C9's proved worklist (`Search.reach`). `mem_importClosure`:
  exactly `Star (Imports g)` from a root.
* **Against the change's own graph** (`graph_flagged`): if the read set covers
  the closure and an unseen landed change wrote the file at a path in it, the
  landing's flags have `stale`.
* **Against `main`'s graph** (`graph_cover`, `land_graph_sound`): a module
  `main` imports after the landing may not be one the change's graph has. But
  a file nobody unseen wrote imports on `main` what it imports in the change's
  view, so a path in `main`'s graph from a root to a changed module passes
  through a first changed file, and that file is in the change's closure. So
  every module reachable on `main` that an unseen landing changed is caught.
  Brute force first: `tools/graph_reads_check.py`, including the mutants that
  show the roots and the agreement hypothesis are both needed.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl

/-! ## Reachability -/

/-- Zero or more steps of `R`, head first. -/
inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Star R a a
  | head {a b c : α} : R a b → Star R b c → Star R a c

theorem Star.snoc {α : Type} {R : α → α → Prop} {a b c : α} (h : Star R a b) (e : R b c) : Star R a c := by
  induction h with
  | refl _ => exact .head e (.refl _)
  | head h _ ih => exact .head h (ih e)

theorem Star.trans {α : Type} {R : α → α → Prop} {a b c : α} (h : Star R a b) (h' : Star R b c) :
    Star R a c := by
  induction h with
  | refl _ => exact h'
  | head h _ ih => exact .head h (ih h')

theorem Star.of_transGen {α : Type} {R : α → α → Prop} {a b : α} (h : Relation.TransGen R a b) :
    Star R a b := by
  induction h with
  | single e => exact .head e (.refl _)
  | tail _ e ih => exact ih.snoc e

theorem Star.mono {α : Type} {R R' : α → α → Prop} (hR : ∀ a b, R a b → R' a b) {a b : α}
    (h : Star R a b) : Star R' a b := by
  induction h with
  | refl _ => exact .refl _
  | head e _ ih => exact .head (hR _ _ e) ih

/-! ## Lake's import graph -/

/-- Each module's file and the files of its direct imports (workspace paths).
A file may have more than one entry; its imports are all of them. -/
abbrev IGraph := List (List String × List (List String))

/-- `a` imports `b` directly. -/
def Imports (g : IGraph) (a b : List String) : Prop := ∃ e ∈ g, e.1 = a ∧ b ∈ e.2

/-- Every file the graph mentions, once each. -/
def gNodes (g : IGraph) : List (List String) :=
  (g.flatMap fun e => e.1 :: e.2).foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

theorem mem_dedupFold (xs acc : List (List String)) (y : List String) :
    y ∈ xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hx : acc.contains x = true
    · simp only [hx, ite_true]
      have : x ∈ acc := by simpa using hx
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl this
          · exact Or.inr h
    · simp only [hx]
      simp only [Bool.false_eq_true, ite_false, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem mem_gNodes {g : IGraph} {y : List String} : y ∈ gNodes g ↔ ∃ e ∈ g, y = e.1 ∨ y ∈ e.2 := by
  unfold gNodes
  rw [mem_dedupFold]
  simp only [List.not_mem_nil, false_or, List.mem_flatMap, List.mem_cons]

/-- A node's number: its index in `gNodes` (`gNodes.length` if absent). -/
def gIdx (g : IGraph) (p : List String) : Nat := (gNodes g).idxOf p

/-- The adjacency array, by node number. -/
def gAdj (g : IGraph) : Array (List Nat) :=
  ((gNodes g).map fun a => ((g.filter (·.1 == a)).flatMap (·.2)).map (gIdx g)).toArray

/-- `gAdj` with the node list computed once, not once per edge (`gIdx`); C27-R-resolve-reads. -/
def gAdjF (g : IGraph) : Array (List Nat) :=
  let ns := gNodes g
  (ns.map fun a => ((g.filter (·.1 == a)).flatMap (·.2)).map fun p => ns.idxOf p).toArray

@[csimp] theorem gAdj_eq_F : @gAdj = @gAdjF := by
  funext g; rfl

theorem gIdx_lt {g : IGraph} {p : List String} (h : p ∈ gNodes g) : gIdx g p < (gNodes g).length :=
  List.idxOf_lt_length_of_mem h

theorem gNodes_gIdx {g : IGraph} {p : List String} (h : p ∈ gNodes g) :
    (gNodes g)[gIdx g p]'(gIdx_lt h) = p :=
  List.getElem_idxOf (gIdx_lt h)

theorem gAdj_size (g : IGraph) : (gAdj g).size = (gNodes g).length := by
  simp [gAdj]

theorem gAdj_get {g : IGraph} {i : Nat} (hi : i < (gNodes g).length) :
    (gAdj g)[i]?.getD [] = (((g.filter (·.1 == (gNodes g)[i])).flatMap (·.2)).map (gIdx g)) := by
  simp [gAdj, hi]

/-- An edge of the numbered graph is an import between the nodes. -/
theorem edge_imports {g : IGraph} {i j : Nat} (h : Search.Edge (gAdj g) i j) :
    ∃ (hi : i < (gNodes g).length) (hj : j < (gNodes g).length),
      Imports g ((gNodes g)[i]) ((gNodes g)[j]) := by
  obtain ⟨hm, hjs⟩ := h
  rw [gAdj_size] at hjs
  have hi : i < (gNodes g).length := by
    rcases Nat.lt_or_ge i (gNodes g).length with hi | hi
    · exact hi
    · exfalso
      rw [Array.getElem?_eq_none (by rw [gAdj_size]; omega)] at hm
      simp at hm
  refine ⟨hi, hjs, ?_⟩
  rw [gAdj_get hi] at hm
  simp only [List.mem_map, List.mem_flatMap, List.mem_filter, beq_iff_eq] at hm
  obtain ⟨b, ⟨e, ⟨he, hea⟩, hb⟩, rfl⟩ := hm
  have hbn : b ∈ gNodes g := mem_gNodes.2 ⟨e, he, Or.inr hb⟩
  refine ⟨e, he, hea, ?_⟩
  rw [gNodes_gIdx hbn]; exact hb

theorem imports_edge {g : IGraph} {a b : List String} (h : Imports g a b) :
    a ∈ gNodes g ∧ b ∈ gNodes g ∧ Search.Edge (gAdj g) (gIdx g a) (gIdx g b) := by
  obtain ⟨e, he, rfl, hb⟩ := h
  have ha : e.1 ∈ gNodes g := mem_gNodes.2 ⟨e, he, Or.inl rfl⟩
  have hbn : b ∈ gNodes g := mem_gNodes.2 ⟨e, he, Or.inr hb⟩
  refine ⟨ha, hbn, ?_, by rw [gAdj_size]; exact gIdx_lt hbn⟩
  rw [gAdj_get (gIdx_lt ha), gNodes_gIdx ha]
  simp only [List.mem_map, List.mem_flatMap, List.mem_filter, beq_iff_eq]
  exact ⟨b, ⟨e, ⟨he, rfl⟩, hb⟩, rfl⟩

theorem transGen_edge_imports {g : IGraph} {i j : Nat} (h : Relation.TransGen (Search.Edge (gAdj g)) i j) :
    ∃ (hi : i < (gNodes g).length) (hj : j < (gNodes g).length),
      Star (Imports g) ((gNodes g)[i]) ((gNodes g)[j]) := by
  induction h with
  | single e =>
    obtain ⟨hi, hj, hg⟩ := edge_imports e
    exact ⟨hi, hj, .head hg (.refl _)⟩
  | tail _ e ih =>
    obtain ⟨hi, hb, hs⟩ := ih
    obtain ⟨hb', hj, hg⟩ := edge_imports e
    exact ⟨hi, hj, hs.snoc hg⟩

/-- The files reachable from `a` by one or more imports, as node numbers. -/
theorem transGen_imports_edge {g : IGraph} {a b : List String}
    (h : Relation.TransGen (Imports g) a b) :
    Relation.TransGen (Search.Edge (gAdj g)) (gIdx g a) (gIdx g b) := by
  induction h with
  | single e => exact .single (imports_edge e).2.2
  | tail _ e ih => exact .tail ih (imports_edge e).2.2

theorem star_cases {α : Type} {R : α → α → Prop} {a b : α} (h : Star R a b) :
    a = b ∨ Relation.TransGen R a b := by
  induction h with
  | refl _ => exact Or.inl rfl
  | head e _ ih =>
    rcases ih with rfl | ih
    · exact Or.inr (.single e)
    · exact Or.inr (Relation.TransGen.trans (.single e) ih)

/-! ## The closure -/

/-- The roots and every file reachable from one by import edges. -/
def importClosure (g : IGraph) (roots : List (List String)) : List (List String) :=
  let ns := gNodes g
  let adj := gAdj g
  roots.flatMap fun r => r :: (Search.reach adj (gIdx g r)).filterMap fun j => ns[j]?

/-- `importClosure` with each root's number found in the node list computed once. -/
def importClosureF (g : IGraph) (roots : List (List String)) : List (List String) :=
  let ns := gNodes g
  let adj := gAdj g
  roots.flatMap fun r => r :: (Search.reach adj (ns.idxOf r)).filterMap fun j => ns[j]?

@[csimp] theorem importClosure_eq_F : @importClosure = @importClosureF := by
  funext g roots; rfl

/-- **The closure is reachability in Lake's graph.** -/
theorem mem_importClosure (g : IGraph) (roots : List (List String)) (q : List String) :
    q ∈ importClosure g roots ↔ ∃ r ∈ roots, Star (Imports g) r q := by
  unfold importClosure
  simp only [List.mem_flatMap, List.mem_cons, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, h | ⟨j, hj, hq⟩⟩
    · exact ⟨r, hr, h ▸ .refl _⟩
    · refine ⟨r, hr, ?_⟩
      rw [Search.mem_reach] at hj
      obtain ⟨hi, hjn, hs⟩ := transGen_edge_imports hj
      have hrn : r ∈ gNodes g := by
        by_cases hn : r ∈ gNodes g
        · exact hn
        · exfalso
          have : gIdx g r = (gNodes g).length := List.idxOf_eq_length hn
          omega
      rw [gNodes_gIdx hrn] at hs
      rw [List.getElem?_eq_getElem hjn] at hq
      cases hq
      exact hs
  · rintro ⟨r, hr, hs⟩
    refine ⟨r, hr, ?_⟩
    rcases star_cases hs with rfl | ht
    · exact Or.inl rfl
    · right
      have he := transGen_imports_edge ht
      refine ⟨gIdx g q, (Search.mem_reach _ _ _).2 he, ?_⟩
      have hqn : q ∈ gNodes g := by
        cases ht with
        | single e => exact (imports_edge e).2.1
        | tail _ e => exact (imports_edge e).2.1
      rw [List.getElem?_eq_getElem (gIdx_lt hqn), gNodes_gIdx hqn]

/-! ## No missed staleness against `main`'s graph

`IC` is the change's graph, `IM` `main`'s after the landing, and `U` the files
an unseen landing wrote. A file nobody unseen wrote imports on `main` only what
it imports in the change's view (`hagree`: Lake's imports of a module are read
off its file). -/

/-- **A path in `main`'s graph to a changed file passes through a changed file
the change's graph reaches.** -/
theorem graph_cover {IC IM : List String → List String → Prop} {U : List String → Prop}
    (hagree : ∀ a b, ¬ U a → IM a b → IC a b) {r q : List String} (h : Star IM r q) (hq : U q) :
    ∃ m, Star IC r m ∧ U m := by
  induction h with
  | refl a => exact ⟨a, .refl _, hq⟩
  | @head a b c e _ ih =>
    by_cases ha : U a
    · exact ⟨a, .refl _, ha⟩
    · obtain ⟨m, hm, hu⟩ := ih hq
      exact ⟨m, .head (hagree _ _ ha e) hm, hu⟩

/-! ## Through the engine -/

/-- A read path's key (the live file at it in the base tree) is in the read set
of any list of paths that has it. -/
theorem readKeys_mono {tops : List Tree.Op} {ns ns' : List (List String)} (h : ∀ q ∈ ns, q ∈ ns')
    {k : Path} (hk : k ∈ readKeys tops ns) : k ∈ readKeys tops ns' := by
  unfold readKeys at hk ⊢
  split at hk
  · simp at hk
  · simp only [List.mem_filterMap] at hk ⊢
    obtain ⟨q, hq, hk⟩ := hk
    exact ⟨q, h q hq, hk⟩

/-- Some landed change `c` had not seen wrote the base file at path `q`. -/
def UnseenWrote (S : List (Change R)) (M : List ChangeId) (c : Change R) (tops : List Tree.Op)
    (q : List String) : Prop :=
  ∃ k ∈ readKeys tops [q], ∃ c' ∈ (⟨S, M⟩ : Repo R).landed, ¬ InPast S c.id c'.id ∧ c'.id ≠ c.id ∧
    k ∈ c'.writes

/-- **Against the change's graph.** The change's read set is the base tree's
keys at paths `names` (what `snapshot` records: `fsnapshot_eq`), and `names`
covers the import closure of `roots`. If an unseen landed change wrote the
file at a path the roots reach, `mochi land` reports `stale`. -/
theorem graph_flagged {S : List (Change R)} {M : List ChangeId} {c : Change R} {is : IS} {r : Report}
    (hc : c ∈ S) (h : landReport S M c = .ok (is, r)) {tops : List Tree.Op} {names : List (List String)}
    (hreads : c.reads = readKeys tops names) {g : IGraph} {roots : List (List String)}
    (hcov : ∀ q ∈ importClosure g roots, q ∈ names) {q : List String}
    (hq : ∃ r ∈ roots, Star (Imports g) r q) (hw : UnseenWrote S M c tops q) :
    Flag.stale ∈ r.flags := by
  have hok := landReport_flags hc h
  apply hok.stale.2
  obtain ⟨k, hk, c', hc', hp, hne, hkw⟩ := hw
  refine ⟨c', hc', hp, hne, k, ?_, hkw⟩
  rw [hreads]
  refine readKeys_mono (fun x hx => ?_) hk
  simp only [List.mem_singleton] at hx
  subst hx
  exact hcov _ ((mem_importClosure g roots _).2 hq)

/-- **Against `main`'s graph: no missed staleness for imported modules.** `gM`
is Lake's graph of `main` after the landing. If every file no unseen landing
wrote imports on `main` what it imports in the change's graph `g` (Lake reads
a module's imports off its file), then a module reachable on `main` from a
file the change built, changed by an unseen landing, makes `mochi land`
report `stale`. -/
theorem land_graph_sound {S : List (Change R)} {M : List ChangeId} {c : Change R} {is : IS} {r : Report}
    (hc : c ∈ S) (h : landReport S M c = .ok (is, r)) {tops : List Tree.Op} {names : List (List String)}
    (hreads : c.reads = readKeys tops names) {g gM : IGraph} {roots : List (List String)}
    (hcov : ∀ q ∈ importClosure g roots, q ∈ names)
    (hagree : ∀ a b, ¬ UnseenWrote S M c tops a → Imports gM a b → Imports g a b)
    {rt q : List String} (hr : rt ∈ roots) (hq : Star (Imports gM) rt q) (hw : UnseenWrote S M c tops q) :
    Flag.stale ∈ r.flags := by
  obtain ⟨m, hm, hu⟩ := graph_cover hagree hq hw
  exact graph_flagged hc h hreads hcov ⟨rt, hr, hm⟩ hu

/-! ## What `land` computes -/

/-- `WS/.mochi/imports`: a line per module, its file then its imports' files,
tab-separated, each a `/`-separated workspace path. -/
def parseGraph (b : Bytes) : IGraph :=
  match String.fromUTF8? b.toByteArray with
  | none => []
  | some s => (s.splitOn "\n").filterMap fun line =>
      match (line.splitOn "\t").filter (· ≠ "") with
      | [] => none
      | a :: bs => some (Cli.splitPath a, bs.map Cli.splitPath)

/-- The Lean files the change writes: those of the workspace that are new or
differ from the base view `fileAt` gives. -/
def builtRoots (fileAt : List String → Option (List Bytes)) (files : List (List String × Bytes)) :
    List (List String) :=
  (files.filter fun (p, b) => Search.isLeanPath p && fileAt p != some (splitLines b)).map (·.1)

/-- The paths `land` adds to the read set: the import closure of the built
files, minus what is already read (`graphReads_cover`). -/
def graphReads (g : IGraph) (roots : List (List String)) (rd : List (List String)) :
    List (List String) :=
  ((importClosure g roots).filter (!rd.contains ·)).foldl
    (fun acc x => if acc.contains x then acc else acc ++ [x]) []

theorem graphReads_cover (g : IGraph) (roots rd : List (List String)) :
    ∀ q ∈ importClosure g roots, q ∈ rd ++ graphReads g roots rd := by
  intro q hq
  by_cases h : rd.contains q = true
  · exact List.mem_append_left _ (by simpa using h)
  · apply List.mem_append_right
    unfold graphReads
    rw [mem_dedupFold]
    right
    simp only [List.mem_filter]
    exact ⟨hq, by simpa using h⟩

/-! ## Why a build read is stale: an import chain (C15b-D1)

A landing stale on a file it reached only through imports says which import made it
so: a chain from a file the change writes to the changed file. `importChain` searches
breadth first and returns a chain only if `chainB` checks it, so
(`importChain_sound`) every chain it reports is real: it starts at a built file, each
step is an import edge of the graph, and it ends at the changed file. -/

def edgeB (g : IGraph) (a b : List String) : Bool := g.any fun e => e.1 == a && e.2.contains b

theorem edgeB_imports {g : IGraph} {a b : List String} (h : edgeB g a b = true) : Imports g a b := by
  obtain ⟨e, he, h2⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h2
  exact ⟨e, he, h2.1, h2.2⟩

/-- Each step an import edge. -/
def stepsB (g : IGraph) : List (List String) → Bool
  | a :: b :: rest => edgeB g a b && stepsB g (b :: rest)
  | _ => true

/-- Each step of `ch` an import edge of `g`. -/
def Steps (g : IGraph) : List (List String) → Prop
  | a :: b :: rest => Imports g a b ∧ Steps g (b :: rest)
  | _ => True

theorem stepsB_chain {g : IGraph} : ∀ {ch : List (List String)}, stepsB g ch = true → Steps g ch
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => by
    simp only [stepsB, Bool.and_eq_true] at h
    exact ⟨edgeB_imports h.1, stepsB_chain h.2⟩

def chainB (g : IGraph) (roots : List (List String)) (q : List String) (ch : List (List String)) : Bool :=
  (match ch.head? with | some a => roots.contains a | none => false) && ch.getLast? == some q && stepsB g ch

abbrev Node := List String

/-- Breadth first from `frontier`: the parent of each node first reached. -/
def bfsGo (adj : Std.HashMap Node (List Node)) (q : Node) :
    Nat → List Node → Std.HashMap Node Node → Std.HashSet Node → Option (Std.HashMap Node Node)
  | 0, _, _, _ => none
  | n + 1, frontier, par, seen =>
    if frontier.contains q then some par else
    let (next, par, seen) := frontier.foldl (fun (acc : List Node × Std.HashMap Node Node × Std.HashSet Node) a =>
      (adj.getD a []).foldl (fun (acc : List Node × Std.HashMap Node Node × Std.HashSet Node) b =>
        if acc.2.2.contains b then acc else (b :: acc.1, acc.2.1.insert b a, acc.2.2.insert b)) acc)
      ([], par, seen)
    if next.isEmpty then none else bfsGo adj q n next.reverse par seen

/-- Follow parents back to a root. -/
def backTo (par : Std.HashMap Node Node) (roots : List Node) : Nat → Node → List Node → Option (List Node)
  | 0, _, _ => none
  | n + 1, x, acc =>
    if roots.contains x then some (x :: acc) else
    match par.get? x with
    | some y => backTo par roots n y (x :: acc)
    | none => none

/-- A shortest import chain from a built file to `q`, checked. -/
def importChain (g : IGraph) (roots : List Node) (q : Node) : Option (List Node) :=
  let adj : Std.HashMap Node (List Node) := g.foldl (fun h e => h.insert e.1 (h.getD e.1 [] ++ e.2)) {}
  let n := (gNodes g).length + roots.length + 1
  (bfsGo adj q n roots.eraseDups {} (Std.HashSet.ofList roots)).bind fun par =>
    (backTo par roots n q []).bind fun ch => if chainB g roots q ch then some ch else none

/-- **Every chain `land` reports is real.** -/
theorem importChain_sound {g : IGraph} {roots : List Node} {q : Node} {ch : List Node}
    (h : importChain g roots q = some ch) :
    (∃ a, ch.head? = some a ∧ a ∈ roots) ∧ ch.getLast? = some q ∧ Steps g ch := by
  unfold importChain at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, _, ch', _, hc⟩ := h
  rename_i par hb
  split at hc
  · rename_i hok
    cases hc
    simp only [chainB, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hr, hl⟩, hs⟩ := hok
    refine ⟨?_, hl, stepsB_chain hs⟩
    cases hh : ch.head? with
    | none => rw [hh] at hr; simp at hr
    | some a => rw [hh] at hr; exact ⟨a, rfl, by simpa using hr⟩
  · cases hc

private def cg : IGraph := [(["M"], [["R"], ["T"]]), (["R"], [["H"]]), (["T"], [["R"]]), (["H"], [["P"]])]
#guard importChain cg [["M"]] ["H"] == some [["M"], ["R"], ["H"]]
#guard importChain cg [["M"]] ["P"] == some [["M"], ["R"], ["H"], ["P"]]
#guard importChain cg [["T"]] ["H"] == some [["T"], ["R"], ["H"]]
#guard importChain cg [["H"]] ["M"] == none
#guard importChain cg [["M"]] ["M"] == some [["M"]]

end Mochi.Impl.Agent
