import Mochi.Hot.RefreshR
import Mochi.Hot.DeclReadsV

/-!
# C27: a stale-only resolve without the whole conflicts list

`resolve L<a> L<b> ...` with no edits, after a board unblock: the daemon planned it
for minutes, almost all of it in the conflicts list (`itemsC`), which it builds
twice: before the landing, only to check the named ids are known, and after it,
for the reply's `resolved` / `open` / `open_by`. Each build computes every
conflicted file, the dropped edits of every file (`droppedHQ`), the tree conflicts
(once per flagged landing) and the item of every flagged landing.

* Before the landing (`idsKnownL`): an id `L<i>` is known when the table has a row
  for `i` and the store has change `i`, since that row's item is `L<i>`
  (`itemsC_known`).
* After it (`itemsForL`): the reply reads only the items whose id it names
  (`resolveExtraOf_filter`). When every named id is an `L` id and none of their
  rows is flagged conflicted, those are the named rows' landing items, computed
  without the conflicted files, the dropped edits or the tree conflicts
  (`landingItemS`, `itemsL_filter`); otherwise it is `itemsC`. Each item's
  stale witnesses test a landing on `main` against the reads in a hash set
  (`staleByRH_eq`), not a list membership per read and written path.

Also, for every resolve (no conditions, all proved equal):

* The build graph's roots read `main`'s live files once (`buildReadsS_eq`), not
  one tree flattening per workspace file.
* The reply (`landReplyOfOE_eq`): a change that touches no atom has no
  declaration reads and no witnesses (`declReadsE_eq`, `declWitnessesE_eq`), so
  no parse of every Lean file and no pass over the store; the landing event shows
  its read paths with `main`'s live files listed once (`reportJQ_eq`,
  `landEventsQ_eq`), not one flattening per path.

On a copy of production (662 changes, 96 flagged landings), a resolve with no
edits of `L649` took 1837 s, of `L641 L649 L654` 1795 s; with these, 16 s and 15 s
(the list short cuts alone: 199 s and 253 s), with the same reply, events and
store bytes.

`runAOnGRKS` is `runAOnGRKR` with all of them, on every input (`runAOnGRKS_eq`);
`runAOnGRRS` is `runAOnGRR` with it (`runAOnGRR_eq_S`, a `csimp` lemma used where
the daemon's planner is compiled, `Mochi.Remote.PlanT`).
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge Mochi.Forge.Json

/-! ## The landing items' ids -/

theorem landingItemOnD_id {src : Repo.Src} {cf : List (Nat × List String)} {dr : List (Nat × List ChangeId)}
    {S : List (Change R)} {M : List ChangeId} {i : ChangeId} {fs : List Flag} {it : Item}
    (h : landingItemOnD src cf dr S M i fs = some it) : it.id = s!"L{i}" := by
  unfold landingItemOnD at h
  cases hc : S.find? (·.id == i) with
  | none => simp [hc] at h
  | some c =>
    simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    rw [← h]

theorem landingItemOnD_isSome {src : Repo.Src} {cf : List (Nat × List String)}
    {dr : List (Nat × List ChangeId)} {S : List (Change R)} {M : List ChangeId} {i : ChangeId} {fs : List Flag}
    (h : (S.find? (·.id == i)).isSome = true) : ∃ it, landingItemOnD src cf dr S M i fs = some it := by
  unfold landingItemOnD
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  exact ⟨_, rfl⟩

/-! ## Before the landing: the named ids are known -/

/-- Every id is `L<i>` for a row `i` of the table whose change is in the store. -/
def idsKnownL (rows : List (ChangeId × List Flag)) (S : List (Change R)) (ids : List String) : Bool :=
  ids.all fun id => rows.any fun (i, _) => s!"L{i}" == id && (S.find? (·.id == i)).isSome

/-- **The conflicts list knows every id `idsKnownL` accepts.** -/
theorem itemsC_known {rows : List (ChangeId × List Flag)} {st : FState} {ids : List String}
    (h : idsKnownL rows (Forge.Thin.storeOfT st) ids = true) :
    ∃ its, itemsC rows st = .ok its ∧ (ids.find? fun id => !its.any (·.id == id)) = none := by
  refine ⟨_, rfl, ?_⟩
  rw [List.find?_eq_none]
  intro id hid
  simp only [idsKnownL, List.all_eq_true] at h
  obtain ⟨⟨i, fs⟩, hr, hx⟩ := List.any_eq_true.1 (h id hid)
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨hi, hs⟩ := hx
  obtain ⟨it, hit⟩ := landingItemOnD_isSome (src := srcWith st (Forge.Thin.storeOfT st))
    (cf := conflictFilesOn (srcWith st (Forge.Thin.storeOfT st)) ++
      conflictFilesLenientOn (srcWith st (Forge.Thin.storeOfT st)))
    (dr := droppedH (srcWith st (Forge.Thin.storeOfT st))) (M := mainOf st) (fs := fs) hs
  have hid' := landingItemOnD_id hit
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true]
  refine ⟨it, ?_, by rw [hid', hi]; exact beq_self_eq_true _⟩
  simp only [List.mem_append, List.mem_filterMap]
  exact Or.inr ⟨(i, fs), hr, hit⟩

/-! ## After the landing: the named items only -/

/-- **The reply's list reads only the named items.** -/
theorem resolveExtraOf_filter (now : Nat) (ws : String) (ids : List String) (its : List Item) (c : Change R) :
    resolveExtraOf now ws ids (.ok (its.filter fun it => ids.contains it.id)) c =
      resolveExtraOf now ws ids (.ok its) c := by
  have hany : ∀ id ∈ ids, ((its.filter fun it => ids.contains it.id).any fun it => it.id == id && it.isOpen) =
      its.any fun it => it.id == id && it.isOpen := by
    intro id hid
    rw [List.any_filter]
    refine List.any_congr rfl fun it => ?_
    by_cases he : it.id = id
    · subst he
      simp [hid]
    · simp [he]
  have hst : (ids.filter fun id => (its.filter fun it => ids.contains it.id).any
        fun it => it.id == id && it.isOpen) = ids.filter fun id => its.any fun it => it.id == id && it.isOpen :=
    List.filter_congr fun id hid => hany id hid
  have hfind : ∀ id ∈ ids, (its.filter fun it => ids.contains it.id).find? (·.id == id) = its.find? (·.id == id) := by
    intro id hid
    rw [List.find?_filter]
    have hp : (fun it : Item => decide (ids.contains it.id = true ∧ (it.id == id) = true)) = (·.id == id) := by
      funext it
      by_cases he : it.id = id
      · subst he
        simp [hid]
      · simp [he]
    rw [hp]
  unfold resolveExtraOf
  dsimp only
  rw [hst]
  simp only [Prod.mk.injEq, List.cons.injEq, J.obj.injEq, and_true, true_and]
  apply List.map_congr_left
  intro id hid
  rw [hfind id (List.mem_filter.1 hid).1]

/-- `c` read a path `d` writes: one pass over `d`'s edits with `c`'s reads in a hash set. -/
theorem edits_any_reads (reads : List Path) (d : Change R) :
    (d.edits.any fun e => (Std.HashSet.ofList reads : Std.HashSet Path).contains e.path) =
      decide (reads.filter (· ∈ d.writes) ≠ []) := by
  apply Bool.eq_iff_iff.2
  rw [List.any_eq_true, decide_eq_true_iff, ne_eq, List.filter_eq_nil_iff]
  have hc : ∀ x : Path, (Std.HashSet.ofList reads : Std.HashSet Path).contains x = true ↔ x ∈ reads := by
    intro x; rw [Std.HashSet.contains_ofList, List.contains_iff_mem]
  constructor
  · rintro ⟨e, he, hr⟩ hall
    apply hall e.path ((hc _).1 hr)
    simp only [Change.writes, decide_eq_true_eq, List.mem_map]
    exact ⟨e, he, rfl⟩
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro x hx hw
    apply hn
    simp only [Change.writes, decide_eq_true_eq, List.mem_map] at hw
    obtain ⟨e, he, rfl⟩ := hw
    exact ⟨e, he, (hc _).2 hx⟩

/-- `staleBy`'s pass (`staleByR`) testing each landing on `main` against `c`'s reads
in a hash set, and listing the paths only for those it read (`staleByRH_eq`). -/
def staleByRH (S : List (Change R)) (M : List ChangeId) (c : Change R) (q : ChangeId → Bool) :
    List (ChangeId × List Path) :=
  let main := Std.HashSet.ofList M
  let rs : Std.HashSet Path := Std.HashSet.ofList c.reads
  (S.filter fun d => main.contains d.id).filterMap fun d =>
    if (d.edits.any fun e => rs.contains e.path) && d.id != c.id && !q d.id then
      some (d.id, c.reads.filter (· ∈ d.writes))
    else none

theorem staleByRH_eq (S : List (Change R)) (M : List ChangeId) (c : Change R) (q : ChangeId → Bool) :
    staleByRH S M c q = staleByR S M c q := by
  rw [← staleByRFiltered_eq]
  unfold staleByRH staleByRFiltered
  dsimp only
  congr 1
  funext d
  rw [edits_any_reads]
  by_cases h1 : c.reads.filter (· ∈ d.writes) ≠ [] <;> by_cases h2 : d.id = c.id <;> by_cases h3 : q d.id = false <;>
    simp [h1, h2, h3]

/-- `landingItemOnQ` for a landing not flagged conflicted: no conflicted files,
dropped edits or tree conflicts. -/
def landingItemS (src : Repo.Src) (fo : Option (List (Nat × List String))) (S : List (Change R))
    (M : List ChangeId) (reach : ChangeId → ChangeId → Bool) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let wit := staleByRH S (M.takeWhile (· != i)) c (reach c.id)
  let res := if Flag.stale ∈ fs then resolvedByR src fo S M c wit reach else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let ob := if staleOpen then ["stale"] else []
  pure ⟨s!"L{i}", staleOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJQ src fo S wit), ("open", .bool staleOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if staleOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landingItemS_eq (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (M : List ChangeId)
    (reach : ChangeId → ChangeId → Bool) (i : ChangeId) (fs : List Flag) (h : Flag.conflicted ∉ fs) :
    landingItemS src fo S M reach i fs = landingItemOnQ src fo cf dr S M reach i fs := by
  unfold landingItemS landingItemOnQ openBy
  simp only [staleByRH_eq, h, decide_false, Bool.false_and, Bool.or_false, ite_false, List.append_nil]
  rfl

/-- The rows the ids name. -/
def namedRows (ids : List String) (rows : List (ChangeId × List Flag)) : List (ChangeId × List Flag) :=
  rows.filter fun (i, _) => ids.contains s!"L{i}"

/-- Every id is an `L` id and no named row is flagged conflicted. -/
def staleOnlyL (ids : List String) (rows : List (ChangeId × List Flag)) : Bool :=
  (ids.all fun id => id.toList.head? == some 'L') &&
    (namedRows ids rows).all fun (_, fs) => !decide (Flag.conflicted ∈ fs)

/-- The named rows' landing items, as `itemsWithQ` computes them. -/
def itemsL (ids : List String) (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  let S := Forge.Thin.storeOfT st
  let M := mainOf st
  let src := srcWith st S
  let fo := Repo.files src
  let es := depPairs S
  let reach := checkedReach es (adjOf es) (S.length + 1) (descendingEdges es)
  .ok ((namedRows ids rows).filterMap fun (i, fs) => landingItemS src fo S M reach i fs)

/-- The list `resolve`'s reply reads: the named landing items when `staleOnlyL`, else `itemsC`. -/
def itemsForL (ids : List String) (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  if staleOnlyL ids rows then itemsL ids rows st else itemsC rows st

theorem F_toList : ("F" : String).toList = ['F'] := by decide

theorem F_head (f : Nat) : (s!"F{f}").toList.head? = some 'F' := by
  simp only [toString, String.toList_append, F_toList]
  rfl

theorem filter_F_nil {α : Type} (ids : List String) (hL : (ids.all fun id => id.toList.head? == some 'L') = true)
    (g : α → Item) (hg : ∀ a, ∃ f : Nat, (g a).id = s!"F{f}") (L : List α) :
    ((L.map g).filter fun it => ids.contains it.id) = [] := by
  apply List.filter_eq_nil_iff.2
  intro it hit hc
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hit
  obtain ⟨f, hf⟩ := hg a
  rw [hf] at hc
  have hm : s!"F{f}" ∈ ids := by simpa [List.contains_iff_mem] using hc
  have := List.all_eq_true.1 hL _ hm
  rw [F_head] at this
  simp at this

theorem filterMap_named (src : Repo.Src) (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId))
    (S : List (Change R)) (M : List ChangeId) (ids : List String) :
    ∀ rows : List (ChangeId × List Flag),
      ((rows.filterMap fun (i, fs) => landingItemOnD src cf dr S M i fs).filter fun it => ids.contains it.id) =
        (namedRows ids rows).filterMap fun (i, fs) => landingItemOnD src cf dr S M i fs
  | [] => rfl
  | (i, fs) :: rows => by
    have ih := filterMap_named src cf dr S M ids rows
    unfold namedRows at ih ⊢
    rw [List.filter_cons]
    cases hl : landingItemOnD src cf dr S M i fs with
    | none =>
      simp only [List.filterMap_cons, hl]
      split
      · simp only [List.filterMap_cons, hl]; exact ih
      · exact ih
    | some it =>
      simp only [List.filterMap_cons, hl, List.filter_cons, landingItemOnD_id hl]
      split
      · simp only [List.filterMap_cons, hl, ih]
      · exact ih

theorem filterMap_congrS {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congrS fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **When `staleOnlyL`, `itemsL` is the named part of `itemsC`.** -/
theorem itemsL_filter {ids : List String} {rows : List (ChangeId × List Flag)} (st : FState)
    (h : staleOnlyL ids rows = true) :
    ∃ its, itemsC rows st = .ok its ∧ itemsL ids rows st = .ok (its.filter fun it => ids.contains it.id) := by
  refine ⟨_, rfl, ?_⟩
  simp only [staleOnlyL, Bool.and_eq_true] at h
  obtain ⟨hL, hc⟩ := h
  unfold itemsL
  dsimp only
  rw [List.filter_append, List.filter_append, List.filter_append,
    filter_F_nil ids hL _ (fun (f, p) => ⟨f, rfl⟩), filter_F_nil ids hL _ (fun f => ⟨f, rfl⟩),
    filter_F_nil ids hL _ (fun (f, cs) => ⟨f, rfl⟩), filterMap_named]
  simp only [List.nil_append]
  congr 1
  apply filterMap_congrS
  intro ⟨i, fs⟩ hm
  have hn : Flag.conflicted ∉ fs := by
    have := List.all_eq_true.1 hc _ hm
    simpa using this
  dsimp only
  rw [landingItemS_eq _ _ (conflictFilesOn (srcWith st (Forge.Thin.storeOfT st)) ++
      conflictFilesLenientOn (srcWith st (Forge.Thin.storeOfT st)))
    (droppedH (srcWith st (Forge.Thin.storeOfT st))) _ _ _ _ _ hn]
  have hR : checkedReach (depPairs (Forge.Thin.storeOfT st)) (adjOf (depPairs (Forge.Thin.storeOfT st)))
      ((Forge.Thin.storeOfT st).length + 1) (descendingEdges (depPairs (Forge.Thin.storeOfT st))) =
      reachB (depPairs (Forge.Thin.storeOfT st)) := by
    funext a b; exact checkedReach_eq _ _ _ _
  rw [hR, landingItemOnQ_eq]

/-- **The reply's list from `itemsForL` is the one from `itemsC`**, on every input. -/
theorem resolveExtraOf_itemsForL (now : Nat) (ws : String) (ids : List String) (rows : List (ChangeId × List Flag))
    (st : FState) (c : Change R) :
    resolveExtraOf now ws ids (itemsForL ids rows st) c = resolveExtraOf now ws ids (itemsC rows st) c := by
  unfold itemsForL
  split
  · rename_i h
    obtain ⟨its, h1, h2⟩ := itemsL_filter st h
    rw [h1, h2, resolveExtraOf_filter]
  · rfl

/-! ## The reply of a landing with no edits: no declaration reads -/

/-- The declaration reads of a change that touches no atom are none. -/
theorem declReadsV_untouched (v : FView) (c : Change R) (span : List String → List Nat → List Nat)
    (h : (touched c).isEmpty = true) : declReadsV v c span = [] := by
  have ht : touched c = [] := List.isEmpty_iff.1 h
  unfold declReadsV
  have hw : ((List.range (declsV v).length).filter fun i =>
      (((declsV v)[i]?).map fun d => d.ids.any (· ∈ touched c)).getD false) = [] := by
    apply List.filter_eq_nil_iff.2
    intro i _
    rw [ht]
    cases (declsV v)[i]? with
    | none => simp
    | some d =>
      simp only [Option.map_some, Option.getD_some, List.not_mem_nil, decide_false]
      simp [List.any_eq_true]
  dsimp only
  rw [hw]
  simp

/-- `declReadsV` on `spanTabH`, as the reply calls it, with none for a change that
touches no atom (`declReadsE_eq`). -/
def declReadsE (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) : List (Nat × String) :=
  if (touched c).isEmpty then [] else declReadsV (st.changeView c.id) c (spanWith (spanTabH st S c P))

theorem declReadsE_eq (st : FState) (S : List (Change R)) (c : Change R) (P : ChangeId → Bool) :
    declReadsE st S c P = declReadsV (st.changeView c.id) c (spanWith (spanTabH st S c P)) := by
  unfold declReadsE
  split
  · rename_i h; rw [declReadsV_untouched _ _ _ h]
  · rfl

/-- The witnesses of no reads are none. -/
theorem declWitnessesH_nil (S : List (Change R)) (inM : ChangeId → Bool) (c : Change R) (P : ChangeId → Bool) :
    declWitnessesH S inM c P [] = [] := by
  unfold declWitnessesH
  apply List.filterMap_eq_nil_iff.2
  intro c' _
  simp

/-- `declWitnessesH` with none for no reads, without a pass over the store. -/
def declWitnessesE (S : List (Change R)) (inM : ChangeId → Bool) (c : Change R) (P : ChangeId → Bool)
    (rs : List (Nat × String)) : List (ChangeId × List String) :=
  if rs.isEmpty then [] else declWitnessesH S inM c P rs

theorem declWitnessesE_eq : @declWitnessesE = @declWitnessesH := by
  funext S inM c P rs
  unfold declWitnessesE
  split
  · rename_i h; rw [List.isEmpty_iff.1 h, declWitnessesH_nil]
  · rfl

/-- `reportJ` with `main`'s live files given (`reportJQ_eq`): `showKey` flattens
`main`'s tree for every key it shows, here every path the landing read. -/
def reportJQ (src : Repo.Src) (fo : Option (List (Nat × List String))) (S : List (Change R)) (c : Change R)
    (r : Report) : List (String × J) :=
  [("change", .num c.id), ("flags", .arr (r.flags.map fun f => .str (flagName f))),
   ("stale", staleJQ src fo S r.staleBy),
   ("conflicts", .arr (r.conflicts.map fun p => .str (showKeyQ src fo p))),
   ("reads", .arr (c.reads.map fun p => .str (showKeyQ src fo p)))]

theorem reportJQ_eq (src : Repo.Src) (S : List (Change R)) (c : Change R) (r : Report) :
    reportJQ src (Repo.files src) S c r = reportJ src S c r := by
  unfold reportJQ reportJ
  rw [staleJQ_eq, showKeyQ_eq]

/-- `landEvents` with `main`'s live files given (`landEventsQ_eq`). -/
def landEventsQ (now : Nat) (ws : String) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (S : List (Change R)) (c : Change R) (r : Report) : List Action :=
  [event now "land" (("workspace", .str ws) :: reportJQ src fo S c r)] ++
  (r.flags.filter (· != .clean)).map (fun f => event now "flag"
    [("workspace", .str ws), ("change", .num c.id), ("flag", .str (flagName f)),
     ("stale", if f == .stale then staleJQ src fo S r.staleBy else .arr [])]) ++
  r.conflicts.map fun p => event now "conflict"
    [("workspace", .str ws), ("change", .num c.id), ("path", .str (showKeyQ src fo p))]

theorem landEventsQ_eq (now : Nat) (ws : String) (src : Repo.Src) (S : List (Change R)) (c : Change R)
    (r : Report) : landEventsQ now ws src (Repo.files src) S c r = landEvents now ws src S c r := by
  unfold landEventsQ landEvents
  rw [reportJQ_eq, staleJQ_eq, showKeyQ_eq]

/-- `landReplyOfOV` with `declReadsE` and `declWitnessesE`: a landing with no edits
reads no declarations and scans no store for their witnesses. -/
@[nospecialize] def landReplyOfOE (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  match rep with
  | .error e => failA json e
  | .ok (st, c, r) =>
    let S := Forge.Thin.storeOfT st
    let q := pastQ st (ordOK st) c.id
    let P := inPastQ st c.id q
    let src := srcWith st S
    let (xev, xj, xcode) := extra st S c r
    -- C14 P5: declaration-level staleness, through the engine on footprints
    let rs := declReadsE st S c P
    let M' := (mainOf st).filter (· != c.id)
    let dwit := declWitnessesE S (inMainBut st c.id) c P rs
    let dstale := !dwit.isEmpty
    -- C17: the elaborated-facts gate (P1-P3), from the facts `leanfacts` wrote.
    -- The workspace's base is `WS/.mochi/base`, which is what `leanfacts write WS`
    -- labels its facts with; a workspace on the head is labelled with `main`'s tip.
    let wsBase : Option ChangeId := match Base.parse inp.base with
      | some (.change n) => some n
      | _ => M'.getLast?
    -- and the statement fingerprints' flags added to P1 (`withFp`, never weaker)
    -- (`leanfacts statements` writes them after the workspace's facts: `parseWsFacts`)
    let (wsf, fpf) := Facts.parseWsFacts inp.wsFacts
    let gv0 := Facts.gateVerdict (Facts.parsePolicy inp.pinned) (Facts.parseFactsFile inp.facts)
      wsf (M'.getLast?) wsBase r.flags
    let gv := Facts.withFp gv0 fpf wsBase
    let gvF := gv.fields ++ [("fingerprint", .bool (Facts.fpApplies gv0 fpf wsBase).isSome)]
    let lost := (droppedOwn src c).filter fun (f, cs) => removesB c f || cs.contains c.id
    let treeBad := decide (treePath ∈ c.writes) && !(treeConflicts src.tree).isEmpty
    let code := max (max (max (max (landExit r) xcode) (if dstale then exitFlagged else exitOk))
      (if gv.flagged then exitFlagged else exitOk)) (if lost.isEmpty && !treeBad then exitOk else exitFlagged)
    let lostText : List String := lost.map fun (f, cs) =>
      if cs.contains c.id then
        s!"dropped: your edits to {pathOrInode src f} are in no file on main: another landing removed or re-created it without them; they are open as F{f} (mochi conflicts)"
      else
        s!"dropped: this landing removed or re-created {pathOrInode src f} without the edits of " ++
          ", ".intercalate (cs.map (changeLabel S)) ++ s!", which it had not seen; they are open as F{f}: put them back, then mochi resolve F{f} --workspace {ws}"
    let lostJ : Json.J := .arr (lost.map fun (f, cs) => .obj [("id", .str s!"F{f}"), ("path", .str (pathOrInode src f)),
      ("changes", .arr (cs.map .num))])
    let treeText : List String := if treeBad then
      [s!"tree conflict: " ++ ", ".intercalate (((treeConflicts src.tree).eraseDups.map fun f => s!"F{f} {pathOrInode src f}")) ++
        " (mochi conflicts; a workspace on main shows a second entry at one path as NAME~F<inode>)"] else []
    let dwJ : Json.J := .arr (dwit.map fun (j, ds) => .obj [("change", .num j), ("workspace", .str (agentOf S j)),
      ("decls", .arr (ds.map .str))])
    -- C14 P4: resolve proof-irrelevant conflicts on `main`
    let p4J : Json.J := .arr (dropped.map fun (p, n) => .obj [("path", .str (pathStr p)), ("theorem", .str n)])
    (if dropped.isEmpty || retry then [] else [event inp.now "p4" [("workspace", .str ws), ("change", .num c.id),
      ("dropped", p4J)]]) ++
    let (chg, sds) := reportHunks st src c r
    let chgJ : Json.J := .arr (chg.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])
    let sdsJ : Json.J := .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
      ("workspace", .str (agentOf S i)), ("diff", .str d)])
    (if json then [outJ (.obj ([("ok", .bool true), ("workspace", .str ws)] ++ reportJQ src (Repo.files src) S c r ++
      [("changed", chgJ), ("sides", sdsJ)] ++
      [("decl_stale", dwJ), ("p4_dropped", p4J), ("gate", .obj gvF), ("dropped", lostJ),
        ("tree_conflicts", .arr ((if treeBad then (treeConflicts src.tree).eraseDups else []).map fun f => .str s!"F{f}"))] ++ xj ++
      replyTail code))]
     else reportLines src S r ++ (lostText ++ treeText).map (fun t => say (t ++ "\n")) ++
      chg.map (fun (p, d) => say s!"--- {pathStr p}: changed on main since you read it (your file -> main)\n{d}\n") ++
      sds.map (fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabel S i}'s side\n{d}\n") ++
      gv.lines.map (fun t => say (t ++ "\n")) ++ (dwit.map fun (j, ds) =>
      say s!"decl-stale: {changeLabel S j} changed {", ".intercalate ds}, which this change uses\n") ++
      dropped.map fun (p, n) =>
        say s!"p4: kept main's proof of {n} ({pathStr p}); this change's proof of the same statement was dropped\n") ++
    (if dstale && !retry then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id), ("flag", .str "decl-stale"),
      ("decl_stale", dwJ)]] else []) ++
    (if gv.how.ran then [event inp.now "gate" ([("workspace", .str ws),
      ("change", .num c.id)] ++ gv.fields)] else []) ++
    (if gv.flagged then [event inp.now "flag" [("workspace", .str ws), ("change", .num c.id),
      ("flag", .str "gate"), ("gate", .obj gvF)]] else []) ++
    [safeWrite (baseFile dir) (Base.change cid).render.toUTF8.toList, safeWrite (readsFile dir) []] ++ landedModes dir inp ++
    -- the next landing's captured reads start at this one's barrier
    (if inp.mark.isEmpty then [] else [safeWrite (startFile dir) (inp.mark ++ "\n").toUTF8.toList]) ++
    (if retry then [event inp.now "land_retry" [("workspace", .str ws), ("change", .num c.id)]]
     else landEventsQ inp.now ws src (Repo.files src) S c r ++ xev ++
       (if lost.isEmpty then [] else [event inp.now "dropped" [("workspace", .str ws), ("change", .num c.id),
         ("dropped", lostJ)]])) ++ [.exit code]

/-- **`landReplyOfOE` is `landReplyOfO`**, on every input. -/
theorem landReplyOfOE_eq : @landReplyOfOE = @landReplyOfO := by
  rw [landReplyOfO_eq_V]
  funext inp json ws dir cid extra dropped retry rep
  unfold landReplyOfOE landReplyOfOV
  cases rep with
  | error e => rfl
  | ok x =>
    obtain ⟨st, c, r⟩ := x
    simp only [declReadsE_eq, declWitnessesE_eq, reportJQ_eq, landEventsQ_eq]
    rfl

/-- `landWithOnHKR` with the reply `landReplyOfOE`. -/
def landWithOnHKE (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (extra extraH : Extra)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOnK o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfOE inp json ws dir cid extraH pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnHKE` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnHKEFolded (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (extra extraH : Extra)
    (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKFolded o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfOE inp json ws dir cid extraH pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem landWithOnHKE_eq : @landWithOnHKE = @landWithOnHKR := by
  funext inp json ws o l st dir ag it rd on cid extra extraH pr
  unfold landWithOnHKE landWithOnHKR
  rw [landReplyOfOE_eq]
  rfl

/-- `landCheckedOnHKR` with `landWithOnHKE`. -/
def landCheckedOnHKE (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra extraH : Extra) :
    List Action :=
  let pr := p4FilesOn st inp.files on
  let acts := landWithOnHKE inp json ws o l st dir ag it rd on cid extra extraH pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingW st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingW st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem landCheckedOnHKE_eq : @landCheckedOnHKE = @landCheckedOnHKR := by
  funext inp json ws o l st dir ag it rd b on cid extra extraH
  unfold landCheckedOnHKE landCheckedOnHKR
  rw [landWithOnHKE_eq]
  rfl


/-! ## The build graph's roots with `main`'s live files listed once -/

/-- The live files of a view (`fileAt`'s list). -/
def liveOfV (v : FView) : Option (List (Tree.Inode × List String)) :=
  let tops := (v.get treePath).treeOps.toList
  (TreeK.flatten ⟨tops⟩).map fun t => liveFiles tops t

/-- `fileAt` with the live files given (`fileAtL_eq`). -/
def fileAtL (v : FView) (o : Option (List (Tree.Inode × List String))) (p : List String) : Option (List Bytes) :=
  match o with
  | none => none
  | some L =>
    match L.find? (·.2 == p) with
    | none => none
    | some (f, _) => (v.fileLines f).map (·.map (·.2))

theorem fileAtL_eq (v : FView) : fileAtL v (liveOfV v) = fileAt v := by
  funext p
  unfold fileAtL liveOfV fileAt
  dsimp only
  cases TreeK.flatten _ <;> rfl

/-- `buildReads` with the view's live files listed once, not once per workspace file
(`buildReadsS_eq`). -/
def buildReadsS (inp : Input) (st : FState) (on : Option ChangeId) (rd : List (List String)) :
    List (List String) :=
  let v := match on with | some n => st.changeView n | none => st.headView
  let o := liveOfV v
  replacedReads (v.get treePath).treeOps.toList (st.headView.get treePath).treeOps.toList (fileAtL v o) (wsLines inp.files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRoots (fileAtL v o) inp.files) rd

/-- The same plan with one shared path/content cache per view. -/
def buildReadsSM (inp : Input) (st : FState) (on : Option ChangeId) (rd : List (List String)) :
    List (List String) :=
  let v := match on with | some n => st.changeView n | none => st.headView
  let vc := fileCache v
  replacedReads (v.get treePath).treeOps.toList (st.headView.get treePath).treeOps.toList vc.lookup (wsLines inp.files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRoots vc.lookup inp.files) rd

@[csimp] theorem buildReadsS_eq_M : @buildReadsS = @buildReadsSM := by
  funext inp st on rd
  unfold buildReadsSM buildReadsS
  simp only [fileCache_lookup, fileAtL_eq] <;> rfl


theorem buildReadsS_eq : @buildReadsS = @buildReads := by
  funext inp st on rd
  unfold buildReadsS buildReads
  simp only [fileAtL_eq]
  cases on <;> rfl

/-! ## The planner -/

/-- `resolveExtraRF` with the list from `itemsForL`. -/
def resolveExtraRS (rows : List (ChangeId × List Flag)) (m : Nat) (now : Nat) (ws : String) (ids : List String) :
    Extra :=
  fun st2 _ c r => resolveExtraOf now ws ids (itemsForL ids (extendRowsR st2 m rows r.flags) st2) c

theorem resolveExtraRS_eq (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    resolveExtraRS rows m now ws ids = resolveExtraRF rows m now ws ids := by
  funext st2 S c r
  exact resolveExtraOf_itemsForL now ws ids _ st2 c

/-- `runAOnGRKR` with the stale-only short cuts: the named ids checked by
`idsKnownL` before the conflicts list, and the reply's list from `itemsForL`. -/
def runAOnGRKS (hot : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (o l : Thunk Bytes)
    (st : FState) : List Action :=
  if !hot then runAOnGIK hot (itemsC rows) cmd inp o l st else
  let json := cmd.json
    match cmd with
    | .resolve ids ws it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
        -- a retry first: the conflicts it resolved may be gone
        match priorLanding st (wsId ws) rit b inp.files with
        | some c => retryActs inp json (wsId ws) dir o.get l.get b c (resolveExtra inp.now (wsId ws) ids)
        | none =>
        let land : Unit → List Action := fun _ =>
          if !(baseOn st b).2 then
            failA json "main has moved since this workspace was checked out from the head; make a new workspace"
          else
            let rd := rd ++ parseReads inp.reads
            let gr := buildReadsS inp st (baseOn st b).1 rd
            let fs := fieldStatus st (baseOn st b).1 inp.files
            let us := undecided st (baseOn st b).1 ids
            if !us.isEmpty then failA json (undecidedMsg us) else
            landCheckedOnHKE inp json (wsId ws) o l st dir (wsId ws) rit
              (rd ++ gr) b (baseOn st b).1 st.nextChange
              (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2
                (resolveExtraT rows (mainOf st).length inp.now (wsId ws) ids)))
              (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2
                (resolveExtraRS rows (mainOf st).length inp.now (wsId ws) ids)))
        if idsKnownL rows (Forge.Thin.storeOfT st) ids then land () else
        match itemsC rows st with
        | .error e => failA json e
        | .ok its =>
        match ids.find? fun id => !its.any (·.id == id) with
        | some id => failA json s!"unknown conflict {id} (see mochi conflicts)"
        | none => land ()
    | cmd => runAOnGIK hot (itemsC rows) cmd inp o l st

/-- **`runAOnGRKS` is `runAOnGRKR`**, on every input. -/
theorem runAOnGRKS_eq_R : @runAOnGRKS = @runAOnGRKR := by
  funext hot rows cmd inp o l st
  unfold runAOnGRKS runAOnGRKR
  cases hot with
  | false => rfl
  | true =>
    cases cmd with
    | resolve ids ws it rd j =>
      simp only [resolveExtraRS_eq, landCheckedOnHKE_eq, buildReadsS_eq, Bool.not_true, Bool.false_eq_true, ite_false]
      by_cases hd : (splitPath (wsDir ws)).contains ".mochi" = true
      · simp only [hd, ite_true]
      · simp only [hd, Bool.false_eq_true, ite_false]
        cases Base.parse inp.base with
        | none => rfl
        | some b =>
          simp only []
          cases priorLanding st (wsId ws) ((if it.isEmpty = true then "" else it ++ "; ") ++ "resolve " ++
            " ".intercalate ids) b inp.files with
          | some c => rfl
          | none =>
            simp only []
            by_cases hk : idsKnownL rows (Forge.Thin.storeOfT st) ids = true
            · obtain ⟨its, h1, h2⟩ := itemsC_known hk
              simp only [hk, ite_true, h1, h2]
            · simp only [hk, Bool.false_eq_true, ite_false]
              rfl
    | _ => rfl

/-- **`runAOnGRKS` is `runAOnGRK`**, on every input. -/
theorem runAOnGRKS_eq : @runAOnGRKS = @runAOnGRK := by
  rw [runAOnGRKS_eq_R, runAOnGRK_eq_R]

/-- `runAOnGRR` with `runAOnGRKS`. -/
def runAOnGRRS (hot : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (o l : Thunk Bytes)
    (st : FState) : List Action :=
  if hot then
    match cmd with
    | .refresh ws j => refreshActsOnRK rows hotRep inp j ws o l st
    | cmd => runAOnGRKS hot rows cmd inp o l st
  else runAOnGRKS hot rows cmd inp o l st

/-- **`runAOnGRRS` is `runAOnGRR`**, as functions: the daemon's planner, compiled
where this lemma is imported (`Mochi.Remote.PlanT`), takes the short cuts. -/
@[csimp] theorem runAOnGRR_eq_S : @runAOnGRR = @runAOnGRRS := by
  funext hot rows cmd inp o l st
  unfold runAOnGRR runAOnGRRS
  rw [runAOnGRKS_eq]
  cases hot <;> cases cmd <;> rfl

end Mochi.Impl.Agent
