import Mochi.Forge.SiteT

/-!
# C16-R-scale step 2: a site build proportional to what changed

The diffs are most of a site build, and the part that grows fastest: each landed change's
snapshot of every file it wrote is a placement run over all the ops of that file in the change's
past. That past never changes once the change is in the store: later changes have fresh ids, and
no earlier change depends on them. So a change's diff lines (`diffRows`) computed on an earlier
store are its diff lines on today's (`diffRows_append`), when the store grew by changes that are
`Fresh`: ids not already in the store and not a dependency of a change already there.

* `siteJC st fl C`: `siteJT`, taking a landed change's diff lines from `C` when it holds them.
  `siteJC_eq`: it is `siteJT st fl` whenever every entry of `C` is that change's `diffRows`.
* `cacheOf S M`: every landed change's diff lines. `cache_ok`: the cache of an earlier store
  `S0` satisfies `siteJC_eq`'s hypothesis on `S0 ++ T` when `T` is fresh and the ids are distinct,
  which `checkB` decides; so the answer is the site's (`siteJC_prev`).
* `mochi forge site-inc` prints `{"site": siteJT, "cache": cacheOf}`; with `--cache FILE` it
  reads the previous cache, and uses it only if the store's first ids are the cache's and
  `checkB` holds (`serveSiteInc_site`: whatever the file holds, the `site` part is the answer
  of `siteJT` when the file is the cache of an earlier store that today's extends).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Fast (OwnerIx ownerIx answerIx answerIx_eq)
open Mochi.Forge.Thin (thin thinL thinSrc storeOfT storeOfT_eq)

/-! ## Reachability when the edge list grows by edges out of new vertices -/

theorem path'_mono {α : Type} {es F : List (α × α)} {a b : α} (h : Path' es a b) :
    Path' (es ++ F) a b := by
  induction h with
  | edge he => exact .edge (List.mem_append_left _ he)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem path'_last {α : Type} {es : List (α × α)} {a b : α} (h : Path' es a b) :
    ∃ x, (x, b) ∈ es := by
  induction h with
  | edge he => exact ⟨_, he⟩
  | trans _ _ _ ih2 => exact ih2

theorem path'_append {α : Type} {es F : List (α × α)} (hF : ∀ e ∈ es, ∀ f ∈ F, e.2 ≠ f.1)
    {a b : α} (h : Path' (es ++ F) a b) (ha : ∀ f ∈ F, a ≠ f.1) : Path' es a b := by
  induction h with
  | @edge a b he =>
    rcases List.mem_append.1 he with he | he
    · exact .edge he
    · exact absurd rfl (ha _ he)
  | @trans a b c _ _ ih1 ih2 =>
    have p1 := ih1 ha
    obtain ⟨x, hx⟩ := path'_last p1
    exact .trans p1 (ih2 fun f hf => hF _ hx f hf)

theorem reachB_append {α : Type} [DecidableEq α] (es F : List (α × α))
    (hF : ∀ e ∈ es, ∀ f ∈ F, e.2 ≠ f.1) (a : α) (ha : ∀ f ∈ F, a ≠ f.1) :
    reachB (es ++ F) a = reachB es a := by
  funext b
  apply Bool.eq_iff_iff.2
  rw [reachB_iff, reachB_iff]
  exact ⟨fun h => path'_append hF h ha, path'_mono⟩

/-! ## Fresh changes -/

/-- `T` adds changes with new ids that no change of `S` depends on. -/
def Fresh (S T : List (Change R)) : Prop :=
  ∀ c ∈ S, ∀ d ∈ T, c.id ≠ d.id ∧ d.id ∉ c.deps

theorem mem_depPairs {S : List (Change R)} {e : ChangeId × ChangeId} :
    e ∈ depPairs S ↔ ∃ c ∈ S, e.1 = c.id ∧ e.2 ∈ c.deps := by
  unfold depPairs
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, hc, x, hx, rfl⟩; exact ⟨c, hc, rfl, hx⟩
  · rintro ⟨c, hc, h1, h2⟩; exact ⟨c, hc, e.2, h2, by rw [← h1]⟩

theorem depPairs_append (S T : List (Change R)) : depPairs (S ++ T) = depPairs S ++ depPairs T := by
  simp [depPairs, List.flatMap_append]

theorem reach_fresh {S T : List (Change R)} (hF : Fresh S T) {c : Change R} (hc : c ∈ S) :
    reachB (depPairs (S ++ T)) c.id = reachB (depPairs S) c.id := by
  rw [depPairs_append]
  apply reachB_append
  · intro e he f hf h
    obtain ⟨c1, hc1, -, h12⟩ := mem_depPairs.1 he
    obtain ⟨d, hd, hf1, -⟩ := mem_depPairs.1 hf
    exact (hF c1 hc1 d hd).2 (by rw [← hf1, ← h]; exact h12)
  · intro f hf h
    obtain ⟨d, hd, hf1, -⟩ := mem_depPairs.1 hf
    exact (hF c hc d hd).1 (by rw [h, hf1])

/-- A change of `T` is never in the past of a change of `S`. -/
theorem not_reach_fresh {S T : List (Change R)} (hF : Fresh S T) {c d : Change R} (_hc : c ∈ S)
    (hd : d ∈ T) : reachB (depPairs S) c.id d.id = false := by
  cases h : reachB (depPairs S) c.id d.id with
  | false => rfl
  | true =>
    obtain ⟨x, hx⟩ := path'_last ((reachB_iff _ _ _).1 h)
    obtain ⟨c1, hc1, -, h2⟩ := mem_depPairs.1 hx
    exact absurd h2 (hF c1 hc1 d hd).2

/-! ## A landed change's diff lines -/

abbrev DiffL := List (Nat × List (Nat × LineKind))

/-- The diff lines of `c`, per file it wrote (`diffOfP` with its past). -/
def diffRowsP (S : List (Change R)) (c : Change R) : DiffL :=
  (Agent.keys c).filterMap fun k => match k with
    | ["f", n] => n.toNat?.bind fun f => (diffOfP (reachB (depPairs S) c.id) S c f).map (f, ·)
    | _ => none

/-- `diffRowsP`, with the store's edges, adjacency and groups given (`diffRows_eq`). -/
def diffRowsG (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId))
    (fuel : Nat) (SG : List (Change R × Mochi.Remote.Flat.Groups)) (c : Change R) : DiffL :=
  let inP := memQ es c.id (pastF adj fuel c.id)
  (Agent.keys c).filterMap fun k => match k with
    | ["f", n] => n.toNat?.bind fun f => (diffOfG inP SG c f).map (f, ·)
    | _ => none

theorem diffRowsG_eq (S : List (Change R)) (c : Change R) :
    diffRowsG (depPairs S) (adjOf (depPairs S)) ((depPairs S).length + 1)
      (S.map fun d => (d, groupF d)) c = diffRowsP S c := by
  simp only [diffRowsG, diffRowsP, diffOfG_eq, memQ_eq]

theorem diffOfP_append {S T : List (Change R)} (hF : Fresh S T) {c : Change R} (hc : c ∈ S) (f : Nat) :
    diffOfP (reachB (depPairs (S ++ T)) c.id) (S ++ T) c f = diffOfP (reachB (depPairs S) c.id) S c f := by
  rw [reach_fresh hF hc]
  unfold diffOfP
  have hT : T.filter (fun d => d.id == c.id || reachB (depPairs S) c.id d.id) = [] := by
    apply List.filter_eq_nil_iff.2
    intro d hd
    have h1 : (d.id == c.id) = false := beq_eq_false_iff_ne.2 fun e => (hF c hc d hd).1 e.symm
    simp [h1, not_reach_fresh hF hc hd]
  rw [List.filter_append, hT, List.append_nil]

/-- **A landed change's diff lines do not change when fresh changes join the store.** -/
theorem diffRows_append {S T : List (Change R)} (hF : Fresh S T) {c : Change R} (hc : c ∈ S) :
    diffRowsP (S ++ T) c = diffRowsP S c := by
  unfold diffRowsP
  congr 1; funext k
  split
  · simp only [diffOfP_append hF hc]
  · rfl

/-! ## The answer with the diff lines given -/

/-- One file of a landed change's diff, as the answer prints it. -/
def rowJ (st : FState) (pm : Option (Std.HashMap Nat (List String))) (f : Nat) (ls : List (Nat × LineKind)) : J :=
  J.obj [("inode", .num f), ("path", match pathIn pm f with | some p => strsJ p | none => .null),
    ("lines", .arr (ls.map fun (x, k) => J.obj [("id", .num x), ("kind", .str k.name),
      ("text", .str (lineTextOf st x))]))]

theorem rowsJ_eq (st : FState) (pm : Option (Std.HashMap Nat (List String))) (es : List (ChangeId × ChangeId))
    (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat) (SG : List (Change R × Mochi.Remote.Flat.Groups))
    (c : Change R) :
    (diffRowsG es adj fuel SG c).map (fun x => rowJ st pm x.1 x.2) =
      (Agent.keys c).filterMap fun k => match k with
        | ["f", n] => n.toNat?.bind fun f => (diffOfG (memQ es c.id (pastF adj fuel c.id)) SG c f).map fun ls =>
            rowJ st pm f ls
        | _ => none := by
  unfold diffRowsG
  rw [List.map_filterMap]
  congr 1; funext k
  split
  · rename_i n
    cases n.toNat? with
    | none => rfl
    | some f => simp only [Option.bind_some, Option.map_map]; rfl
  · rfl

/-- `siteJT`, with each landed change's diff lines from `rows`. -/
def siteJR (st : FState) (fl : Option (List (ChangeId × List Flag))) (rows : Change R → DiffL) : J :=
  let S := storeOfT st
  let src := srcWith st S
  let M := mainOf st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let W := wMap S
  let bundle := Wire.toJ (answerIx src (ownerIx src) .bundle)
  let fsO := files src
  let pm := fsO.map pathMap
  let liveFiles := fsO.getD []
  let hist := liveFiles.map fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
    ("changes", .arr ((historyOfW W M f).map .num))]
  let diffs := (S.filter fun c => decide (c.id ∈ M)).map fun c =>
    J.obj [("change", .num c.id), ("files", .arr ((rows c).map fun x => rowJ st pm x.1 x.2))]
  let tl := match fl with
    | none => J.null
    | some ls => .arr (ls.map fun (i, fs) =>
      let before := M.takeWhile (· != i)
      let c? := S.find? (·.id == i)
      J.obj [("change", .num i), ("flags", .arr (fs.map flagJ)),
        ("reads", .arr ((c?.map (·.reads)).getD [] |>.map fun p => .str (showKeyIn src pm p))),
        ("stale", match c? with
          | some c => .arr ((staleByP (memQ es c.id (pastF adj fuel c.id)) S before c).map fun (j, ps) =>
              J.obj [("change", .num j), ("paths", .arr (ps.map fun p => .str (showKeyIn src pm p)))])
          | none => .arr [])])
  let sideJ := (conflictFilesOn src).map fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
    ("sides", .arr ((sidesOn st S f).map fun (i, b) => J.obj [("change", .num i),
      ("text", .str (Api.lineText (fun _ => some b) 0))]))]
  let rows := declsOf (Search.fastSource st st.headView)
  let declsJ := rows.map fun r => J.obj [("name", nameJ r.decl.name), ("kind", .str r.decl.kind),
    ("path", strsJ r.decl.path), ("line", .num r.decl.line), ("sorry", .bool r.hasSorry),
    ("uses", .arr (r.uses.map nameJ))]
  let obl := (queueOn st S).map fun (k, d, h) => J.obj [("id", .str k), ("decl", .str d.id),
    ("path", strsJ d.path), ("line", .num d.line), ("holder", holderJ h)]
  let prog := (progress rows).map fun (dir, t, o, s) => J.obj [("dir", .str dir), ("theorems", .num t),
    ("other", .num o), ("sorry", .num s)]
  let shell := tcbShell (Search.fastSource st st.headView) rows
  .obj [("bundle", bundle), ("history", .arr hist), ("diffs", .arr diffs), ("landings", tl),
    ("conflictSides", .arr sideJ), ("decls", .arr declsJ), ("obligations", .arr obl),
    ("progress", .obj [("dirs", .arr prog), ("shell", .arr shell)])]

/-- With every change's own diff lines it is `siteJT`. -/
theorem siteJR_eq (st : FState) (fl : Option (List (ChangeId × List Flag))) :
    siteJR st fl (diffRowsP (storeOfT st)) = siteJT st fl := by
  unfold siteJR siteJT
  simp only [← diffRowsG_eq, rowsJ_eq]
  rfl

/-- Only the landed changes' rows are read. -/
theorem siteJR_congr (st : FState) (fl : Option (List (ChangeId × List Flag))) (r r' : Change R → DiffL)
    (h : ∀ c ∈ storeOfT st, c.id ∈ mainOf st → r c = r' c) : siteJR st fl r = siteJR st fl r' := by
  unfold siteJR
  have : ((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map (fun c =>
      J.obj [("change", .num c.id), ("files", .arr ((r c).map fun x =>
        rowJ st ((files (srcWith st (storeOfT st))).map pathMap) x.1 x.2))]) =
      ((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map (fun c =>
      J.obj [("change", .num c.id), ("files", .arr ((r' c).map fun x =>
        rowJ st ((files (srcWith st (storeOfT st))).map pathMap) x.1 x.2))]) := by
    apply List.map_congr_left
    intro c hc
    obtain ⟨hc, hm⟩ := List.mem_filter.1 hc
    rw [h c hc (of_decide_eq_true hm)]
  simp only [this]

/-! ## The cache: every landed change's diff lines -/

/-- Each landed change's diff lines, by id. -/
def cacheOf (S : List (Change R)) (M : List ChangeId) : List (ChangeId × DiffL) :=
  (S.filter fun c => decide (c.id ∈ M)).map fun c => (c.id, diffRowsP S c)

def cacheMap (l : List (ChangeId × DiffL)) : Std.HashMap ChangeId DiffL :=
  l.foldr (fun x m => m.insert x.1 x.2) {}

theorem cacheMap_get (i : ChangeId) : ∀ l : List (ChangeId × DiffL), (cacheMap l)[i]? = l.lookup i
  | [] => by simp [cacheMap]
  | (g, p) :: l => by
    have ih := cacheMap_get i l
    unfold cacheMap at ih ⊢
    rw [List.foldr_cons, Std.HashMap.getElem?_insert, List.lookup_cons]
    by_cases h : g = i
    · subst h; simp only [beq_self_eq_true, if_true]
    · have hb : (i == g) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
      have hb' : (g == i) = false := beq_eq_false_iff_ne.2 h
      simp only [hb, hb', Bool.false_eq_true, if_false, ih]

theorem mem_of_lookup {i : ChangeId} {d : DiffL} : ∀ {l : List (ChangeId × DiffL)}, l.lookup i = some d → (i, d) ∈ l
  | [], h => by simp at h
  | (g, p) :: l, h => by
    rw [List.lookup_cons] at h
    by_cases hg : i = g
    · subst hg; simp only [beq_self_eq_true, if_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · have hb : (i == g) = false := beq_eq_false_iff_ne.2 hg
      simp only [hb, Bool.false_eq_true, if_false] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem find_id_nodup {c : Change R} : ∀ {L : List (Change R)}, c ∈ L → (L.map (·.id)).Nodup →
    L.find? (·.id == c.id) = some c
  | [], h, _ => by simp at h
  | c' :: L, h, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have hne : c'.id ≠ c.id := fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      have hb : (c'.id == c.id) = false := beq_eq_false_iff_ne.2 hne
      simp only [hb]
      exact find_id_nodup h hn.2

theorem lookup_rows (g : Change R → DiffL) : ∀ (L : List (Change R)) (i : ChangeId),
    (L.map fun c => (c.id, g c)).lookup i = (L.find? (·.id == i)).map g
  | [], _ => rfl
  | c :: L, i => by
    rw [List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases h : c.id = i
    · subst h; simp
    · have hb : (i == c.id) = false := beq_eq_false_iff_ne.2 fun e => h e.symm
      have hb' : (c.id == i) = false := beq_eq_false_iff_ne.2 h
      simp only [hb, hb', Bool.false_eq_true, if_false]
      exact lookup_rows g L i

theorem eq_of_id_nodup {c c' : Change R} : ∀ {L : List (Change R)}, (L.map (·.id)).Nodup → c ∈ L → c' ∈ L →
    c.id = c'.id → c = c'
  | [], _, h, _, _ => by simp at h
  | x :: L, hn, h, h', he => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with h1 | h1 <;> rcases List.mem_cons.1 h' with h2 | h2
    · rw [h1, h2]
    · rw [h1] at he; exact absurd (he ▸ List.mem_map_of_mem h2) hn.1
    · rw [h2] at he; exact absurd (he.symm ▸ List.mem_map_of_mem h1) hn.1
    · exact eq_of_id_nodup hn.2 h1 h2 he

/-- A change of the store with the id of an entry of an earlier store's cache: that entry is its
diff lines, when the store grew by fresh changes and its ids are distinct. -/
theorem cache_ok {S0 T : List (Change R)} (M0 : List ChangeId) (hF : Fresh S0 T)
    (hN : ((S0 ++ T).map (·.id)).Nodup) {c : Change R} (hc : c ∈ S0 ++ T) {d : DiffL}
    (h : (cacheMap (cacheOf S0 M0))[c.id]? = some d) : d = diffRowsP (S0 ++ T) c := by
  rw [cacheMap_get] at h
  have hm := mem_of_lookup h
  unfold cacheOf at hm
  obtain ⟨c0, hc0, he⟩ := List.mem_map.1 hm
  obtain ⟨hc0, -⟩ := List.mem_filter.1 hc0
  simp only [Prod.mk.injEq] at he
  have hc0' : c0 ∈ S0 ++ T := List.mem_append_left _ hc0
  have heq : c0 = c := eq_of_id_nodup hN hc0' hc he.1
  subst heq
  rw [← he.2, diffRows_append hF hc0]

/-! ## Deciding the conditions -/

def idSet (l : List ChangeId) : Std.HashSet ChangeId := l.foldl (·.insert ·) {}

theorem idSet_contains (x : ChangeId) : ∀ (l : List ChangeId) (s : Std.HashSet ChangeId),
    (l.foldl (·.insert ·) s).contains x = true ↔ x ∈ l ∨ s.contains x = true
  | [], s => by simp
  | y :: l, s => by
    rw [List.foldl_cons, idSet_contains x l, Std.HashSet.contains_insert]
    simp only [List.mem_cons, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h.symm)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h.symm)
      · exact .inl h
      · exact .inr (.inr h)

theorem idSet_mem {x : ChangeId} {l : List ChangeId} (h : x ∈ l) : (idSet l).contains x = true :=
  (idSet_contains x l {}).2 (.inl h)

/-- `Fresh`, decided with a hash set of `T`'s ids. -/
def freshB (S T : List (Change R)) : Bool :=
  let t := idSet (T.map (·.id))
  S.all fun c => !t.contains c.id && c.deps.all fun x => !t.contains x

theorem freshB_ok {S T : List (Change R)} (h : freshB S T = true) : Fresh S T := by
  intro c hc d hd
  have hc' := List.all_eq_true.1 h c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc'
  have hdm : (idSet (T.map (·.id))).contains d.id = true := idSet_mem (List.mem_map_of_mem hd)
  refine ⟨fun e => ?_, fun hx => ?_⟩
  · rw [e] at hc'; rw [hc'.1] at hdm; cases hdm
  · have := hc'.2 d.id hx; rw [this] at hdm; cases hdm

/-- No id twice, decided with a hash set. -/
def nodupGo : Std.HashSet ChangeId → List ChangeId → Bool
  | _, [] => true
  | s, x :: xs => !s.contains x && nodupGo (s.insert x) xs

theorem nodupGo_ok : ∀ (l : List ChangeId) (s : Std.HashSet ChangeId), nodupGo s l = true →
    l.Nodup ∧ ∀ x ∈ l, s.contains x = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | x :: xs, s, h => by
    unfold nodupGo at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ih1, ih2⟩ := nodupGo_ok xs (s.insert x) h.2
    have hins : ∀ y ∈ xs, y ≠ x ∧ s.contains y = false := by
      intro y hy
      have := ih2 y hy
      rw [Std.HashSet.contains_insert] at this
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
      exact ⟨fun e => this.1 e.symm, this.2⟩
    refine ⟨List.nodup_cons.2 ⟨fun hx => (hins x hx).1 rfl, ih1⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact (hins y hy).2

/-- The conditions under which the cache of the first `n` changes stays right. -/
def checkB (S : List (Change R)) (n : Nat) : Bool :=
  freshB (S.take n) (S.drop n) && nodupGo {} (S.map (·.id))

/-! ## The incremental answer -/

def rowsC (C : Std.HashMap ChangeId DiffL) (es : List (ChangeId × ChangeId))
    (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat) (SG : List (Change R × Mochi.Remote.Flat.Groups))
    (c : Change R) : DiffL :=
  match C[c.id]? with
  | some d => d
  | none => diffRowsG es adj fuel SG c

/-- The answer and the new cache, reading the diff lines `C` holds. -/
def siteInc (st : FState) (fl : Option (List (ChangeId × List Flag))) (C : Std.HashMap ChangeId DiffL) :
    J × List (ChangeId × DiffL) :=
  let S := storeOfT st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let SG := S.map fun d => (d, groupF d)
  let L := (S.filter fun c => decide (c.id ∈ mainOf st)).map fun c => (c.id, rowsC C es adj fuel SG c)
  let RM := cacheMap L
  (siteJR st fl fun c => (RM[c.id]?).getD [], L)

theorem siteInc_eq (st : FState) (fl : Option (List (ChangeId × List Flag))) (C : Std.HashMap ChangeId DiffL)
    (hN : ((storeOfT st).map (·.id)).Nodup)
    (hC : ∀ c ∈ storeOfT st, ∀ d, C[c.id]? = some d → d = diffRowsP (storeOfT st) c) :
    siteInc st fl C = (siteJT st fl, cacheOf (storeOfT st) (mainOf st)) := by
  have hrow : ∀ c ∈ storeOfT st, rowsC C (depPairs (storeOfT st)) (adjOf (depPairs (storeOfT st)))
      ((depPairs (storeOfT st)).length + 1) ((storeOfT st).map fun d => (d, groupF d)) c =
      diffRowsP (storeOfT st) c := by
    intro c hc
    unfold rowsC
    cases h : C[c.id]? with
    | some d => exact hC c hc d h
    | none => exact diffRowsG_eq _ c
  have hL : ((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map (fun c =>
      (c.id, rowsC C (depPairs (storeOfT st)) (adjOf (depPairs (storeOfT st)))
        ((depPairs (storeOfT st)).length + 1) ((storeOfT st).map fun d => (d, groupF d)) c)) =
      cacheOf (storeOfT st) (mainOf st) := by
    unfold cacheOf
    apply List.map_congr_left
    intro c hc
    rw [hrow c (List.mem_filter.1 hc).1]
  have hNf : (((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map (·.id)).Nodup :=
    hN.sublist ((List.filter_sublist).map _)
  unfold siteInc
  simp only [hL]
  congr 1
  rw [← siteJR_eq]
  apply siteJR_congr
  intro c hc hm
  rw [cacheMap_get, cacheOf, lookup_rows, find_id_nodup (List.mem_filter.2 ⟨hc, decide_eq_true hm⟩) hNf]
  rfl

/-- **The cache of the store's first `n` changes gives the site's answer**, when `checkB` holds. -/
theorem siteInc_prev (st : FState) (fl : Option (List (ChangeId × List Flag))) (n : Nat) (M0 : List ChangeId)
    (hck : checkB (storeOfT st) n = true) :
    siteInc st fl (cacheMap (cacheOf ((storeOfT st).take n) M0)) =
      (siteJT st fl, cacheOf (storeOfT st) (mainOf st)) := by
  unfold checkB at hck
  simp only [Bool.and_eq_true] at hck
  have hF := freshB_ok hck.1
  have hN := (nodupGo_ok _ _ hck.2).1
  apply siteInc_eq st fl _ hN
  intro c hc d h
  have hS := List.take_append_drop n (storeOfT st)
  have hc' : c ∈ (storeOfT st).take n ++ (storeOfT st).drop n := by rw [hS]; exact hc
  have hN' : (((storeOfT st).take n ++ (storeOfT st).drop n).map (·.id)).Nodup := by rw [hS]; exact hN
  have := cache_ok M0 hF hN' hc' h
  rw [hS] at this
  exact this

theorem siteInc_empty (st : FState) (fl : Option (List (ChangeId × List Flag)))
    (hN : ((storeOfT st).map (·.id)).Nodup) :
    siteInc st fl {} = (siteJT st fl, cacheOf (storeOfT st) (mainOf st)) :=
  siteInc_eq st fl {} hN fun c _ d h => by simp at h

/-! ## The cache as JSON -/

def kindN : LineKind → Nat
  | .kept => 0 | .added => 1 | .removed => 2

def kindOfN : Nat → Option LineKind
  | 0 => some .kept | 1 => some .added | 2 => some .removed | _ => none

def lineJ (x : Nat × LineKind) : J := .arr [.num x.1, .num (kindN x.2)]
def fileJ (x : Nat × List (Nat × LineKind)) : J := .arr [.num x.1, .arr (x.2.map lineJ)]
def rowCJ (x : ChangeId × DiffL) : J := .arr [.num x.1, .arr (x.2.map fileJ)]

/-- The cache file: the store's length and ids when it was written, and the rows. -/
def cacheJ (n : Nat) (ids : List ChangeId) (l : List (ChangeId × DiffL)) : J :=
  .obj [("n", .num n), ("ids", .arr (ids.map .num)), ("rows", .arr (l.map rowCJ))]

def numOf : J → Option Nat
  | .num n => some n
  | _ => none

def lineOf : J → Option (Nat × LineKind)
  | .arr [.num x, .num k] => (kindOfN k).map (x, ·)
  | _ => none

def fileOf : J → Option (Nat × List (Nat × LineKind))
  | .arr [.num f, .arr ls] => (ls.mapM lineOf).map (f, ·)
  | _ => none

def rowOf : J → Option (ChangeId × DiffL)
  | .arr [.num i, .arr d] => (d.mapM fileOf).map (i, ·)
  | _ => none

def cacheOfJ : J → Option (Nat × List ChangeId × List (ChangeId × DiffL))
  | .obj [("n", .num n), ("ids", .arr ids), ("rows", .arr rs)] =>
    match ids.mapM numOf, rs.mapM rowOf with
    | some ids, some rs => some (n, ids, rs)
    | _, _ => none
  | _ => none

theorem mapM_inv {α β : Type} (enc : α → β) (dec : β → Option α) (h : ∀ x, dec (enc x) = some x) :
    ∀ l : List α, (l.map enc).mapM dec = some l
  | [] => rfl
  | x :: l => by simp [List.mapM_cons, h, mapM_inv enc dec h l]

theorem lineOf_lineJ (x : Nat × LineKind) : lineOf (lineJ x) = some x := by
  obtain ⟨x, k⟩ := x; cases k <;> rfl

theorem fileOf_fileJ (x : Nat × List (Nat × LineKind)) : fileOf (fileJ x) = some x := by
  obtain ⟨f, ls⟩ := x
  simp [fileJ, fileOf, mapM_inv lineJ lineOf lineOf_lineJ]

theorem rowOf_rowCJ (x : ChangeId × DiffL) : rowOf (rowCJ x) = some x := by
  obtain ⟨i, d⟩ := x
  simp [rowCJ, rowOf, mapM_inv fileJ fileOf fileOf_fileJ]

/-- The cache file reads back as written. -/
theorem cacheOfJ_cacheJ (n : Nat) (ids : List ChangeId) (l : List (ChangeId × DiffL)) :
    cacheOfJ (cacheJ n ids l) = some (n, ids, l) := by
  simp [cacheJ, cacheOfJ, mapM_inv J.num numOf (fun _ => rfl), mapM_inv rowCJ rowOf rowOf_rowCJ]

/-! ## `mochi forge site-inc` -/

/-- The cache to use: the previous one's rows if the store's first ids are the ones it was
written for and `checkB` holds; else none. -/
def cacheIn (S : List (Change R)) (prev : Option J) : Std.HashMap ChangeId DiffL :=
  match prev.bind cacheOfJ with
  | some (n, ids0, l) => if (S.map (·.id)).take n == ids0 && checkB S n then cacheMap l else {}
  | none => {}

/-- `{"site": the answer, "cache": every landed change's diff lines}` (`siteIncJ_eq`). -/
def siteIncJ (st : FState) (fl : Option (List (ChangeId × List Flag))) (prev : Option J) : J :=
  let S := storeOfT st
  let ids := S.map (·.id)
  if nodupGo {} ids then
    let r := siteInc st fl (cacheIn S prev)
    .obj [("site", r.1), ("cache", cacheJ S.length ids r.2)]
  else .obj [("site", siteJT st fl), ("cache", .null)]

/-- What `siteIncJ` answers when the previous cache, if any, was written for a store that today's
store extends (its first `n` changes are the ones it was computed on). -/
def siteIncSpec (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  let S := storeOfT st
  let ids := S.map (·.id)
  if nodupGo {} ids then .obj [("site", siteJT st fl), ("cache", cacheJ S.length ids (cacheOf S (mainOf st)))]
  else .obj [("site", siteJT st fl), ("cache", .null)]

/-- **Its site part is the site's answer** (`siteJT_eq`, `siteJR_eq`), whatever cache it is
given, as long as that cache, if it decodes, was computed on the store's first `n` changes. -/
theorem siteIncJ_eq (st : FState) (fl : Option (List (ChangeId × List Flag))) (prev : Option J)
    (hprev : ∀ n ids0 l, prev.bind cacheOfJ = some (n, ids0, l) →
      ∃ M0, l = cacheOf ((storeOfT st).take n) M0) :
    siteIncJ st fl prev = siteIncSpec st fl := by
  unfold siteIncJ siteIncSpec
  dsimp only
  split
  · rename_i hn
    have hN := (nodupGo_ok _ _ hn).1
    have : siteInc st fl (cacheIn (storeOfT st) prev) = (siteJT st fl, cacheOf (storeOfT st) (mainOf st)) := by
      unfold cacheIn
      split
      · rename_i n ids0 l hp
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨M0, rfl⟩ := hprev n ids0 l hp
          exact siteInc_prev st fl n M0 hc.2
        · exact siteInc_empty st fl hN
      · exact siteInc_empty st fl hN
    simp only [this]
  · rfl

/-- The previous cache, as `mochi forge site-inc` printed it, reads back as computed. -/
theorem prev_cache (st0 : FState) (fl : Option (List (ChangeId × List Flag))) :
    (parse (siteIncSpec st0 fl).enc).bind (fun j => match j with
      | .obj [("site", _), ("cache", c)] => cacheOfJ c
      | _ => none) =
    if nodupGo {} ((storeOfT st0).map (·.id)) then
      some ((storeOfT st0).length, (storeOfT st0).map (·.id), cacheOf (storeOfT st0) (mainOf st0))
    else none := by
  rw [parse_enc]
  unfold siteIncSpec
  dsimp only
  by_cases h : nodupGo {} ((storeOfT st0).map (·.id)) = true
  · simp [h, cacheOfJ_cacheJ]
  · simp [h, cacheOfJ]

def serveSiteInc (noFlags : Bool) (prev : Option J) (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ =>
    let fl := if noFlags then none else flagsOf st
    [.act (say (String.ofList ((siteIncJ st fl prev).enc ++ ['\n'])))]

end Mochi.Forge.Site
