import Mochi.Forge.SiteFl

/-!
# C16-R-scale: placing each file's history once, not once per change

A landed change's diff at a file is the placement run (`LinesS.placeRun`) of the ops at that
file of every change in its past, so a cold page build places a busy file's whole history again
for every change that wrote it: quadratic in the file's history, and minutes to hours on a long
import. Along a file's writers in store order, the past of one writer is usually the past of
the one before it plus that change: then its placement is the previous one, run on the new
changes' ops only (`placeRun_append`).

* `buckets S`: each path's writers in store order, in one pass (`buckets_get`).
* `chainGo`: along a file's landed writers, each one's placement, from the placement of the
  file's first writers its past starts with (by ids), kept and extended along the walk; a
  writer that does not see a concurrent earlier one runs only the rest of its past from there.
  `chainGo_ok`: every placement is the one of its whole past, when the store's ids are distinct.
* `diffRowsF`: a landed change's diff lines from those placements (`diffRowsF_eq`: they are
  `diffRowsP`), and `siteIncF`, `siteIncJF`: the incremental answer and its cache with them
  (`siteIncJF_eq`: `siteIncSpec`, as `siteIncJ_eq`).
-/

namespace Mochi.Impl.LinesS
open Mochi.Lines

/-! ## Placing ops in an array -/

/-- A placement state in an array: `State` as `Array`. -/
abbrev AState := Array (OpId × Bool)

/-- Where an anchor is in the state between its sentinels: `State.full`'s `idxOf?`. -/
def idxA (a : AState) : Anchor → Option Nat
  | .start => some 0
  | .stop => some (a.size + 1)
  | .atom x => (a.findIdx? (·.1 == x)).map (· + 1)

theorem atom_beq (a x : OpId) : (Anchor.atom a == Anchor.atom x) = (a == x) := by
  cases h : a == x
  · have : a ≠ x := by simpa using h
    simp [this]
  · have : a = x := by simpa using h
    simp [this]

theorem findIdx_rest (u : Anchor) : ∀ l : List (OpId × Bool),
    List.findIdx? (· == u) (l.map (fun p => Anchor.atom p.1) ++ [.stop]) =
      match u with
      | .atom x => (l.findIdx? (·.1 == x)).map id
      | .stop => some l.length
      | .start => none
  | [] => by cases u <;> simp [List.findIdx?_cons]
  | p :: l => by
    have ih := findIdx_rest u l
    rw [List.map_cons, List.cons_append, List.findIdx?_cons, ih]
    cases u with
    | start => simp
    | stop => simp
    | atom x => rw [atom_beq]; dsimp only; rw [List.findIdx?_cons]; simp

theorem idxA_eq (a : AState) (u : Anchor) : idxA a u = (State.full a.toList).idxOf? u := by
  rcases a with ⟨l⟩
  unfold State.full State.ids List.idxOf?
  rw [List.cons_append, List.findIdx?_cons, List.map_map]
  have hf := findIdx_rest u l
  simp only [Function.comp_def] at hf ⊢
  rw [hf]
  cases u with
  | start => simp [idxA]
  | stop => simp [idxA]
  | atom x => simp [idxA, List.findIdx?_toArray]

/-- `insertAt`, in an array. -/
def insA (c : OpId × Bool) (k : Nat) (a : AState) : AState :=
  if h : k ≤ a.size then a.insertIdx k c h else a.push c

theorem insertAt_eq {α} (c : α) : ∀ (k : Nat) (l : List α),
    insertAt c k l = if k ≤ l.length then l.insertIdx k c else l ++ [c]
  | 0, l => by simp [insertAt]
  | k + 1, [] => by simp [insertAt]
  | k + 1, x :: l => by
    rw [insertAt, insertAt_eq c k l, List.length_cons]
    by_cases h : k ≤ l.length
    · simp [h, List.insertIdx_succ_cons]
    · have : ¬ k + 1 ≤ l.length + 1 := by omega
      simp [h, this]

theorem insA_eq (c : OpId × Bool) (k : Nat) (a : AState) : (insA c k a).toList = insertAt c k a.toList := by
  rw [insertAt_eq]
  unfold insA
  split
  · rename_i h
    rw [Array.toList_insertIdx, if_pos (by simpa using h : k ≤ a.toList.length)]
  · rename_i h
    rw [Array.toList_push, if_neg (by simpa using h : ¬ k ≤ a.toList.length)]

/-- `place`, in an array. -/
def placeA (o : Op) (a : AState) : Option AState :=
  match o.raw with
  | .ins u v =>
    if a.any (fun p => o.id == p.1) then none else
    match idxA a u, idxA a v with
    | some i, some j => if i < j then some (insA (o.id, true) i a) else none
    | _, _ => none
  | .del x => if a.any (fun p => x == p.1) then some (a.map fun p => (p.1, p.2 && p.1 != x)) else none

theorem any_ids (a : AState) (x : OpId) : a.any (fun p => x == p.1) = (State.ids a.toList).contains x := by
  rw [State.ids, List.contains_map, Array.any_toList]

theorem placeA_eq (o : Op) (a : AState) : (placeA o a).map (·.toList) = place o a.toList := by
  rcases o with ⟨oid, raw, past⟩
  unfold placeA place
  cases raw with
  | ins u v =>
    dsimp only
    rw [any_ids]
    split
    · rfl
    · rw [idxA_eq, idxA_eq]
      generalize List.idxOf? u (State.full a.toList) = iu
      generalize List.idxOf? v (State.full a.toList) = iv
      cases iu <;> cases iv <;> try rfl
      rename_i i j
      dsimp only
      split
      · simp only [Option.map_some, insA_eq]
      · rfl
  | del x =>
    dsimp only
    rw [any_ids]
    split
    · simp [Array.toList_map]
    · rfl

/-- `placeRun`, in an array (`placeRunA_eq`). -/
def placeRunA (l : List Op) (a : AState) : Option AState := l.foldlM (fun a o => placeA o a) a

theorem placeRunA_eq : ∀ (l : List Op) (a : AState), (placeRunA l a).map (·.toList) = placeRun l a.toList
  | [], a => rfl
  | o :: l, a => by
    unfold placeRunA placeRun
    rw [List.foldlM_cons, List.foldlM_cons]
    have h := placeA_eq o a
    cases hp : placeA o a with
    | none => rw [hp] at h; simp only [Option.map_none] at h; rw [← h]; rfl
    | some b =>
      rw [hp] at h; simp only [Option.map_some] at h; rw [← h]
      exact placeRunA_eq l b

theorem bind_placeRunA (sb : Option AState) (l : List Op) :
    (sb.bind (placeRunA l)).map (·.toList) = (sb.map (·.toList)).bind (placeRun l) := by
  cases sb with
  | none => rfl
  | some a => exact placeRunA_eq l a

end Mochi.Impl.LinesS

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Thin (storeOfT)

/-! ## A diff as a placement run, then its marks -/

/-- The line ops at `p` of a list of changes. -/
def opsOfL (L : List (Change R)) (p : Path) : List Lines.Op := L.flatMap fun d => lopsAt d p

/-- The marks of a placed file in `c`'s diff. -/
def postDiff (c : Change R) (p : Path) (st : Mochi.Lines.State) : List (Nat × LineKind) :=
  let ins := insSet c p
  let dels := delSet c p
  st.filterMap fun (x, live) =>
    if ins.contains x then (if live then some (x, .added) else none)
    else if dels.contains x then some (x, .removed)
    else if live then some (x, .kept) else none

theorem diffOfP_post (inP : ChangeId → Bool) (S : List (Change R)) (c : Change R) (f : Nat) :
    diffOfP inP S c f = (LinesS.placeRun (opsOfL (S.filter fun d => d.id == c.id || inP d.id)
      (fileKey f)) []).map (postDiff c (fileKey f)) := by
  unfold diffOfP opsOfL postDiff
  dsimp only
  generalize LinesS.placeRun _ [] = r
  cases r <;> rfl

theorem lopsAt_nil (d : Change R) {p : Path} (h : p ∉ d.writes) : lopsAt d p = [] := by
  cases p with
  | nil => rfl
  | cons k ks => exact List.eq_nil_iff_forall_not_mem.2 fun _ ho => h (Change.writes_of_opsAt ho)

theorem opsOfL_writes (p : Path) : ∀ L : List (Change R),
    opsOfL (L.filter fun d => decide (p ∈ d.writes)) p = opsOfL L p
  | [] => rfl
  | d :: L => by
    rw [List.filter_cons]
    unfold opsOfL at *
    by_cases h : p ∈ d.writes
    · simp only [h, decide_true, ite_true, List.flatMap_cons]
      congr 1
      exact opsOfL_writes p L
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, List.flatMap_cons, lopsAt_nil d h,
        List.nil_append]
      exact opsOfL_writes p L

theorem placeRun_append (A B : List Lines.Op) (s : Mochi.Lines.State) :
    LinesS.placeRun (A ++ B) s = (LinesS.placeRun A s).bind (LinesS.placeRun B) := by
  unfold LinesS.placeRun
  rw [List.foldlM_append]
  rfl

/-! ## Each path's writers, in one pass -/

def addBucket (d : Change R) (m : Std.HashMap Path (List (Change R))) : Std.HashMap Path (List (Change R)) :=
  (Agent.keys d).foldl (fun m p => m.insert p (d :: m.getD p [])) m

def buckets (S : List (Change R)) : Std.HashMap Path (List (Change R)) := S.foldr addBucket {}

theorem addBucket_go (d : Change R) (q : Path) : ∀ (ks : List Path) (m : Std.HashMap Path (List (Change R))),
    ks.Nodup → (ks.foldl (fun m p => m.insert p (d :: m.getD p [])) m).getD q [] =
      if q ∈ ks then d :: m.getD q [] else m.getD q []
  | [], m, _ => by simp
  | k :: ks, m, hn => by
    rw [List.nodup_cons] at hn
    rw [List.foldl_cons, addBucket_go d q ks _ hn.2, Std.HashMap.getD_insert]
    by_cases hk : k = q
    · subst hk
      simp only [beq_self_eq_true, ite_true, List.mem_cons, true_or, if_neg hn.1]
    · have hb : (k == q) = false := beq_eq_false_iff_ne.2 hk
      have hq : q ∈ k :: ks ↔ q ∈ ks := by
        simp only [List.mem_cons]; exact ⟨fun h => h.resolve_left (fun e => hk e.symm), .inr⟩
      simp only [hb, Bool.false_eq_true, ite_false, hq]

theorem addBucket_get (d : Change R) (q : Path) (m : Std.HashMap Path (List (Change R))) :
    (addBucket d m).getD q [] = if q ∈ Agent.keys d then d :: m.getD q [] else m.getD q [] :=
  addBucket_go d q _ m (keys_nodup d)

theorem buckets_get (p : Path) : ∀ S : List (Change R),
    (buckets S).getD p [] = S.filter fun d => decide (p ∈ d.writes)
  | [] => by simp [buckets]
  | d :: S => by
    have ih := buckets_get p S
    unfold buckets at ih ⊢
    rw [List.foldr_cons, addBucket_get, List.filter_cons, ih]
    by_cases h : p ∈ d.writes
    · simp [mem_keys.2 h, h]
    · have : p ∉ Agent.keys d := fun h' => h (mem_keys.1 h')
      simp [this, h]

/-! ## One file's placements, along its writers -/

/-- Lists of changes of `S` with the same ids are the same, when `S`'s ids are distinct. -/
theorem eq_of_ids {S : List (Change R)} (hN : (S.map (·.id)).Nodup) : ∀ {l1 l2 : List (Change R)},
    (∀ x ∈ l1, x ∈ S) → (∀ x ∈ l2, x ∈ S) → l1.map (·.id) = l2.map (·.id) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: l1, y :: l2, h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hx := eq_of_id_nodup hN (h1 x (List.mem_cons_self ..)) (h2 y (List.mem_cons_self ..)) h.1
    rw [hx, eq_of_ids hN (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
      (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) h.2]

/-- The past of `c`, at a file whose writers are `W`. -/
def pastAt (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (W : List (Change R)) (c : Change R) : List (Change R) :=
  let inP := memQ es c.id (pastF adj fuel c.id)
  W.filter fun d => d.id == c.id || inP d.id

/-- How many ids two lists start with in common. -/
def commonLen : List ChangeId → List ChangeId → Nat
  | x :: xs, y :: ys => if x == y then commonLen xs ys + 1 else 0
  | _, _ => 0

theorem take_commonLen : ∀ a b : List ChangeId, a.take (commonLen a b) = b.take (commonLen a b)
  | [], _ => by simp [commonLen]
  | _ :: _, [] => by simp [commonLen]
  | x :: xs, y :: ys => by
    unfold commonLen
    by_cases h : x = y
    · subst h
      simp only [beq_self_eq_true, ite_true, List.take_succ_cons, take_commonLen xs ys]
    · have : (x == y) = false := beq_eq_false_iff_ne.2 h
      simp [this]

/-- The line ops of a list of changes, each change's from `ops`. -/
def opsW (ops : Change R → List Lines.Op) (L : List (Change R)) : List Lines.Op := L.flatMap ops

theorem opsW_eq {S : List (Change R)} {ops : Change R → List Lines.Op} {p : Path}
    (hops : ∀ d ∈ S, ops d = lopsAt d p) {L : List (Change R)} (hL : ∀ x ∈ L, x ∈ S) :
    opsW ops L = opsOfL L p := by
  unfold opsW opsOfL
  induction L with
  | nil => rfl
  | cons d L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, hops d (hL d (List.mem_cons_self ..)),
      ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]

/-- `postDiff c p`, from `c`'s ops at `p`. -/
def postDiffO (os : List Lines.Op) (st : Mochi.Lines.State) : List (Nat × LineKind) :=
  let ins : Std.HashSet Nat := (os.filterMap fun o => if isIns o then some o.id else none).foldl (·.insert ·) {}
  let dels : Std.HashSet Nat := (os.filterMap fun o => match o.raw with | .del x => some x | _ => none).foldl (·.insert ·) {}
  st.filterMap fun (x, live) =>
    if ins.contains x then (if live then some (x, .added) else none)
    else if dels.contains x then some (x, .removed)
    else if live then some (x, .kept) else none

theorem postDiffO_eq (c : Change R) (p : Path) : postDiffO (lopsAt c p) = postDiff c p := rfl

/-- Each landed writer's placement. The walk keeps `(k, sb)`, the placement of the file's first
`k` writers; a writer whose past starts with the first `m ≥ k` of them extends it to `m`, then
runs the rest of its past; otherwise its past is placed from the empty file. -/
def chainGo (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (ops : Change R → List Lines.Op) (W : List (Change R)) :
    Nat × Option LinesS.AState → List (Change R) → List (ChangeId × Option (List (Nat × LineKind)))
  | _, [] => []
  | (k, sb), c :: cs =>
    let L := pastAt es adj fuel W c
    let m := commonLen (L.map (·.id)) (W.map (·.id))
    if k ≤ m then
      let sm := sb.bind (LinesS.placeRunA (opsW ops ((W.take m).drop k)))
      let st' := sm.bind (LinesS.placeRunA (opsW ops (L.drop m)))
      (c.id, st'.map fun a => postDiffO (ops c) a.toList) :: chainGo es adj fuel ops W (m, sm) cs
    else
      (c.id, (LinesS.placeRunA (opsW ops L) #[]).map fun a => postDiffO (ops c) a.toList) ::
        chainGo es adj fuel ops W (k, sb) cs

theorem place_split (p : Path) (A B : List (Change R)) :
    LinesS.placeRun (opsOfL (A ++ B) p) [] = (LinesS.placeRun (opsOfL A p) []).bind (LinesS.placeRun (opsOfL B p)) := by
  unfold opsOfL
  rw [List.flatMap_append, placeRun_append]

theorem chainGo_ok {S : List (Change R)} (hN : (S.map (·.id)).Nodup) (es : List (ChangeId × ChangeId))
    (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat) (p : Path) {ops : Change R → List Lines.Op}
    (hops : ∀ d ∈ S, ops d = lopsAt d p) {W : List (Change R)}
    (hW : ∀ x ∈ W, x ∈ S) :
    ∀ (cs : List (Change R)) (k : Nat) (sb : Option LinesS.AState), (∀ x ∈ cs, x ∈ S) →
      sb.map (·.toList) = LinesS.placeRun (opsOfL (W.take k) p) [] →
      ∀ i r, (i, r) ∈ chainGo es adj fuel ops W (k, sb) cs →
        ∃ c ∈ cs, c.id = i ∧ r = (LinesS.placeRun (opsOfL (pastAt es adj fuel W c) p) []).map (postDiff c p)
  | [], _, _, _, _, i, r, h => by simp [chainGo] at h
  | c :: cs, k, sb, hcs, hsb, i, r, h => by
    unfold chainGo at h
    have hL : ∀ x ∈ pastAt es adj fuel W c, x ∈ S := fun x hx => hW x (List.mem_filter.1 hx).1
    have hcS : c ∈ S := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ x ∈ cs, x ∈ S := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    dsimp only at h
    have hpd : (fun a : LinesS.AState => postDiffO (ops c) a.toList) = (postDiff c p) ∘ (·.toList) := by
      funext a; rw [hops c hcS, postDiffO_eq]; rfl
    rw [hpd] at h
    split at h
    · rename_i hkm
      generalize hm : commonLen ((pastAt es adj fuel W c).map (·.id)) (W.map (·.id)) = m at h hkm
      rw [opsW_eq hops (fun x hx => hW x (List.mem_of_mem_take (List.mem_of_mem_drop hx))),
        opsW_eq hops (fun x hx => hL x (List.mem_of_mem_drop hx))] at h
      have hsm : (sb.bind (LinesS.placeRunA (opsOfL ((W.take m).drop k) p))).map (·.toList) =
          LinesS.placeRun (opsOfL (W.take m) p) [] := by
        rw [LinesS.bind_placeRunA, hsb]
        conv => rhs; rw [← List.take_append_drop k (W.take m)]
        rw [List.take_take, Nat.min_eq_left hkm, place_split]
      have hLm : (pastAt es adj fuel W c).take m = W.take m := by
        apply eq_of_ids hN (fun x hx => hL x (List.mem_of_mem_take hx))
          (fun x hx => hW x (List.mem_of_mem_take hx))
        rw [List.map_take, List.map_take, ← hm, take_commonLen]
      have hst : ((sb.bind (LinesS.placeRunA (opsOfL ((W.take m).drop k) p))).bind
          (LinesS.placeRunA (opsOfL ((pastAt es adj fuel W c).drop m) p))).map (·.toList) =
          LinesS.placeRun (opsOfL (pastAt es adj fuel W c) p) [] := by
        rw [LinesS.bind_placeRunA, hsm]
        conv => rhs; rw [← List.take_append_drop m (pastAt es adj fuel W c)]
        rw [place_split, hLm]
      rcases List.mem_cons.1 h with h | h
      · simp only [Prod.mk.injEq] at h
        refine ⟨c, List.mem_cons_self .., h.1.symm, ?_⟩
        rw [h.2, ← hst, Option.map_map]
      · obtain ⟨c', hc', hi, hr⟩ := chainGo_ok hN es adj fuel p hops hW cs m _ hcs' hsm i r h
        exact ⟨c', List.mem_cons_of_mem _ hc', hi, hr⟩
    · rw [opsW_eq hops hL] at h
      rcases List.mem_cons.1 h with h | h
      · simp only [Prod.mk.injEq] at h
        refine ⟨c, List.mem_cons_self .., h.1.symm, ?_⟩
        rw [h.2, ← Option.map_map, LinesS.placeRunA_eq]
      · obtain ⟨c', hc', hi, hr⟩ := chainGo_ok hN es adj fuel p hops hW cs k sb hcs' hsb i r h
        exact ⟨c', List.mem_cons_of_mem _ hc', hi, hr⟩

/-- Each change's line ops by path, by id. -/
def opsMap (SG : List (Change R × Mochi.Remote.Flat.Groups)) : Std.HashMap ChangeId Mochi.Remote.Flat.Groups :=
  (SG.map fun x => (x.1.id, x.2)).foldr (fun x m => m.insert x.1 x.2) {}

/-- A change's line ops at `p`, from `GM`. -/
def opsBy (GM : Std.HashMap ChangeId Mochi.Remote.Flat.Groups) (p : Path) (d : Change R) : List Lines.Op :=
  match GM[d.id]? with
  | some g => g.getD p []
  | none => lopsAt d p

/-- One file's placements, by change id. -/
def chainMap (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (GM : Std.HashMap ChangeId Mochi.Remote.Flat.Groups)
    (M : List ChangeId) (B : Std.HashMap Path (List (Change R))) (p : Path) :
    Std.HashMap ChangeId (Option (List (Nat × LineKind))) :=
  let W := B.getD p []
  (chainGo es adj fuel (opsBy GM p) W (0, some #[]) (W.filter fun c => decide (c.id ∈ M))).foldr
    (fun x m => m.insert x.1 x.2) {}

theorem foldr_insert_mem {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] {k : α} {v : β} :
    ∀ (l : List (α × β)), (l.foldr (fun x m => m.insert x.1 x.2) ({} : Std.HashMap α β))[k]? = some v → (k, v) ∈ l
  | [], h => by simp at h
  | x :: l, h => by
    rw [List.foldr_cons, Std.HashMap.getElem?_insert] at h
    by_cases hk : x.1 = k
    · subst hk
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have : (x.1 == k) = false := beq_eq_false_iff_ne.2 hk
      simp only [this, Bool.false_eq_true, ite_false] at h
      exact List.mem_cons_of_mem _ (foldr_insert_mem l h)

theorem opsBy_ok {S : List (Change R)} (hN : (S.map (·.id)).Nodup) {p : Path} :
    ∀ d ∈ S, opsBy (opsMap (S.map fun d => (d, groupF d))) p d = lopsAt d p := by
  intro d hd
  unfold opsBy
  split
  · rename_i g hg
    unfold opsMap at hg
    have hmem := foldr_insert_mem _ hg
    simp only [List.map_map, List.mem_map, Function.comp_apply, Prod.mk.injEq] at hmem
    obtain ⟨d', hd', hid, hgd⟩ := hmem
    have : d' = d := eq_of_id_nodup hN hd' hd hid
    subst this
    rw [← hgd, groupF_get]
  · rfl

/-- Every file's placements: a map from path to `chainMap`. -/
def placeMap (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (GM : Std.HashMap ChangeId Mochi.Remote.Flat.Groups) (M : List ChangeId) (B : Std.HashMap Path (List (Change R))) :
    Std.HashMap Path (Std.HashMap ChangeId (Option (List (Nat × LineKind)))) :=
  B.fold (fun m p _ => match p with
    | ["f", _] => m.insert p (chainMap es adj fuel GM M B p)
    | _ => m) {}

theorem placeMap_get (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (GM : Std.HashMap ChangeId Mochi.Remote.Flat.Groups) (M : List ChangeId) (B : Std.HashMap Path (List (Change R))) (p : Path) {v}
    (h : (placeMap es adj fuel GM M B)[p]? = some v) : v = chainMap es adj fuel GM M B p := by
  unfold placeMap at h
  rw [Std.HashMap.fold_eq_foldl_toList] at h
  revert h
  generalize B.toList = l
  suffices ∀ (m : Std.HashMap Path (Std.HashMap ChangeId (Option (List (Nat × LineKind))))),
      (∀ v, m[p]? = some v → v = chainMap es adj fuel GM M B p) →
      ∀ v, (l.foldl (fun m (x : Path × List (Change R)) => match x.1 with
        | ["f", _] => m.insert x.1 (chainMap es adj fuel GM M B x.1)
        | _ => m) m)[p]? = some v → v = chainMap es adj fuel GM M B p by
    exact fun h => this {} (fun v h => by simp at h) v h
  induction l with
  | nil => intro m hm v h; exact hm v h
  | cons x l ih =>
    intro m hm v h
    rw [List.foldl_cons] at h
    refine ih _ ?_ v h
    intro w hw
    split at hw
    · rw [Std.HashMap.getElem?_insert] at hw
      by_cases hx : x.1 = p
      · rename_i n hx1
        subst hx
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hw
        rw [← hw, hx1]
      · have : (x.1 == p) = false := beq_eq_false_iff_ne.2 hx
        simp only [this, Bool.false_eq_true, ite_false] at hw
        exact hm w hw
    · exact hm w hw

/-! ## A landed change's diff lines, from the placements -/

/-- `diffRowsG`, reading each placement from `D` when it holds it. -/
def diffRowsF (D : Std.HashMap Path (Std.HashMap ChangeId (Option (List (Nat × LineKind)))))
    (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (SG : List (Change R × Mochi.Remote.Flat.Groups)) (c : Change R) : DiffL :=
  let inP := memQ es c.id (pastF adj fuel c.id)
  (Agent.keys c).filterMap fun k => match k with
    | ["f", n] => n.toNat?.bind fun f =>
        (match (D[fileKey f]?).bind (·[c.id]?) with
          | some r => r
          | none => diffOfG inP SG c f).map (f, ·)
    | _ => none

theorem diffRowsF_eq {S : List (Change R)} (hN : (S.map (·.id)).Nodup) (M : List ChangeId)
    {c : Change R} (hc : c ∈ S) :
    diffRowsF (placeMap (depPairs S) (adjOf (depPairs S)) ((depPairs S).length + 1) (opsMap (S.map fun d => (d, groupF d))) M (buckets S))
      (depPairs S) (adjOf (depPairs S)) ((depPairs S).length + 1) (S.map fun d => (d, groupF d)) c =
      diffRowsP S c := by
  rw [← diffRowsG_eq]
  have hval : ∀ f : Nat,
      (match ((placeMap (depPairs S) (adjOf (depPairs S)) ((depPairs S).length + 1) (opsMap (S.map fun d => (d, groupF d))) M (buckets S))[fileKey f]?).bind
          (·[c.id]?) with
        | some r => r
        | none => diffOfG (memQ (depPairs S) c.id (pastF (adjOf (depPairs S)) ((depPairs S).length + 1) c.id))
            (S.map fun d => (d, groupF d)) c f) =
      diffOfG (memQ (depPairs S) c.id (pastF (adjOf (depPairs S)) ((depPairs S).length + 1) c.id))
        (S.map fun d => (d, groupF d)) c f := by
    intro f
    cases hD : (placeMap (depPairs S) (adjOf (depPairs S)) ((depPairs S).length + 1) (opsMap (S.map fun d => (d, groupF d))) M (buckets S))[fileKey f]? with
    | none => rfl
    | some m =>
      have hm := placeMap_get _ _ _ _ _ _ _ hD
      simp only [Option.bind_some]
      cases hr : m[c.id]? with
      | none => rfl
      | some r =>
        dsimp only
        rw [hm] at hr
        unfold chainMap at hr
        have hmem := foldr_insert_mem _ hr
        have hW : ∀ x ∈ (buckets S).getD (fileKey f) [], x ∈ S := by
          rw [buckets_get]; exact fun x hx => (List.mem_filter.1 hx).1
        obtain ⟨c', hc', hid, hr'⟩ := chainGo_ok hN _ _ _ (fileKey f) (opsBy_ok hN) hW _ 0 (some #[]) (fun x hx => hW x (List.mem_filter.1 hx).1)
          (by simp [opsOfL, LinesS.placeRun]) c.id r hmem
        have hc'S : c' ∈ S := hW c' (List.mem_filter.1 hc').1
        have hcc : c' = c := eq_of_id_nodup hN hc'S hc hid
        subst hcc
        rw [hr', diffOfG_eq, memQ_eq, diffOfP_post]
        congr 2
        unfold pastAt
        rw [memQ_eq, buckets_get, List.filter_filter]
        conv => rhs; rw [← opsOfL_writes (fileKey f), List.filter_filter]
        congr 2; funext a
        rw [Bool.and_comm]
  unfold diffRowsF diffRowsG
  dsimp only
  simp only [hval]
  rfl

/-! ## The incremental answer with the placements -/

/-- The answer and the cache, each landed change's lines from `g`. -/
def siteIncW (st : FState) (fl : Option (List (ChangeId × List Flag))) (g : Change R → DiffL) :
    J × List (ChangeId × DiffL) :=
  let L := ((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map fun c => (c.id, g c)
  let RM := cacheMap L
  (siteJR st fl fun c => (RM[c.id]?).getD [], L)

theorem siteIncW_eq (st : FState) (fl : Option (List (ChangeId × List Flag))) (g : Change R → DiffL)
    (hN : ((storeOfT st).map (·.id)).Nodup)
    (hg : ∀ c ∈ storeOfT st, g c = diffRowsP (storeOfT st) c) :
    siteIncW st fl g = (siteJT st fl, cacheOf (storeOfT st) (mainOf st)) := by
  have hL : ((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map (fun c => (c.id, g c)) =
      cacheOf (storeOfT st) (mainOf st) := by
    unfold cacheOf
    apply List.map_congr_left
    intro c hc
    rw [hg c (List.mem_filter.1 hc).1]
  have hNf : (((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map (·.id)).Nodup :=
    hN.sublist ((List.filter_sublist).map _)
  unfold siteIncW
  simp only [hL]
  congr 1
  rw [← siteJR_eq]
  apply siteJR_congr
  intro c hc hm
  rw [cacheMap_get, cacheOf, lookup_rows, find_id_nodup (List.mem_filter.2 ⟨hc, decide_eq_true hm⟩) hNf]
  rfl

/-- A landed change's lines: the cache's, else from the placements. -/
def rowsF (C : Std.HashMap ChangeId DiffL)
    (D : Std.HashMap Path (Std.HashMap ChangeId (Option (List (Nat × LineKind)))))
    (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (SG : List (Change R × Mochi.Remote.Flat.Groups)) (c : Change R) : DiffL :=
  match C[c.id]? with
  | some d => d
  | none => diffRowsF D es adj fuel SG c

/-- `siteInc`, placing each file's history once for the changes the cache lacks. The placements
are made only for the changes the cache does not hold. -/
def siteIncF (st : FState) (fl : Option (List (ChangeId × List Flag))) (C : Std.HashMap ChangeId DiffL) :
    J × List (ChangeId × DiffL) :=
  let S := storeOfT st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let SG := S.map fun d => (d, groupF d)
  let M := mainOf st
  let todo := M.filter fun i => !C.contains i
  let D := placeMap es adj fuel (opsMap SG) todo (buckets S)
  siteIncW st fl (rowsF C D es adj fuel SG)

theorem siteIncF_eq (st : FState) (fl : Option (List (ChangeId × List Flag))) (C : Std.HashMap ChangeId DiffL)
    (hN : ((storeOfT st).map (·.id)).Nodup)
    (hC : ∀ c ∈ storeOfT st, ∀ d, C[c.id]? = some d → d = diffRowsP (storeOfT st) c) :
    siteIncF st fl C = (siteJT st fl, cacheOf (storeOfT st) (mainOf st)) := by
  unfold siteIncF
  apply siteIncW_eq st fl _ hN
  intro c hc
  unfold rowsF
  cases h : C[c.id]? with
  | some d => exact hC c hc d h
  | none => exact diffRowsF_eq hN _ hc

/-- `siteIncJ`, with `siteIncF`. -/
def siteIncJF (st : FState) (fl : Option (List (ChangeId × List Flag))) (prev : Option J) : J :=
  let S := storeOfT st
  let ids := S.map (·.id)
  if nodupGo {} ids then
    let r := siteIncF st fl (cacheIn S prev)
    .obj [("site", r.1), ("cache", cacheJ S.length ids r.2)]
  else .obj [("site", siteJT st fl), ("cache", .null)]

/-- **Its site part is the site's answer**, as `siteIncJ_eq`. -/
theorem siteIncJF_eq (st : FState) (fl : Option (List (ChangeId × List Flag))) (prev : Option J)
    (hprev : ∀ n ids0 l, prev.bind cacheOfJ = some (n, ids0, l) →
      ∃ M0, l = cacheOf ((storeOfT st).take n) M0) :
    siteIncJF st fl prev = siteIncSpec st fl := by
  unfold siteIncJF siteIncSpec
  dsimp only
  split
  · rename_i hn
    have hN := (nodupGo_ok _ _ hn).1
    have : siteIncF st fl (cacheIn (storeOfT st) prev) =
        (siteJT st fl, cacheOf (storeOfT st) (mainOf st)) := by
      apply siteIncF_eq st fl _ hN
      intro c hc d h
      unfold cacheIn at h
      split at h
      · rename_i n ids0 l hp
        split at h
        · rename_i hck
          simp only [Bool.and_eq_true] at hck
          obtain ⟨M0, rfl⟩ := hprev n ids0 l hp
          unfold checkB at hck
          simp only [Bool.and_eq_true] at hck
          have hF := freshB_ok hck.2.1
          have hS := List.take_append_drop n (storeOfT st)
          have hc' : c ∈ (storeOfT st).take n ++ (storeOfT st).drop n := by rw [hS]; exact hc
          have hN' : (((storeOfT st).take n ++ (storeOfT st).drop n).map (·.id)).Nodup := by rw [hS]; exact hN
          have := cache_ok M0 hF hN' hc' h
          rw [hS] at this
          exact this
        · simp at h
      · simp at h
    simp only [this]
  · rfl

def serveSiteIncF (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => [.act (say (String.ofList ((siteIncJF st (flagsK noFlags log st kept) prev).enc ++ ['\n'])))]

/-- `siteJT`, each file's history placed once (`siteJP_eq`). -/
def siteJP (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  if nodupGo {} ((storeOfT st).map (·.id)) then (siteIncF st fl {}).1 else siteJT st fl

theorem siteJP_eq (st : FState) (fl : Option (List (ChangeId × List Flag))) : siteJP st fl = siteJT st fl := by
  unfold siteJP
  split
  · rename_i hn
    rw [siteIncF_eq st fl {} (nodupGo_ok _ _ hn).1 (fun c _ d h => by simp at h)]
  · rfl

/-- `mochi forge site [--no-flags]`, each file's history placed once. -/
def serveSiteP (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) : List CAct :=
  match loadC ck log objs with
  | .needObjects => [.needObjects]
  | .err e => [.act (.err (e ++ "\n"))]
  | .ok st _ _ => [.act (say (String.ofList ((siteJP st (flagsK noFlags log st kept)).enc ++ ['\n'])))]

theorem serveSiteP_eq (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) :
    serveSiteP noFlags kept ck log objs = serveSiteK noFlags kept ck log objs := by
  unfold serveSiteP serveSiteK
  cases loadC ck log objs <;> simp only [siteJP_eq]

end Mochi.Forge.Site
