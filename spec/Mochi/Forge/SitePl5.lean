import Mochi.Forge.SitePl4

/-!
# C16-R-scale: the cursor state with the ids before the cursor

On Cove, `placeD` (`Forge/SitePl4.lean`) spent all its time in two searches when its position
hints missed: `findGo` for an anchor (from the first line) and `findFrom` for the down context
(from the insert point to the end). `CT` adds to a cursor state the set of ids before its cursor,
kept as the cursor moves (`moveToT_ok`), so that:

* the down context is after the insert point exactly when it is a line and not before the cursor
  there (`okT_eq`: two set lookups instead of a search);
* an anchor is searched outward from the cursor on the side the set names, and the index found is
  checked, else `findD` (`findT_eq`).

`placeT_ok`: the same cursor state as `placeD`. The chain and the answers are copied over it
(`siteTextT_eq`, `siteIncTextT_eq`: the same as `siteTextD` and `siteIncTextD`).
-/

namespace Mochi.Impl.LinesS
open Mochi.Lines
namespace CS

/-- A cursor state and the set of ids before its cursor. -/
structure CT where
  c : CS
  preS : Std.HashSet OpId

namespace CT

/-- `preS` is the set of `pre`'s ids. -/
def PreOK (t : CT) : Prop := ∀ x, t.preS.contains x = t.c.pre.toList.contains x

def shiftLT (t : CT) : CT := ⟨shiftL t.c, t.preS.erase t.c.pre.back!⟩
def shiftRT (t : CT) : CT := ⟨shiftR t.c, t.preS.insert t.c.post.back!⟩

def moveLT (t : CT) (i : Nat) : CT :=
  if h : i < t.c.pre.size then moveLT (shiftLT t) i else t
termination_by t.c.pre.size
decreasing_by simp [shiftLT, shiftL]; omega

def moveRT (t : CT) (i : Nat) : CT :=
  if h : t.c.pre.size < i ∧ 0 < t.c.post.size then moveRT (shiftRT t) i else t
termination_by t.c.post.size
decreasing_by simp [shiftRT, shiftR]; omega

def moveToT (t : CT) (i : Nat) : CT := if i < t.c.pre.size then moveLT t i else moveRT t i

theorem moveLT_c (i : Nat) (t : CT) : (moveLT t i).c = moveL t.c i := by
  unfold moveLT moveL
  by_cases h : i < t.c.pre.size
  · rw [dif_pos h, dif_pos h]; exact moveLT_c i (shiftLT t)
  · rw [dif_neg h, dif_neg h]
termination_by t.c.pre.size
decreasing_by simp [shiftLT, shiftL]; omega

theorem moveRT_c (i : Nat) (t : CT) : (moveRT t i).c = moveR t.c i := by
  unfold moveRT moveR
  by_cases h : t.c.pre.size < i ∧ 0 < t.c.post.size
  · rw [dif_pos h, dif_pos h]; exact moveRT_c i (shiftRT t)
  · rw [dif_neg h, dif_neg h]
termination_by t.c.post.size
decreasing_by simp [shiftRT, shiftR]; omega

theorem moveToT_c (t : CT) (i : Nat) : (moveToT t i).c = moveTo t.c i := by
  unfold moveToT moveTo
  split
  · exact moveLT_c i t
  · exact moveRT_c i t

theorem pre_nodup {s : CS} (hv : Inv s) : s.pre.toList.Nodup :=
  (List.nodup_append.1 hv.nodup).1

theorem shiftLT_ok (t : CT) (hv : Inv t.c) (h0 : t.c.pre.size ≠ 0) (hp : PreOK t) : PreOK (shiftLT t) := by
  intro x
  have hpp := toList_pop_back t.c.pre h0
  have hn := pre_nodup hv
  rw [← hpp] at hn
  have hb : t.c.pre.back! ∉ t.c.pre.pop.toList := by
    intro hm; exact (List.nodup_append.1 hn).2.2 _ hm _ (List.mem_singleton_self _) rfl
  show (t.preS.erase t.c.pre.back!).contains x = t.c.pre.pop.toList.contains x
  rw [Std.HashSet.contains_erase, hp x, ← hpp]
  generalize t.c.pre.pop.toList = A at hb ⊢
  generalize t.c.pre.back! = b at hb ⊢
  by_cases hx : b = x
  · subst hx
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_and]
    exact (Bool.eq_false_iff.2 (fun h => hb (by simpa using h))).symm
  · have h1 : (b == x) = false := beq_eq_false_iff_ne.2 hx
    have h2 : (x == b) = false := beq_eq_false_iff_ne.2 (Ne.symm hx)
    simp only [h1, h2, Bool.not_false, Bool.true_and, List.contains_append, List.contains_cons,
      List.contains_nil, Bool.or_false]

theorem shiftRT_ok (t : CT) (hp : PreOK t) : PreOK (shiftRT t) := by
  intro x
  show (t.preS.insert t.c.post.back!).contains x = (t.c.pre.push t.c.post.back!).toList.contains x
  rw [Std.HashSet.contains_insert, hp x, Array.toList_push, List.contains_append]
  simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  rw [Bool.or_comm, Bool.beq_comm]

theorem moveLT_ok (i : Nat) (t : CT) (hv : Inv t.c) (hp : PreOK t) : PreOK (moveLT t i) := by
  unfold moveLT
  by_cases h : i < t.c.pre.size
  · rw [dif_pos h]
    have h0 : t.c.pre.size ≠ 0 := by omega
    exact moveLT_ok i (shiftLT t) ((shiftL_same t.c h0 hv.pre).inv hv) (shiftLT_ok t hv h0 hp)
  · rw [dif_neg h]; exact hp
termination_by t.c.pre.size
decreasing_by simp [shiftLT, shiftL]; omega

theorem moveRT_ok (i : Nat) (t : CT) (hv : Inv t.c) (hp : PreOK t) : PreOK (moveRT t i) := by
  unfold moveRT
  by_cases h : t.c.pre.size < i ∧ 0 < t.c.post.size
  · rw [dif_pos h]
    exact moveRT_ok i (shiftRT t) ((shiftR_same t.c (by omega) hv.post).inv hv) (shiftRT_ok t hp)
  · rw [dif_neg h]; exact hp
termination_by t.c.post.size
decreasing_by simp [shiftRT, shiftR]; omega

theorem moveToT_ok (t : CT) (i : Nat) (hv : Inv t.c) (hp : PreOK t) : PreOK (moveToT t i) := by
  unfold moveToT
  split
  · exact moveLT_ok i t hv hp
  · exact moveRT_ok i t hv hp

/-! ### Lookups from the cursor -/

/-- The last index below `j` where `a` holds `x`. -/
def scanA (a : Array Nat) (x : Nat) : Nat → Option Nat
  | 0 => none
  | j + 1 => if a.getD j 0 == x then some j else scanA a x j

/-- Where `x` is: at the hint, else searched outward from the cursor on the side `preS` says,
checked, else `findD`. -/
def findT (t : CT) (x : Nat) : Option Nat :=
  match near t.c t.c.last x with
  | some k => some k
  | none =>
    if t.c.set.contains x then
      let cand := if t.preS.contains x then scanA t.c.pre x t.c.pre.size
        else (scanA t.c.post x t.c.post.size).map fun q => t.c.pre.size + (t.c.post.size - 1 - q)
      match cand with
      | some p => if p < t.c.size ∧ t.c.get p = x then some p else findD t.c x
      | none => findD t.c x
    else none

theorem findIdx_none_of {l : List Nat} {x : Nat} (h : l.contains x = false) : l.findIdx? (· == x) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro y hy
  apply Bool.eq_false_iff.2
  intro hyx
  simp only [beq_iff_eq] at hyx
  subst hyx
  have : l.contains y = true := List.contains_iff_mem.2 hy
  rw [h] at this; cases this

theorem findT_eq (t : CT) (hv : Inv t.c) (x : Nat) : findT t x = t.c.ids.findIdx? (· == x) := by
  unfold findT
  split
  · rename_i k hk
    exact (findIdx_of_get hv.nodup (near_some hk)).symm
  · split
    · dsimp only
      split
      · rename_i p _
        split
        · rename_i hp
          exact (findIdx_of_get hv.nodup (by rw [get_eq t.c p hp.1, hp.2])).symm
        · exact findD_eq t.c hv x
      · exact findD_eq t.c hv x
    · rename_i hc
      rw [hv.set] at hc
      exact (findIdx_none_of (by simpa using hc)).symm

def iuT (t : CT) : Anchor → Option Nat
  | .start => some 0
  | .stop => some (t.c.size + 1)
  | .atom x => (findT t x).map (· + 1)

theorem iuT_eq (t : CT) (hv : Inv t.c) (u : Anchor) : iuT t u = iuOf t.c u := by
  cases u with
  | start => rfl
  | stop => rfl
  | atom x => simp only [iuT, iuOf, findT_eq t hv, findD_eq t.c hv]

/-- `okOf`, with the cursor moved to `i` (`t'`): the down context is after `i` when it is a
line and not before the cursor. -/
def okT (s : CS) (i : Nat) (v : Anchor) (t' : CT) : Bool :=
  match v with
  | .start => false
  | .stop => decide (i < s.size + 1)
  | .atom y => decide (i ≤ s.size) && s.set.contains y && !t'.preS.contains y

theorem mem_take_nodup {l : List Nat} {k i y : Nat} (hN : l.Nodup) (hk : l[k]? = some y) :
    (l.take i).contains y = decide (k < i) := by
  apply Bool.eq_iff_iff.2
  simp only [List.contains_iff_mem, decide_eq_true_eq]
  constructor
  · intro hm
    obtain ⟨m, hm1, hm2⟩ := List.getElem_of_mem hm
    have hmi : m < i := by simp at hm1; omega
    have : l[m]? = some y := by
      rw [← hm2, List.getElem_take]; exact List.getElem?_eq_getElem _
    have := uniq_idx hN this hk
    omega
  · intro hki
    have : (l.take i)[k]? = some y := by rw [List.getElem?_take, if_pos hki, hk]
    exact List.mem_of_getElem? this

theorem okT_eq (t : CT) (hv : Inv t.c) (hp : PreOK t) (i : Nat) (v : Anchor) :
    okT t.c i v (moveToT t i) = okOf t.c i v (hintV t.c v) := by
  rw [ok_eq t.c hv i v]
  cases v with
  | start => rfl
  | stop => simp [okT, idxA, toA_size t.c hv]
  | atom y =>
    rw [toA_idx t.c hv, findD_eq t.c hv]
    simp only [okT]
    have hp' := moveToT_ok t i hv hp
    obtain ⟨hsame, hpos⟩ := moveTo_same t.c i hv
    cases hf : t.c.ids.findIdx? (· == y) with
    | none =>
      have hy := findIdx_none hf
      have : t.c.set.contains y = false := by rw [hv.set]; simpa using hy
      simp [this]
    | some k =>
      have hk := findIdx_some hf
      have hks : k < t.c.size := by
        rw [size_eq]; rcases (List.getElem?_eq_some_iff).1 hk with ⟨h, _⟩; exact h
      have hc : t.c.set.contains y = true := by rw [hv.set]; exact List.contains_iff_mem.2 (List.mem_of_getElem? hk)
      simp only [Option.map_some, hc, Bool.and_true]
      by_cases hi : i ≤ t.c.size
      · have hpre : (moveToT t i).c.pre.toList = t.c.ids.take i := by
          rw [moveToT_c, ← hsame.ids, ids]
          have := hpos hi
          rw [List.take_left' (by simp [this])]
        rw [hp' y, hpre, mem_take_nodup hv.nodup hk]
        simp only [decide_eq_true_eq.mpr hi, Bool.true_and]
        by_cases h : k < i
        · simp [h]; omega
        · simp [h]; omega
      · simp only [hi, decide_false, Bool.false_and]
        simp; omega

theorem setDead_pre (s : CS) (k : Nat) : (setDead s k).pre = s.pre := by
  unfold setDead; split <;> rfl

/-- `placeD`, with the set of ids before the cursor. -/
def placeT (o : Op) (t : CT) : Option CT :=
  let s := t.c
  match o.raw with
  | .ins u v =>
    if s.set.contains o.id then none else
    match iuT t u with
    | some i =>
      let hv := hintV s v
      let t' := moveToT t i
      if okT s i v t' then
        some ⟨⟨t'.c.pre.push o.id, t'.c.preL.push true, t'.c.post, t'.c.postL, t'.c.set.insert o.id, i,
          (hv.map (· + 1)).getD s.lastV⟩, t'.preS.insert o.id⟩
      else none
    | none => none
  | .del x =>
    if s.set.contains x then
      match findT t x with
      | some k => some ⟨setDead s k, t.preS⟩
      | none => some t
    else none

theorem placeT_ok (o : Op) (t : CT) (hv : Inv t.c) (hp : PreOK t) :
    (placeT o t).map (·.c) = placeD o t.c ∧ ∀ t2, placeT o t = some t2 → PreOK t2 := by
  rcases o with ⟨oid, raw, past⟩
  cases raw with
  | ins u v =>
    simp only [placeT, placeD, iuT_eq t hv u]
    by_cases hc : t.c.set.contains oid = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ite_false]
      cases iuOf t.c u with
      | none => simp
      | some i =>
        simp only [okT_eq t hv hp i v, moveToT_c]
        by_cases hok : okOf t.c i v (hintV t.c v) = true
        · simp only [hok, ite_true, Option.map_some, true_and]
          intro t2 h2
          simp only [Option.some.injEq] at h2
          subst h2
          intro x
          have hq := moveToT_ok t i hv hp x
          rw [moveToT_c] at hq
          show ((moveToT t i).preS.insert oid).contains x = ((moveTo t.c i).pre.push oid).toList.contains x
          rw [Std.HashSet.contains_insert, hq, Array.toList_push, List.contains_append]
          simp only [List.contains_cons, List.contains_nil, Bool.or_false]
          rw [Bool.or_comm, Bool.beq_comm]
        · simp [hok]
  | del x =>
    simp only [placeT, placeD]
    by_cases hc : t.c.set.contains x = true
    · simp only [hc, ite_true, findT_eq t hv, findD_eq t.c hv]
      cases t.c.ids.findIdx? (· == x) with
      | none => exact ⟨rfl, fun t2 h => by simp only [Option.some.injEq] at h; exact h ▸ hp⟩
      | some k =>
        refine ⟨rfl, fun t2 h => ?_⟩
        simp only [Option.some.injEq] at h; subst h
        intro y; show t.preS.contains y = (setDead t.c k).pre.toList.contains y
        rw [setDead_pre]; exact hp y
    · simp [hc]

/-- The empty state. -/
def empty : CT := ⟨CS.empty, {}⟩

theorem empty_ok : Inv empty.c ∧ PreOK empty := ⟨empty_inv, fun x => by simp [empty, CS.empty]⟩

def placeRunT (l : List Lines.Op) (t : CT) : Option CT := l.foldlM (fun t o => placeT o t) t

theorem placeRunT_ok : ∀ (l : List Lines.Op) (t : CT), Inv t.c → PreOK t →
    (placeRunT l t).map (·.c) = placeRunD l t.c ∧ ∀ t2, placeRunT l t = some t2 → Inv t2.c ∧ PreOK t2
  | [], t, hv, hp => ⟨rfl, fun t2 h => by simp [placeRunT] at h; exact h ▸ ⟨hv, hp⟩⟩
  | o :: l, t, hv, hp => by
    unfold placeRunT placeRunD
    rw [List.foldlM_cons, List.foldlM_cons]
    obtain ⟨h1, h2⟩ := placeT_ok o t hv hp
    obtain ⟨_, h4⟩ := placeD_ok o t.c hv
    cases hq : placeT o t with
    | none =>
      rw [hq] at h1
      simp only [Option.map_none] at h1
      rw [← h1]
      exact ⟨rfl, fun t2 h => by simp at h⟩
    | some t' =>
      rw [hq] at h1
      simp only [Option.map_some] at h1
      rw [← h1]
      exact placeRunT_ok l t' (h4 t'.c h1.symm) (h2 t' hq)

theorem bind_placeRunT (sb : Option CT) (hs : ∀ t, sb = some t → Inv t.c ∧ PreOK t) (l : List Lines.Op) :
    (sb.bind (placeRunT l)).map (·.c) = (sb.map (·.c)).bind (placeRunD l) ∧
      ∀ t, sb.bind (placeRunT l) = some t → Inv t.c ∧ PreOK t := by
  cases sb with
  | none => exact ⟨rfl, fun t h => by simp at h⟩
  | some s =>
    obtain ⟨h1, h2⟩ := placeRunT_ok l s (hs s rfl).1 (hs s rfl).2
    exact ⟨h1, fun t h => h2 t h⟩

end CT
end CS
end Mochi.Impl.LinesS

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Thin (storeOfT)
open Mochi.Impl.LinesS (CS)
open Mochi.Impl.LinesS.CS (CT)

/-- `chainGoD`, with the set of ids before the cursor. -/
def chainGoT (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (ops : Change R → List Lines.Op) (W : List (Change R)) :
    Nat × Option CT → List (Change R) → List (ChangeId × Option (List (Nat × LineKind)))
  | _, [] => []
  | (k, sb), c :: cs =>
    let L := pastAt es adj fuel W c
    let m := commonLen (L.map (·.id)) (W.map (·.id))
    if k ≤ m then
      let sm := sb.bind (CT.placeRunT (opsW ops ((W.take m).drop k)))
      let st' := sm.bind (CT.placeRunT (opsW ops (L.drop m)))
      (c.id, st'.map fun t => postDiffO (ops c) t.c.toA.toList) :: chainGoT es adj fuel ops W (m, sm) cs
    else
      (c.id, (CT.placeRunT (opsW ops L) CT.empty).map fun t => postDiffO (ops c) t.c.toA.toList) ::
        chainGoT es adj fuel ops W (k, sb) cs

theorem chainGoT_eq (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (ops : Change R → List Lines.Op) (W : List (Change R)) :
    ∀ (cs : List (Change R)) (k : Nat) (sb : Option CT), (∀ t, sb = some t → CS.Inv t.c ∧ CT.PreOK t) →
      chainGoT es adj fuel ops W (k, sb) cs = chainGoD es adj fuel ops W (k, sb.map (·.c)) cs
  | [], _, _, _ => by simp [chainGoT, chainGoD]
  | c :: cs, k, sb, hs => by
    unfold chainGoT chainGoD
    dsimp only
    generalize commonLen ((pastAt es adj fuel W c).map (·.id)) (W.map (·.id)) = m
    split
    · obtain ⟨h1, h2⟩ := CT.bind_placeRunT sb hs (opsW ops ((W.take m).drop k))
      obtain ⟨h3, _⟩ := CT.bind_placeRunT _ h2 (opsW ops ((pastAt es adj fuel W c).drop m))
      have e1 := chainGoT_eq es adj fuel ops W cs m _ h2
      rw [e1, ← h1, ← h3, Option.map_map]
      rfl
    · obtain ⟨h1, _⟩ := CT.placeRunT_ok (opsW ops (pastAt es adj fuel W c)) CT.empty CT.empty_ok.1 CT.empty_ok.2
      have e1 := chainGoT_eq es adj fuel ops W cs k sb hs
      rw [e1, show CS.empty = CT.empty.c from rfl, ← h1, Option.map_map]
      rfl

def chainMapT (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (GM : Std.HashMap ChangeId Mochi.Remote.Flat.Groups)
    (M : List ChangeId) (B : Std.HashMap Path (List (Change R))) (p : Path) :
    Std.HashMap ChangeId (Option (List (Nat × LineKind))) :=
  let W := B.getD p []
  (chainGoT es adj fuel (opsBy GM p) W (0, some CT.empty) (W.filter fun c => decide (c.id ∈ M))).foldr
    (fun x m => m.insert x.1 x.2) {}

theorem chainMapT_eq : @chainMapT = @chainMapD := by
  funext es adj fuel GM M B p
  unfold chainMapT chainMapD
  dsimp only
  rw [chainGoT_eq _ _ _ _ _ _ 0 (some CT.empty) (fun t h => by simp at h; exact h ▸ CT.empty_ok)]
  rfl

def placeMapT (es : List (ChangeId × ChangeId)) (adj : Std.HashMap ChangeId (List ChangeId)) (fuel : Nat)
    (GM : Std.HashMap ChangeId Mochi.Remote.Flat.Groups) (M : List ChangeId) (B : Std.HashMap Path (List (Change R))) :
    Std.HashMap Path (Std.HashMap ChangeId (Option (List (Nat × LineKind)))) :=
  B.fold (fun m p _ => match p with
    | ["f", _] => m.insert p (chainMapT es adj fuel GM M B p)
    | _ => m) {}

theorem placeMapT_eq : @placeMapT = @placeMapD := by
  funext es adj fuel GM M B
  unfold placeMapT placeMapD
  rw [chainMapT_eq]
  try rfl

def siteIncFT (st : FState) (fl : Option (List (ChangeId × List Flag))) (C : Std.HashMap ChangeId DiffL) :
    J × List (ChangeId × DiffL) :=
  let S := storeOfT st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let SG := S.map fun d => (d, groupF d)
  let M := mainOf st
  let todo := M.filter fun i => !C.contains i
  let D := placeMapT es adj fuel (opsMap SG) todo (buckets S)
  siteIncW st fl (rowsF C D es adj fuel SG)

theorem siteIncFT_eq : @siteIncFT = @siteIncFD := by
  funext st fl C
  unfold siteIncFT siteIncFD
  rw [placeMapT_eq]

def siteIncJFT (st : FState) (fl : Option (List (ChangeId × List Flag))) (prev : Option J) : J :=
  let S := storeOfT st
  let ids := S.map (·.id)
  if nodupGo {} ids then
    let r := siteIncFT st fl (cacheIn S prev)
    .obj [("site", r.1), ("cache", cacheJ S.length ids r.2)]
  else .obj [("site", siteJT st fl), ("cache", .null)]

theorem siteIncJFT_eq : @siteIncJFT = @siteIncJFD := by
  funext st fl prev
  unfold siteIncJFT siteIncJFD
  rw [siteIncFT_eq]

def siteJPT (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  if nodupGo {} ((storeOfT st).map (·.id)) then (siteIncFT st fl {}).1 else siteJT st fl

theorem siteJPT_eq : @siteJPT = @siteJPD := by
  funext st fl
  unfold siteJPT siteJPD
  rw [siteIncFT_eq]

/-- `siteText`, placing on cursor states. -/
def siteTextT (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) :
    Option String × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (lineS (siteJPT st (flagsK noFlags log st kept))), [])

theorem siteTextT_eq : @siteTextT = @siteTextD := by
  funext noFlags kept ck log objs
  unfold siteTextT siteTextD
  rw [siteJPT_eq]
  try rfl

/-- `siteIncText`, placing on cursor states. -/
def siteIncTextT (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) : Option String × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (lineS (siteIncJFT st (flagsK noFlags log st kept) prev)), [])

theorem siteIncTextT_eq : @siteIncTextT = @siteIncTextD := by
  funext noFlags kept prev ck log objs
  unfold siteIncTextT siteIncTextD
  rw [siteIncJFT_eq]
  try rfl

end Mochi.Forge.Site
