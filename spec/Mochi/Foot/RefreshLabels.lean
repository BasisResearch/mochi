import Mochi.Foot.RefreshFrontier

/-! File history labels for a refresh across forks. A writer or a merge of
different labels gets a fresh label. Otherwise every parent represents the
same graph and the merge is idempotent. No equality of tree snapshots follows. -/
namespace Mochi.Foot.RefreshLabels
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent
open SnapshotJoinMemo TreeReadMap

abbrev Labels := Std.HashMap Nat Nat

def label (m : Labels) (i : Nat) (writes : Bool) (ds : List Nat) : Nat :=
  if writes then i else
  match ds with
  | [] => i
  | d::rest =>
    match m[d]? with
    | none => i
    | some k => if rest.all (fun e => m[e]? == some k) then k else i

def push (cache : KeyCache) (R : Rd) (writers : Std.HashSet Nat) (m : Labels) (i : Nat) : Labels :=
  m.insert i (label m i (writers.contains i) (cachedDeps cache R i))

private theorem merge_same (R : Rd) (get : Nat → G) (x : G) :
    ∀ d ds, (∀ e ∈ d::ds, get e = x) → merge R get (d::ds) = x
  | d, [], h => h d List.mem_cons_self
  | d, e::ds, h => by
    rw [merge,merge_same R get x e ds (fun a ha => h a (List.mem_cons_of_mem d ha)),
      h d List.mem_cons_self]
    simp only [join,same_eq,beq_self_eq_true,ite_true]

private theorem inherits (m : Labels) (i : Nat) (w : Bool) (ds : List Nat)
    (h : label m i w ds ≠ i) :
    w = false ∧ ∃ d rest, ds = d::rest ∧ ∀ e ∈ ds, m[e]? = some (label m i w ds) := by
  cases w with
  | true => simp [label] at h
  | false =>
    cases ds with
    | nil => simp [label] at h
    | cons d ds =>
      cases hd : m[d]? with
      | none => simp [label,hd] at h
      | some k =>
        by_cases hw : ds.all (fun e => m[e]? == some k) = true
        · refine ⟨rfl,d,ds,rfl,?_⟩
          intro e he
          simp only [label,Bool.false_eq_true,ite_false,hd,hw,ite_true]
          rcases List.mem_cons.mp he with rfl | he
          · exact hd
          · exact eq_of_beq (List.all_eq_true.mp hw e he)
        · simp [label,hd,hw] at h

private def Sound (m : Labels) (t : Std.HashMap Nat G) (xs : List Nat) : Prop :=
  (∀ a b : Nat, m[a]? = m[b]? → t.getD a empty = t.getD b empty) ∧
  (∀ a j : Nat, j ∈ xs → m[a]? ≠ some j)

private theorem advance (cache : KeyCache) (R : Rd) (p : Path) (w : Std.HashSet Nat)
    (m : Labels) (t : Std.HashMap Nat G) (i : Nat) (xs : List Nat)
    (H : Sound m t (i::xs)) (hi : i ∉ xs) :
    Sound (push cache R w m i) (step cache R p w t i) xs := by
  let ds := cachedDeps cache R i
  let k := label m i (w.contains i) ds
  let x := merge R (fun d => t.getD d empty) ds
  let y := if w.contains i then own cache R i p x else x
  have keep (a) (ha : m[a]? = some k) : t.getD a empty = y := by
    have hk : k ≠ i := fun e => H.2 a i List.mem_cons_self (ha.trans (congrArg some e))
    obtain ⟨hw,d,rest,he,hm⟩ := inherits m i (w.contains i) ds hk
    have hx : x = t.getD a empty := by
      unfold x
      rw [he]
      apply merge_same
      intro e hem
      exact H.1 e a ((hm e (he.symm ▸ hem)).trans ha.symm)
    simp [y,hw,hx]
  change Sound (m.insert i k) (t.insert i y) xs
  constructor
  · intro a b
    simp only [Std.HashMap.getElem?_insert,Std.HashMap.getD_insert]
    split <;> split
    · exact fun _ => rfl
    · exact fun h => (keep b h.symm).symm
    · exact fun h => keep a h
    · exact H.1 a b
  · intro a j hj
    rw [Std.HashMap.getElem?_insert]
    split
    · intro he
      have hkj := Option.some.inj he
      have hk : k ≠ i := fun e => hi (by rw [← e,hkj]; exact hj)
      obtain ⟨_,d,rest,he',hm⟩ := inherits m i (w.contains i) ds hk
      exact H.2 d j (List.mem_cons_of_mem i hj)
        ((hm d (by rw [he']; simp)).trans (congrArg some hkj))
    · exact H.2 a j (List.mem_cons_of_mem i hj)

def labels (cache : KeyCache) (R : Rd) (p : Path) : Labels :=
  R.main.toList.foldl (push cache R (Std.HashSet.ofList (R.writers p))) {}

theorem same_graph (cache : KeyCache) (R : Rd) (p : Path) (hn : R.main.toList.Nodup)
    (a b : Nat) (he : (labels cache R p)[a]? = (labels cache R p)[b]?) :
    (table cache R p).getD a empty = (table cache R p).getD b empty := by
  let w := Std.HashSet.ofList (R.writers p)
  have aux (xs : List Nat) (m : Labels) (t : Std.HashMap Nat G) (hd : xs.Nodup)
      (H : Sound m t xs) :
      Sound (xs.foldl (push cache R w) m) (xs.foldl (step cache R p w) t) [] := by
    induction xs generalizing m t with
    | nil => exact H
    | cons i xs ih =>
      exact ih _ _ (List.nodup_cons.mp hd).2 (advance cache R p w m t i xs H (List.nodup_cons.mp hd).1)
  exact (aux _ {} {} hn (by simp [Sound])).1 a b he

/-- The caller checks membership of both versions. TabI.OK alone does not imply it. -/
def hit (cache : KeyCache) (R : Rd) (t : TabI) (i f : Nat) : Option (List Nat) := do
  let ids ← t.m[f]?
  let m := labels cache R (fileKey f)
  if m[i]? == m[t.c]? then some ids else none

theorem hit_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (g : Tree.Op → Tree.Op)
    (t : TabI) (ht : LocalFlatRead.Exact (reader g R) t)
    (i : Nat) (hi : R.main.contains i) (htc : R.main.contains t.c)
    (f ids) (hh : hit cache R t i f = some ids) :
    flatFileRd (reader g R) i f = some ids := by
  cases h : t.m[f]? with
  | none => simp [hit,h] at hh
  | some xs =>
    simp only [hit,h,Option.bind_eq_bind,Option.bind_some] at hh
    split at hh
    · next he =>
      cases hh
      have hn : R.main.toList.Nodup := hr.main.symm ▸ I.mainNodup
      have hs := same_graph cache R (fileKey f) hn i t.c (eq_of_beq he)
      have hm := LocalRefreshPair.material_eq hl I hr cache hc g i t.c f
      have htc' : flatFileRd (reader g R) t.c f = some ids := ht f ids h
      simp only [LocalRefreshPair.material,hi,htc,ite_true,hs,htc',Prod.mk.injEq] at hm
      exact hm.1.symm.trans hm.2
    · cases hh

def lookup (cache : KeyCache) (R N : Rd) (t : TabI) (i f : Nat) : Option (List Nat) :=
  match hit cache R t i f with
  | some ids => some ids
  | none => flatFileRd N i f

@[noinline] def build (cache : KeyCache) (R N : Rd) (t : TabI) (i : Nat) : TabI :=
  if R.main.contains i && R.main.contains t.c then
    ⟨i,KeyEnv.buildMap (lookup cache R N t i) (LocalRefreshPair.inodes N i)⟩
  else buildFlatTab N i

theorem build_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (g : Tree.Op → Tree.Op)
    (t : TabI) (ht : LocalFlatRead.Exact (reader g R) t) (i : Nat) :
    build cache R (reader g R) t i = buildFlatTab (reader g R) i := by
  unfold build
  split
  · next h =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hi,htc⟩ := h
    have he : lookup cache R (reader g R) t i = flatFileRd (reader g R) i := by
      funext f
      unfold lookup
      cases hh : hit cache R t i f with
      | none => rfl
      | some ids => exact (hit_eq hl I hr cache hc g t ht i hi htc f ids hh).symm
    rw [he]
    rfl
  · rfl

