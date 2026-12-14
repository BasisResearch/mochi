import Mochi.Foot.OwnerGrouped

namespace Mochi.Foot.OwnerLinear
open Mochi.Impl Mochi.Impl.Agent Mochi.Forge Mochi.Forge.Repo

def editKey : Edit R → Option (Path × Nat)
  | ⟨[],_⟩ => none
  | ⟨k::ks,o⟩ => if isIns o then some (k::ks,o.id) else none

def ins (c : Change R) : List (Path × Nat) := c.edits.filterMap editKey

theorem mem_ins (c : Change R) (p : Path) (x : Nat) :
    (p,x) ∈ ins c ↔ (p,x) ∈ Fast.insKeys c := by
  rw [Fast.mem_insKeys]
  cases p with
  | nil =>
    simp only [insertsB,lopsAt,List.any_nil,Bool.false_eq_true,iff_false,ins,List.mem_filterMap]
    rintro ⟨⟨q,o⟩,_,he⟩
    cases q with
    | nil => simp [editKey] at he
    | cons k ks => simp [editKey] at he
  | cons k ks =>
    change _ ↔ (c.opsAt (k::ks)).any (fun o => o.id == x && isIns o) = true
    rw [List.any_eq_true]
    simp only [ins,List.mem_filterMap,Bool.and_eq_true,beq_iff_eq,Change.opsAt,List.mem_filterMap]
    constructor
    · rintro ⟨⟨q,o⟩,he,hkey⟩
      cases q with
      | nil => simp [editKey] at hkey
      | cons a as =>
        simp only [editKey] at hkey
        split at hkey
        · next hi =>
          have hh := Option.some.inj hkey
          have hp := congrArg Prod.fst hh
          have hx := congrArg Prod.snd hh
          cases hp
          exact ⟨o,⟨⟨k::ks,o⟩,he,by simp⟩,hx,hi⟩
        · contradiction
    · rintro ⟨o,⟨⟨q,op⟩,he,hop⟩,hx,hi⟩
      by_cases hp : q = k::ks
      · subst q
        simp only [dite_true,Option.some.injEq] at hop
        cases hop
        exact ⟨⟨k::ks,o⟩,he,by simp [editKey,hi,hx]⟩
      · simp [hp] at hop

def addKeys (c : Change R) (ks : List (Path × Nat)) (m : Fast.OwnerIx) : Fast.OwnerIx :=
  ks.foldl (fun m k => if m.contains k then m else m.insert k c) m

theorem addKeys_get (c : Change R) (ks : List (Path × Nat)) (m : Fast.OwnerIx) (k : Path × Nat) :
    (addKeys c ks m)[k]? = (m[k]?).or (if k ∈ ks then some c else none) := by
  induction ks generalizing m with
  | nil => simp [addKeys]
  | cons k' ks ih =>
    simp only [addKeys,List.foldl_cons] at *
    rw [ih]
    by_cases hc : m.contains k' = true
    · rw [if_pos hc]
      by_cases hk : k = k'
      · subst hk
        rw [Std.HashMap.contains_eq_isSome_getElem?] at hc
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.1 hc
        simp [hv]
      · simp [List.mem_cons,hk]
    · rw [if_neg hc,Std.HashMap.getElem?_insert]
      by_cases hk : k' = k
      · subst hk
        have hm : m[k']? = none := by
          rw [Std.HashMap.contains_eq_isSome_getElem?] at hc
          simpa using hc
        simp [hm]
      · have hb : (k' == k) = false := by simpa using hk
        simp [hb,List.mem_cons,Ne.symm hk]

def add (m : Fast.OwnerIx) (c : Change R) : Fast.OwnerIx := addKeys c (ins c) m

theorem add_get (m : Fast.OwnerIx) (c : Change R) (k : Path × Nat) :
    (add m c)[k]? = (m[k]?).or (if k ∈ Fast.insKeys c then some c else none) := by
  simp only [add,addKeys_get,mem_ins c k.1 k.2]

theorem fold_get (L : List (Change R)) (k : Path × Nat) :
    (L.foldl add ∅)[k]? = L.find? (fun c => decide (k ∈ Fast.insKeys c)) := by
  suffices h : ∀ m : Fast.OwnerIx, (L.foldl add m)[k]? =
      (m[k]?).or (L.find? fun c => decide (k ∈ Fast.insKeys c)) by
    rw [h]; simp
  induction L with
  | nil => intro m; simp
  | cons c L ih =>
    intro m
    rw [List.foldl_cons,ih,add_get,List.find?_cons]
    by_cases hk : k ∈ Fast.insKeys c
    · simp only [hk,decide_true,↓reduceIte]
      cases m[k]? <;> rfl
    · simp only [hk,decide_false,↓reduceIte]
      cases m[k]? <;> rfl

def build (src : Repo.Src) : Fast.OwnerIx := (OwnerGrouped.landed src).foldl add ∅

theorem build_get (src : Repo.Src) (p : Path) (x : Nat) :
    (build src)[(p,x)]? = Repo.owner src p x := by
  rw [build,OwnerGrouped.landed_eq,fold_get]
  unfold Repo.owner
  congr 1
  funext c
  rw [Bool.eq_iff_iff,decide_eq_true_iff,Fast.mem_insKeys]

theorem build_get_eq (src : Repo.Src) (p : Path) (x : Nat) :
    (build src)[(p,x)]? = (Fast.ownerIx src)[(p,x)]? := by
  rw [build_get,Fast.ownerIx_get]

theorem blameIx_eq (src : Repo.Src) (f : Nat) :
    Fast.blameIx src (build src) f = Repo.blame src f := by
  simp only [Fast.blameIx,Repo.blame,build_get]

theorem searchIx_eq (src : Repo.Src) (n : String) :
    Fast.searchIx src (build src) n = Views.searchLines src (Repo.owner src) n := by
  have he : (fun p x => (build src)[(p,x)]?) = Repo.owner src := by
    funext p x; exact build_get src p x
  simp only [Fast.searchIx,he]

theorem answerIx_eq (src : Repo.Src) (q : Api.Query) :
    Fast.answerIx src (build src) q = Api.answer src q := by
  cases q <;> simp [Fast.answerIx,Api.answer,blameIx_eq,Fast.blamesIx,Api.blamesOut,searchIx_eq] <;> rfl

end Mochi.Foot.OwnerLinear
