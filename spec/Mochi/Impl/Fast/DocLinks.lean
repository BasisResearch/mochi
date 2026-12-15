import Mochi.Impl.Fast.LinesChainCache
import Mochi.Impl.Fast.Proof.LinesOrder

/-! A live document has two sentinel keys and persistent forward/backward links. Checked splices preserve the exact key sequence, membership, count, and read-back. These structures store live IDs only; no historical line graph is required. -/

namespace Mochi.Impl.Fast.FL
open Mochi.Lines

def nextAt : List Nat → Nat → Option Nat
  | [], _ => none
  | a::xs, x => if x = a then xs.head? else nextAt xs x

theorem nextAt_absent (xs : List Nat) (x : Nat) (hx : x ∉ xs) : nextAt xs x = none := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hh : x ≠ y := fun h => hx (h ▸ List.mem_cons_self ..)
    simp only [nextAt, if_neg hh]
    exact ih (fun h => hx (List.mem_cons_of_mem _ h))

theorem nextAt_insert (P Q : List Nat) (u k v x : Nat)
    (hn : (P ++ u::v::Q).Nodup) (hk : k ∉ P ++ u::v::Q) :
    nextAt (P ++ u::k::v::Q) x =
      if x = k then some v else if x = u then some k else nextAt (P ++ u::v::Q) x := by
  induction P with
  | nil =>
    have hku : k ≠ u := fun h => hk (h ▸ List.mem_cons_self ..)
    have hkv : k ≠ v := fun h => hk (by simp [h])
    by_cases hxu : x = u
    · subst x; simp [nextAt, Ne.symm hku]
    · by_cases hxk : x = k
      · subst x; simp [nextAt, hku, hkv]
      · simp [nextAt, hxu, hxk]
  | cons a P ih =>
    have h := List.nodup_cons.1 hn
    have hka : k ≠ a := fun he => hk (he ▸ List.mem_cons_self ..)
    have hau : a ≠ u := fun he => h.1 (by simp [he])
    have ht := ih h.2 (fun he => hk (List.mem_cons_of_mem _ he))
    by_cases hxa : x = a
    · subst x
      cases P <;> simp [nextAt, Ne.symm hka, hau]
    · simp only [List.cons_append, nextAt, if_neg hxa]
      exact ht

theorem nextAt_erase (P Q : List Nat) (u k v x : Nat)
    (hn : (P ++ u::k::v::Q).Nodup) :
    nextAt (P ++ u::v::Q) x =
      if x = k then none else if x = u then some v else nextAt (P ++ u::k::v::Q) x := by
  induction P with
  | nil =>
    have hu : u ≠ k := fun he => (List.nodup_cons.1 hn).1 (by simp [he])
    have hk : k ∉ v::Q := (List.nodup_cons.1 (List.nodup_cons.1 hn).2).1
    by_cases hxu : x = u
    · subst x; simp [nextAt, hu]
    · by_cases hxk : x = k
      · subst x
        simp only [List.nil_append, nextAt, if_neg (Ne.symm hu), ↓reduceIte]
        exact nextAt_absent _ _ hk
      · simp [nextAt, hxu, hxk]
  | cons a P ih =>
    have h := List.nodup_cons.1 hn
    have hak : a ≠ k := fun he => h.1 (by simp [he])
    have hau : a ≠ u := fun he => h.1 (by simp [he])
    have ht := ih h.2
    by_cases hxa : x = a
    · subst x
      cases P <;> simp [nextAt, hak, hau]
    · simp only [List.cons_append, nextAt, if_neg hxa]
      exact ht


structure RefLinks where
  next : NMap Nat := ({} : NMap Nat).insert 0 1
  prev : NMap Nat := ({} : NMap Nat).insert 1 0
  nodes : NSet := (({} : NSet).insert 0).insert 1

structure RefLinks.OK (m : RefLinks) (S : List Nat) : Prop where
  next : ∀ x, m.next[x]? = nextAt S x
  prev : ∀ x, m.prev[x]? = nextAt S.reverse x
  nodes : ∀ x, m.nodes.contains x = decide (x ∈ S)

def RefLinks.insert (m : RefLinks) (u k v : Nat) : RefLinks :=
  ⟨(m.next.insert u k).insert k v, (m.prev.insert v k).insert k u, m.nodes.insert k⟩

def RefLinks.erase (m : RefLinks) (u k v : Nat) : RefLinks :=
  ⟨(m.next.erase k).insert u v, (m.prev.erase k).insert v u, m.nodes.erase k⟩

theorem RefLinks.insert_ok (m : RefLinks) (P Q : List Nat) (u k v : Nat)
    (hm : m.OK (P ++ u::v::Q)) (hn : (P ++ u::v::Q).Nodup)
    (hk : k ∉ P ++ u::v::Q) : (m.insert u k v).OK (P ++ u::k::v::Q) := by
  constructor
  · intro x
    simp only [RefLinks.insert, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
    rw [hm.next, nextAt_insert P Q u k v x hn hk]
    simp only [eq_comm]
  · intro x
    have hn' : (Q.reverse ++ v::u::P.reverse).Nodup := by
      simpa only [List.Nodup, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using (List.pairwise_reverse (R := fun (a b : Nat) => a ≠ b)).2 (hn.imp (fun h => Ne.symm h))
    have hk' : k ∉ Q.reverse ++ v::u::P.reverse := by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm, or_comm] using hk
    simp only [RefLinks.insert, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
    rw [hm.prev]
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rw [nextAt_insert Q.reverse P.reverse v k u x hn' hk']
    simp only [eq_comm]
  · intro x
    rw [RefLinks.insert, pPresent_insert, hm.nodes]
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_append, List.mem_cons]
    simp only [eq_comm, or_assoc, or_left_comm, or_comm]

theorem nextAt_some (S : List Nat) (x v : Nat) (h : nextAt S x = some v) :
    ∃ P Q, S = P ++ x::v::Q := by
  induction S with
  | nil => cases h
  | cons a S ih =>
    by_cases hx : x = a
    · subst a
      cases S with
      | nil => simp [nextAt] at h
      | cons b S =>
        have hb : b = v := by simpa [nextAt] using h
        subst b
        exact ⟨[],S,rfl⟩
    · have h' : nextAt S x = some v := by simpa only [nextAt,if_neg hx] using h
      obtain ⟨P,Q,hp⟩ := ih h'
      exact ⟨a::P,Q,by simp [hp]⟩

theorem RefLinks.erase_ok (m : RefLinks) (P Q : List Nat) (u k v : Nat)
    (hm : m.OK (P ++ u::k::v::Q)) (hn : (P ++ u::k::v::Q).Nodup) :
    (m.erase u k v).OK (P ++ u::v::Q) := by
  have huk : u ≠ k := fun he => (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 (by simp [he])
  have hvk : v ≠ k := fun he =>
    (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).2).1 (by simp [he])
  constructor
  · intro x
    simp only [RefLinks.erase, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase,
      Std.compare_eq_iff_eq]
    rw [hm.next, nextAt_erase P Q u k v x hn]
    by_cases hxk : x = k <;> by_cases hxu : x = u <;> simp_all [eq_comm]
  · intro x
    have hn' : (Q.reverse ++ v::k::u::P.reverse).Nodup := by
      simpa only [List.Nodup, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using (List.pairwise_reverse (R := fun (a b : Nat) => a ≠ b)).2 (hn.imp (fun h => Ne.symm h))
    simp only [RefLinks.erase, Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase,
      Std.compare_eq_iff_eq]
    rw [hm.prev]
    simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append, List.cons_append, List.nil_append]
    rw [nextAt_erase Q.reverse P.reverse v k u x hn']
    by_cases hxk : x = k <;> by_cases hxv : x = v <;> simp_all [eq_comm]
  · intro x
    simp only [RefLinks.erase, Std.TreeSet.contains_erase, hm.nodes]
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Std.compare_eq_iff_eq,
      decide_eq_true_eq, List.mem_append, List.mem_cons]
    have hkP : k ∉ P := fun he => (List.nodup_append.1 hn).2.2 k he k (by simp) rfl
    have hkQ : k ∉ Q := fun he =>
      (List.nodup_cons.1 (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).2).1
        (List.mem_cons_of_mem _ he)
    by_cases he : k = x
    · subst x; simp_all [eq_comm]
    · simp_all [Ne.symm he]


theorem RefLinks.empty_ok : ({} : RefLinks).OK [0,1] := by
  constructor
  · intro x
    change (({} : NMap Nat).insert 0 1)[x]? = nextAt [0,1] x
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;>
      simp [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, nextAt, h0, h1, Ne.symm]
  · intro x
    change (({} : NMap Nat).insert 1 0)[x]? = nextAt [1,0] x
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;>
      simp [Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, nextAt, h0, h1, Ne.symm]
  · intro x
    change ((({} : NSet).insert 0).insert 1).contains x = decide (x ∈ [0,1])
    rw [pPresent_insert, pPresent_insert]
    change (1 == x || (0 == x || false)) = decide (x ∈ [0,1])
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, or_false, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil]
    simp only [eq_comm, or_comm, or_false]

def RefLinks.insertChecked (m : RefLinks) (u k v : Nat) : Option RefLinks :=
  if m.next[u]? = some v ∧ m.nodes.contains k = false then some (m.insert u k v) else none

theorem RefLinks.insertChecked_ok (m : RefLinks) (S : List Nat) (u k v : Nat)
    (hm : m.OK S) (hn : S.Nodup) {out : RefLinks} (h : m.insertChecked u k v = some out) :
    ∃ P Q, S = P ++ u::v::Q ∧ k ∉ S ∧ out = m.insert u k v ∧ out.OK (P ++ u::k::v::Q) := by
  unfold RefLinks.insertChecked at h
  split at h
  · next hg =>
    cases h
    obtain ⟨P,Q,he⟩ := nextAt_some S u v ((hm.next u).symm.trans hg.1)
    have hk : k ∉ S := by
      intro hk
      have hc := hm.nodes k
      simp only [hg.2, decide_eq_true hk] at hc
      cases hc
    exact ⟨P,Q,he,hk,rfl,RefLinks.insert_ok m P Q u k v (he ▸ hm) (he ▸ hn) (he ▸ hk)⟩
  · cases h

theorem nextAt_append_absent (P Q : List Nat) (x : Nat) (hx : x ∉ P) :
    nextAt (P ++ Q) x = nextAt Q x := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    have ha : x ≠ a := fun he => hx (he ▸ List.mem_cons_self ..)
    simp only [List.cons_append,nextAt,if_neg ha]
    exact ih (fun he => hx (List.mem_cons_of_mem _ he))

theorem nextAt_consecutive (S : List Nat) (u k v : Nat) (hn : S.Nodup)
    (hu : nextAt S u = some k) (hk : nextAt S k = some v) :
    ∃ P Q, S = P ++ u::k::v::Q := by
  obtain ⟨P,Q,he⟩ := nextAt_some S u k hu
  subst S
  have hn' := List.nodup_append.1 hn
  have hkP : k ∉ P := fun hp => hn'.2.2 k hp k (by simp) rfl
  have hku : k ≠ u := fun he => (List.nodup_cons.1 hn'.2.1).1 (by simp [← he])
  rw [nextAt_append_absent P (u::k::Q) k hkP] at hk
  simp only [nextAt, if_neg hku, ↓reduceIte] at hk
  cases Q with
  | nil => cases hk
  | cons b Q =>
    have hb : b = v := Option.some.inj hk
    subst b
    exact ⟨P,Q,rfl⟩

def RefLinks.eraseChecked (m : RefLinks) (k : Nat) : Option RefLinks :=
  match m.prev[k]?,m.next[k]? with
  | some u,some v =>
    if m.next[u]? = some k then some (m.erase u k v) else none
  | _,_ => none

theorem RefLinks.eraseChecked_ok (m : RefLinks) (S : List Nat) (k : Nat)
    (hm : m.OK S) (hn : S.Nodup) {out : RefLinks} (h : m.eraseChecked k = some out) :
    ∃ P Q u v, S = P ++ u::k::v::Q ∧ out = m.erase u k v ∧ out.OK (P ++ u::v::Q) := by
  unfold RefLinks.eraseChecked at h
  split at h
  · next u v _ hv =>
    split at h
    · next hu =>
      cases h
      obtain ⟨P,Q,he⟩ := nextAt_consecutive S u k v hn
        ((hm.next u).symm.trans hu) ((hm.next k).symm.trans hv)
      exact ⟨P,Q,u,v,he,rfl,RefLinks.erase_ok m P Q u k v (he ▸ hm) (he ▸ hn)⟩
    · cases h
  · cases h


def refNextFold (st : Option Nat × NMap Nat) (a : Nat) : Option Nat × NMap Nat :=
  (some a,match st.1 with | none => st.2 | some b => st.2.insert a b)

def refNextSpec (S : List Nat) : Option Nat × NMap Nat :=
  S.foldr (fun a st => refNextFold st a) (none,{})

def refNextTR (S : List Nat) : Option Nat × NMap Nat :=
  S.reverse.foldl refNextFold (none,{})

@[csimp] theorem refNextSpec_eq_TR : @refNextSpec = @refNextTR := by
  funext S
  exact List.foldr_eq_foldl_reverse

theorem refNextSpec_cons (a : Nat) (S : List Nat) :
    refNextSpec (a::S) = refNextFold (refNextSpec S) a := rfl

theorem refNextSpec_head (S : List Nat) : (refNextSpec S).1 = S.head? := by
  cases S <;> rfl

theorem refNextSpec_model (S : List Nat) (x : Nat) :
    (refNextSpec S).2[x]? = nextAt S x := by
  induction S generalizing x with
  | nil => simp [refNextSpec,nextAt]
  | cons a S ih =>
    cases S with
    | nil => simp [refNextSpec,refNextFold,nextAt]
    | cons b S =>
      rw [refNextSpec_cons]
      simp only [refNextFold,refNextSpec_head,List.head?_cons,Std.TreeMap.getElem?_insert,
        Std.compare_eq_iff_eq,ih,nextAt]
      simp only [eq_comm]

def RefLinks.ofKeys (S : List Nat) : RefLinks :=
  ⟨(refNextSpec S).2,(refNextSpec S.reverse).2,Std.TreeSet.ofList S⟩

theorem RefLinks.ofKeys_ok (S : List Nat) : (RefLinks.ofKeys S).OK S := by
  constructor
  · intro x; exact refNextSpec_model S x
  · intro x; exact refNextSpec_model S.reverse x
  · intro x
    change (Std.TreeSet.ofList S).contains x = decide (x ∈ S)
    rw [Std.TreeSet.contains_ofList]
    apply Bool.eq_iff_iff.2
    simp


def docKeys (D : List Nat) : List Nat := 0 :: D.map (·+2) ++ [1]

theorem docKeys_eq : @docKeys = @LP.keys := rfl

theorem refWalk_suffix (next : NMap Nat) :
    ∀ (T P : List Nat) (fuel : Nat) (out : Array Nat),
    (P ++ (T ++ [1])).Nodup → (∀ x, next[x]? = nextAt (P ++ (T ++ [1])) x) →
    (∀ k ∈ T, 2 ≤ k) → T.length < fuel →
    pWalk next fuel ((T ++ [1]).headD 1) out = out ++ (T.map (·-2)).toArray
  | [], P, 0, out, hn, hm, ht, hf => by simp at hf
  | [], P, fuel+1, out, hn, hm, ht, hf => by simp [pWalk]
  | k::T, P, 0, out, hn, hm, ht, hf => by simp at hf
  | k::T, P, fuel+1, out, hn, hm, ht, hf => by
    have hnp : (P ++ k::(T ++ [1])).Nodup := by simpa only [List.cons_append] using hn
    have hkP : k ∉ P := fun hk => (List.nodup_append.1 hnp).2.2 k hk k (by simp) rfl
    have hnext : next.getD k 1 = (T ++ [1]).headD 1 := by
      rw [Std.TreeMap.getD_eq_getD_getElem?,hm k]
      simp only [List.cons_append]
      rw [nextAt_append_absent P (k::(T ++ [1])) k hkP]
      simp only [nextAt,ite_true]
      cases T <;> rfl
    have hn' : ((P ++ [k]) ++ (T ++ [1])).Nodup := by
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using hn
    have hm' : ∀ x, next[x]? = nextAt ((P ++ [k]) ++ (T ++ [1])) x := by
      intro x
      simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using hm x
    have ht' : ∀ j ∈ T, 2 ≤ j := fun j hj => ht j (List.mem_cons_of_mem _ hj)
    have hk : ¬k < 2 := by have := ht k List.mem_cons_self; omega
    have hf' : T.length < fuel := by simp only [List.length_cons] at hf; omega
    simp only [List.cons_append,List.headD_cons]
    rw [pWalk,if_neg hk]
    change pWalk next fuel (next.getD k 1) (out.push (k-2)) = _
    rw [hnext,refWalk_suffix next T (P ++ [k]) fuel (out.push (k-2)) hn' hm' ht' hf']
    simp

def RefLinks.read (m : RefLinks) (count : Nat) : List Nat :=
  (pWalk m.next (count+1) (m.next.getD 0 1) #[]).toList

theorem RefLinks.read_ok (m : RefLinks) (D : List Nat) (hn : D.Nodup)
    (hm : m.OK (docKeys D)) : m.read D.length = D := by
  have hnd : ([0] ++ (D.map (·+2) ++ [1])).Nodup := by
    simpa only [LP.keys,List.singleton_append,List.cons_append,List.nil_append] using LP.keys_nodup hn
  have hlookup : ∀ x, m.next[x]? = nextAt ([0] ++ (D.map (·+2) ++ [1])) x := hm.next
  have ht : ∀ k ∈ D.map (·+2), 2 ≤ k := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := List.mem_map.1 hk
    omega
  have hs : m.next.getD 0 1 = (D.map (·+2) ++ [1]).headD 1 := by
    rw [Std.TreeMap.getD_eq_getD_getElem?,hm.next]
    simp only [docKeys,List.cons_append,nextAt,ite_true]
    cases D <;> rfl
  have hw := refWalk_suffix m.next (D.map (·+2)) [0] (D.length+1) #[] hnd hlookup ht (by simp)
  unfold RefLinks.read
  rw [hs,hw]
  simp [Function.comp_def]



structure DocRefs where
  links : RefLinks
  count : Nat

structure DocRefs.OK (m : DocRefs) (S : List Nat) : Prop where
  links : m.links.OK S
  nd : S.Nodup
  head : S.head? = some 0
  last : S.getLast? = some 1
  count : m.count + 2 = S.length

def DocRefs.ofDoc (D : List Nat) : DocRefs := ⟨RefLinks.ofKeys (docKeys D),D.length⟩

theorem DocRefs.ofDoc_ok (D : List Nat) (hn : D.Nodup) : (DocRefs.ofDoc D).OK (docKeys D) := by
  refine ⟨RefLinks.ofKeys_ok _,?_,rfl,?_,?_⟩
  · exact LP.keys_nodup hn
  · change (([0] ++ D.map (·+2)) ++ [1]).getLast? = some 1
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or]
  · simp [DocRefs.ofDoc,docKeys]

def DocRefs.insertChecked (m : DocRefs) (u k v : Nat) : Option DocRefs := do
  let links ← m.links.insertChecked u k v
  return ⟨links,m.count+1⟩

def DocRefs.eraseChecked (m : DocRefs) (k : Nat) : Option DocRefs := do
  let links ← m.links.eraseChecked k
  return ⟨links,m.count-1⟩

theorem DocRefs.insertChecked_ok (m : DocRefs) (S : List Nat) (u k v : Nat)
    (hm : m.OK S) {out : DocRefs} (he : m.insertChecked u k v = some out) :
    ∃ P Q, S = P ++ u::v::Q ∧ k ∉ S ∧ out.OK (P ++ u::k::v::Q) := by
  unfold DocRefs.insertChecked at he
  cases hlinks : m.links.insertChecked u k v with
  | none => simp [hlinks] at he
  | some links =>
    rw [hlinks] at he
    change some (DocRefs.mk links (m.count+1)) = some out at he
    cases he
    obtain ⟨P,Q,hS,hk,hout,hmodel⟩ := RefLinks.insertChecked_ok m.links S u k v hm.links hm.nd hlinks
    refine ⟨P,Q,hS,hk,hmodel,?_,?_,?_,?_⟩
    · have hnd := Mochi.Lines.SwapProof.nodup_insertAt (m := P.length+1) (hS ▸ hk) (hS ▸ hm.nd)
      simpa only [LP.insertAt_succ_mid] using hnd
    · have hhead := hm.head
      rw [hS] at hhead
      cases P <;> simpa using hhead
    · have hlast := hm.last
      rw [hS] at hlast
      simpa only [List.getLast?_append,List.getLast?_cons,Option.or_some,Option.getD_some] using hlast
    · have hc := hm.count
      rw [hS] at hc
      simp only [List.length_append,List.length_cons] at hc ⊢
      omega

theorem DocRefs.eraseChecked_ok (m : DocRefs) (S : List Nat) (k : Nat)
    (hm : m.OK S) {out : DocRefs} (he : m.eraseChecked k = some out) :
    ∃ P Q u v, S = P ++ u::k::v::Q ∧ out.OK (P ++ u::v::Q) := by
  unfold DocRefs.eraseChecked at he
  cases hlinks : m.links.eraseChecked k with
  | none => simp [hlinks] at he
  | some links =>
    rw [hlinks] at he
    change some (DocRefs.mk links (m.count-1)) = some out at he
    cases he
    obtain ⟨P,Q,u,v,hS,hout,hmodel⟩ := RefLinks.eraseChecked_ok m.links S k hm.links hm.nd hlinks
    refine ⟨P,Q,u,v,hS,hmodel,?_,?_,?_,?_⟩
    · apply List.Nodup.sublist _ hm.nd
      rw [hS]
      exact (List.Sublist.refl P).append (List.Sublist.cons_cons u (List.Sublist.cons _ (List.Sublist.refl _)))
    · have hhead := hm.head
      rw [hS] at hhead
      cases P <;> simpa using hhead
    · have hlast := hm.last
      rw [hS] at hlast
      simpa only [List.getLast?_append,List.getLast?_cons,Option.or_some,Option.getD_some] using hlast
    · have hc := hm.count
      rw [hS] at hc
      simp only [List.length_append,List.length_cons] at hc ⊢
      omega




theorem DocRefs.OK.document {m : DocRefs} {S : List Nat} (h : m.OK S) :
    ∃ D, D.Nodup ∧ S = docKeys D ∧ m.count = D.length := by
  cases S with
  | nil => cases h.head
  | cons a S =>
    have ha : a = 0 := Option.some.inj h.head
    subst a
    cases S with
    | nil => have ht : (0 : Nat) = 1 := Option.some.inj h.last; omega
    | cons b S =>
      have ht : (b::S).getLast? = some 1 := by simpa only [List.getLast?_cons_cons] using h.last
      obtain ⟨T,hT⟩ := List.getLast?_eq_some_iff.1 ht
      have he : 0::b::S = 0::(T ++ [1]) := congrArg (List.cons 0) hT
      have hn : (0::(T ++ [1])).Nodup := he ▸ h.nd
      have hlow : ∀ k ∈ T, 2 ≤ k := by
        intro k hk
        have h0 : k ≠ 0 := fun he => (List.nodup_cons.1 hn).1 (by simp [←he,hk])
        have h1 : k ≠ 1 := fun he =>
          (List.nodup_append.1 (List.nodup_cons.1 hn).2).2.2 k hk 1 (by simp) he
        omega
      let D := T.map (·-2)
      have hmap : D.map (·+2) = T := by
        simp only [D,List.map_map]
        calc
          _ = T.map id := by
            apply List.map_congr_left
            intro k hk
            dsimp only [Function.comp_def,id_eq]
            have := hlow k hk
            omega
          _ = T := List.map_id T
      have hD : D.Nodup := by
        apply List.pairwise_map.2
        apply (List.nodup_append.1 (List.nodup_cons.1 hn).2).1.imp_of_mem
        intro a b ha hb hab he
        apply hab
        have := hlow a ha
        have := hlow b hb
        omega
      refine ⟨D,hD,?_,?_⟩
      · rw [he,docKeys,hmap]
        rfl
      · have hc := h.count
        rw [he] at hc
        simp only [List.length_cons,List.length_append,List.length_singleton,List.length_nil] at hc
        simp only [D,List.length_map]
        omega

def DocRefs.read (m : DocRefs) : List Nat := m.links.read m.count

theorem DocRefs.read_ok {m : DocRefs} {S : List Nat} (h : m.OK S) :
    ∃ D, D.Nodup ∧ S = docKeys D ∧ m.read = D := by
  obtain ⟨D,hn,hS,hc⟩ := h.document
  refine ⟨D,hn,hS,?_⟩
  unfold DocRefs.read
  rw [hc]
  exact m.links.read_ok D hn (hS ▸ h.links)

def keyAnchor (k : Nat) : Anchor := if k = 0 then .start else if k = 1 then .stop else .atom (k-2)

theorem keyAnchor_aKey (a : Anchor) : keyAnchor (aKey a) = a := by
  cases a <;> simp [keyAnchor,aKey]

theorem docKeys_anchors (D : List Nat) : (docKeys D).map keyAnchor = Mochi.Lines.full D := by
  simp only [docKeys,List.map_append,List.map_cons,List.map_nil,List.map_map,Mochi.Lines.full]
  have h : (fun x => keyAnchor (x+2)) = Anchor.atom := by
    funext x
    exact keyAnchor_aKey (.atom x)
  simp only [Function.comp_def] at *
  rw [h]
  rfl

theorem docKeys_mem (D : List Nat) (x : Nat) : x+2 ∈ docKeys D ↔ x ∈ D := by
  simp [docKeys]

theorem DocRefs.insertChecked_nodes {m out : DocRefs} {u k v : Nat}
    (he : m.insertChecked u k v = some out) (x : Nat) :
    out.links.nodes.contains x = (k == x || m.links.nodes.contains x) := by
  unfold DocRefs.insertChecked at he
  cases hl : m.links.insertChecked u k v with
  | none => simp [hl] at he
  | some links =>
    rw [hl] at he
    change some (DocRefs.mk links (m.count+1)) = some out at he
    cases he
    unfold RefLinks.insertChecked at hl
    split at hl
    · cases hl
      exact pPresent_insert m.links.nodes k x
    · cases hl

theorem DocRefs.eraseChecked_nodes {m out : DocRefs} {k : Nat}
    (he : m.eraseChecked k = some out) (x : Nat) :
    out.links.nodes.contains x = (m.links.nodes.contains x && !(k == x)) := by
  unfold DocRefs.eraseChecked at he
  cases hl : m.links.eraseChecked k with
  | none => simp [hl] at he
  | some links =>
    rw [hl] at he
    change some (DocRefs.mk links (m.count-1)) = some out at he
    cases he
    unfold RefLinks.eraseChecked at hl
    split at hl
    · split at hl
      · cases hl
        apply Bool.eq_iff_iff.2
        simp only [RefLinks.erase,Std.TreeSet.contains_erase,Bool.and_eq_true,bne_iff_ne,
          Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,Std.compare_eq_iff_eq]
        exact And.comm
      · cases hl
    · cases hl

end Mochi.Impl.Fast.FL
