import Mochi.Impl.Fast.DocLinks
import Mochi.Impl.Fast.Proof.LinesFlat
import Mochi.Impl.Fast.LinesRefine

/-! Certificates connecting a positive batch flatten to a live reference chain. The candidate order and graph witnesses occur only in propositions and are erased; the runtime editor needs just DocLinks. -/

namespace Mochi.Impl.Fast.FL
open Mochi.Lines

def pathBetween (s : FL) (M : List Nat) (a b : Nat) : Bool :=
  (s.incoming b).any fun e =>
    (M.foldl (fun r y => reachStep s y r)
      (({} : Std.HashSet Nat).insert (aKey (.atom a)))).contains (aKey e.1)

theorem reachList_grows (s : FL) (M : List Nat) (r : Std.HashSet Nat) :
    ReachIncl r (M.foldl (fun r y => reachStep s y r) r) :=
  reachList_sublist s (List.nil_sublist M) r

theorem pathBetween_direct (s : FL) (M : List Nat) (a b : Nat) (e : FEdge)
    (he : e ∈ s.incoming b) (ha : e.1 = .atom a) : pathBetween s M a b = true := by
  apply List.any_eq_true.2
  refine ⟨e,he,?_⟩
  apply reachList_grows s M (({} : Std.HashSet Nat).insert (aKey (.atom a)))
  simp [ha]

theorem pathBetween_expand (s t : FL) (M N : List Nat) (a b : Nat)
    (hi : IncIncl s t) (hs : M.Sublist N) (hp : pathBetween s M a b = true) :
    pathBetween t N a b = true := by
  obtain ⟨e,he,hp⟩ := List.any_eq_true.1 hp
  apply List.any_eq_true.2
  refine ⟨e,hi b e he,?_⟩
  apply reachList_sublist t hs _
  exact reachList_expand s t M _ _ hi (fun _ h => h) _ hp

theorem pathBetween_trans (s : FL) (M N : List Nat) (a b c : Nat)
    (hab : pathBetween s M a b = true) (hbc : pathBetween s N b c = true) :
    pathBetween s (M ++ b::N) a c = true := by
  let r := M.foldl (fun r y => reachStep s y r)
    (({} : Std.HashSet Nat).insert (aKey (.atom a)))
  have hb : reachStep s b r = r.insert (aKey (.atom b)) := by
    unfold reachStep
    exact if_pos hab
  have incl : ReachIncl (({} : Std.HashSet Nat).insert (aKey (.atom b)))
      (r.insert (aKey (.atom b))) := by
    intro x hx
    simp only [Std.HashSet.contains_insert,Std.HashSet.contains_empty,Bool.or_false] at hx
    simp only [Std.HashSet.contains_insert,Bool.or_eq_true]
    exact Or.inl hx
  obtain ⟨e,he,hbc⟩ := List.any_eq_true.1 hbc
  apply List.any_eq_true.2
  refine ⟨e,he,?_⟩
  change ((M ++ b::N).foldl (fun r y => reachStep s y r)
    (({} : Std.HashSet Nat).insert (aKey (.atom a)))).contains (aKey e.1) = true
  rw [List.foldl_append,List.foldl_cons]
  change (N.foldl (fun r y => reachStep s y r) (reachStep s b r)).contains (aKey e.1) = true
  rw [hb]
  exact reachList_mono s N _ _ incl _ hbc

/-- Match two distinguished endpoints without assuming unique elements. -/
theorem between_sublist_expand (a b : Nat) (M T : List Nat)
    (hs : (a::M ++ [b]).Sublist T) :
    ∃ P N Q, T = P ++ a::N ++ b::Q ∧ M.Sublist N := by
  obtain ⟨A,B,hT,ha,hrest⟩ := List.cons_sublist_iff.1 hs
  obtain ⟨A1,A2,hA⟩ := List.append_of_mem ha
  obtain ⟨B1,B2,hB,hm,hb⟩ := List.append_sublist_iff.1 hrest
  have hb : b ∈ B2 := List.singleton_sublist.1 hb
  obtain ⟨C,Q,hC⟩ := List.append_of_mem hb
  refine ⟨A1,A2 ++ B1 ++ C,Q,?_,?_⟩
  · rw [hT,hA,hB,hC]
    simp [List.append_assoc]
  · exact (List.sublist_append_of_sublist_right hm).trans
      (List.sublist_append_left (A2 ++ B1) C)

def OrderedReach (s : FL) (L : List Nat) (a b : Nat) : Prop :=
  ∃ P M Q, L = P ++ a::M ++ b::Q ∧ pathBetween s M a b = true

theorem OrderedReach.expand {s t : FL} {L K : List Nat} {a b : Nat}
    (h : OrderedReach s L a b) (hi : IncIncl s t) (hl : L.Sublist K) :
    OrderedReach t K a b := by
  obtain ⟨P,M,Q,hL,hp⟩ := h
  have hs : (a::M ++ [b]).Sublist L := by
    rw [hL]
    have ht := List.sublist_append_left (a::M ++ [b]) Q
    have hx : (a::M ++ [b]).Sublist (P ++ ((a::M ++ [b]) ++ Q)) :=
      List.sublist_append_of_sublist_right ht
    simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using hx
  obtain ⟨A,N,B,hK,hM⟩ := between_sublist_expand a b M K (hs.trans hl)
  exact ⟨A,N,B,hK,pathBetween_expand s t M N a b hi hM hp⟩


theorem segmentLoop_list (s : FL) (L M P Q : List Nat) (r : Std.HashSet Nat)
    (hL : L = P ++ M ++ Q) :
    segLoop s L.toArray M.length P.length r = M.foldl (fun r y => reachStep s y r) r := by
  induction M generalizing P r with
  | nil => rfl
  | cons y M ih =>
    have hy : L.toArray[P.length]! = y := by
      rw [List.getElem!_toArray,hL]
      simp [List.getElem!_eq_getElem?_getD]
    simp only [List.length_cons,segLoop,List.foldl_cons,hy]
    have h := ih (P ++ [y]) (reachStep s y r) (by rw [hL]; simp [List.append_assoc])
    simpa [List.length_append,reachStep] using h

theorem segReachF_between (s : FL) (P M Q : List Nat) (a b : Nat) :
    segReachF s (P ++ a::M ++ b::Q).toArray (P.length+1) (P.length+M.length+2) =
      pathBetween s M a b := by
  let L := P ++ a::M ++ b::Q
  have ha : L.toArray[(P.length+1)-1]! = a := by
    simp [L,List.getElem!_toArray,List.getElem!_eq_getElem?_getD]
  have hb : L.toArray[(P.length+M.length+2)-1]! = b := by
    have he : P.length + M.length + 2 - 1 = (P ++ a::M).length := by simp; omega
    rw [he]
    simp [L,List.getElem!_toArray,List.getElem!_eq_getElem?_getD]
  change segReachF s L.toArray _ _ = _
  unfold segReachF
  rw [ha,hb]
  have hl : P.length + M.length + 2 - 1 - (P.length+1) = M.length := by omega
  rw [hl]
  have he := segmentLoop_list s L M (P ++ [a]) (b::Q) (({} : Std.HashSet Nat).insert (aKey (.atom a))) (by simp [L,List.append_assoc])
  simp only [List.length_append,List.length_singleton] at he
  rw [he]
  rfl

theorem segment_idxOf_mid (P Q : List Nat) (a : Nat) (ha : a ∉ P) :
    (P ++ a::Q).idxOf a = P.length := by
  induction P with
  | nil => simp
  | cons y P ih =>
    have hya : y ≠ a := fun he => ha (by simp [he])
    have hp : a ∉ P := fun he => ha (List.mem_cons_of_mem _ he)
    simp [List.idxOf_cons,hya,ih hp]

theorem OrderedReach.seg {s : FL} {L : List Nat} {a b : Nat}
    (h : OrderedReach s L a b) (hn : L.Nodup) :
    L.idxOf a < L.idxOf b ∧ segReachF s L.toArray (L.idxOf a+1) (L.idxOf b+1) = true := by
  obtain ⟨P,M,Q,hL,hp⟩ := h
  subst L
  have hnA : (P ++ a::(M ++ b::Q)).Nodup := by
    simpa only [List.append_assoc,List.cons_append] using hn
  have ha : a ∉ P := fun he => (List.nodup_append.1 hnA).2.2 a he a (by simp) rfl
  have hn' : ((P ++ a::M) ++ b::Q).Nodup := by simpa [List.append_assoc] using hn
  have hb : b ∉ P ++ a::M := fun he => (List.nodup_append.1 hn').2.2 b he b (by simp) rfl
  have hia : (P ++ a::M ++ b::Q).idxOf a = P.length := by
    simpa [List.append_assoc] using segment_idxOf_mid P (M ++ b::Q) a ha
  have hib : (P ++ a::M ++ b::Q).idxOf b = P.length+M.length+1 := by
    simpa [List.length_append,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      segment_idxOf_mid (P ++ a::M) Q b hb
  rw [hia,hib]
  constructor
  · omega
  · simpa [Nat.add_assoc] using (segReachF_between s P M Q a b).trans hp


theorem segment_prefix_unique (L P Q R T : List Nat) (a : Nat) (hn : L.Nodup)
    (hP : L = P ++ a::Q) (hR : L = R ++ a::T) : P = R := by
  have hnP : (P ++ a::Q).Nodup := hP ▸ hn
  have hnR : (R ++ a::T).Nodup := hR ▸ hn
  have haP : a ∉ P := fun he => (List.nodup_append.1 hnP).2.2 a he a (by simp) rfl
  have haR : a ∉ R := fun he => (List.nodup_append.1 hnR).2.2 a he a (by simp) rfl
  have hlen : P.length = R.length := by
    rw [← segment_idxOf_mid P Q a haP, ← hP, hR,segment_idxOf_mid R T a haR]
  calc
    P = L.take P.length := by rw [hP]; simp
    _ = L.take R.length := by rw [hlen]
    _ = R := by rw [hR]; simp

theorem OrderedReach.trans {s : FL} {L : List Nat} {a b c : Nat} (hn : L.Nodup)
    (hab : OrderedReach s L a b) (hbc : OrderedReach s L b c) : OrderedReach s L a c := by
  obtain ⟨P,M,Q,hL,hab⟩ := hab
  obtain ⟨R,N,T,hL2,hbc⟩ := hbc
  have hp := segment_prefix_unique L (P ++ a::M) Q R (N ++ c::T) b hn hL
    (by simpa only [List.append_assoc,List.cons_append] using hL2)
  have hQ : Q = N ++ c::T := by
    have he := hL.symm.trans hL2
    rw [← hp] at he
    have full : ((P ++ a::M) ++ b::Q) = ((P ++ a::M) ++ b::(N ++ c::T)) := by
      simpa only [List.append_assoc,List.cons_append] using he
    have hd := congrArg (fun xs => xs.drop (P ++ a::M).length) full
    have hc : b::Q = b::(N ++ c::T) := by simpa only [List.drop_left] using hd
    exact (List.cons.inj hc).2
  refine ⟨P,M ++ b::N,T,?_,pathBetween_trans s M N a b c hab hbc⟩
  rw [hL,hQ]
  simp only [List.append_assoc,List.cons_append]


theorem pairwise_insert_between {α : Type} (R : α → α → Prop) (P Q : List α) (u k v : α)
    (ht : ∀ a b c, R a b → R b c → R a c) (h : (P ++ u::v::Q).Pairwise R)
    (hu : R u k) (hv : R k v) : (P ++ u::k::v::Q).Pairwise R := by
  have h' : ((P ++ [u]) ++ v::Q).Pairwise R := by
    simpa only [List.append_assoc,List.singleton_append] using h
  have hp := List.pairwise_append.1 h
  have hab := List.pairwise_append.1 h'
  have hleft : ∀ x ∈ P ++ [u], R x k := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ht x u k (hp.2.2 x hx u List.mem_cons_self) hu
    · have he := List.mem_singleton.1 hx
      subst x
      exact hu
  have hright : ∀ y ∈ v::Q, R k y := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hv
    · exact ht k v y hv ((List.pairwise_cons.1 hab.2.1).1 y hy)
  have out : ((P ++ [u]) ++ k::v::Q).Pairwise R := by
    apply List.pairwise_append.2
    refine ⟨hab.1,List.pairwise_cons.2 ⟨hright,hab.2.1⟩,?_⟩
    intro x hx y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hleft x hx
    · exact hab.2.2 x hx y hy
  simpa only [List.append_assoc,List.singleton_append] using out


/-- The sentinels have order requirements but no reachability requirement,
matching the batch chain check, which considers consecutive live atoms only. -/
def RefRel (s : FL) (L : List Nat) (a b : Anchor) : Prop :=
  [a,b].Sublist (Mochi.Lines.full L) ∧
    ∀ x y, a = .atom x → b = .atom y → OrderedReach s L x y

theorem RefRel.trans {s : FL} {L : List Nat} {a b c : Anchor} (hn : L.Nodup)
    (hab : RefRel s L a b) (hbc : RefRel s L b c) : RefRel s L a c := by
  refine ⟨SwapProof.before_trans (SwapProof.full_nodup' hn) hab.1 hbc.1,?_⟩
  intro x z ha hc
  cases b with
  | start => exact (SwapProof.not_before_start hn hab.1).elim
  | stop => exact (SwapProof.not_stop_before hn hbc.1).elim
  | atom y => exact (hab.2 x y ha rfl).trans hn (hbc.2 y z rfl hc)

theorem RefRel.expand {s t : FL} {L K : List Nat} {a b : Anchor}
    (h : RefRel s L a b) (hi : IncIncl s t) (hl : L.Sublist K) : RefRel t K a b := by
  refine ⟨h.1.trans (SwapProof.full_sublist hl),?_⟩
  intro x y ha hb
  exact (h.2 x y ha hb).expand hi hl

theorem RefRel.of_edge {s : FL} {L : List Nat} {a b : Anchor}
    (h : [a,b].Sublist (Mochi.Lines.full L))
    (he : ∀ x y, a = .atom x → b = .atom y → ∃ e ∈ s.incoming y, e.1 = .atom x) :
    RefRel s L a b := by
  refine ⟨h,?_⟩
  intro x y ha hb
  subst a; subst b
  have hs : [x,y].Sublist L := by
    rcases SwapProof.full_before_cases h with hh | hh | ⟨c,d,hc,hd,hcd⟩
    · cases hh
    · cases hh
    · cases hc; cases hd; exact hcd
  obtain ⟨P,M,Q,hL,_⟩ := between_sublist_expand x y [] L hs
  obtain ⟨e,he,hs⟩ := he x y rfl rfl
  exact ⟨P,M,Q,hL,pathBetween_direct s M x y e he hs⟩


theorem segment_withRank_index : ∀ {L : List Nat} {i : Nat} {p : Nat × Nat}, L.Nodup →
    p ∈ withRank L i → p.1 ∈ L ∧ p.2 = i + L.idxOf p.1
  | [], _, _, _, h => by simp [withRank] at h
  | y::L, i, p, hn, hp => by
    simp only [withRank,List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · obtain ⟨hm,hr⟩ := segment_withRank_index (List.nodup_cons.1 hn).2 hp
      have hy : y ≠ p.1 := fun he => (List.nodup_cons.1 hn).1 (he ▸ hm)
      refine ⟨List.mem_cons_of_mem _ hm,?_⟩
      rw [hr,List.idxOf_cons]
      simp [hy]; omega

theorem chainF_of_refRel (s : FL) (L : List Nat) (hn : L.Nodup)
    (h : (Mochi.Lines.full ((liveOf s L.toArray).toList.map Prod.fst)).Pairwise (RefRel s L)) :
    chainF s L.toArray (liveOf s L.toArray) = true := by
  let live := (liveOf s L.toArray).toList
  have hs : ((live.map Prod.fst).map Anchor.atom).Sublist (Mochi.Lines.full (live.map Prod.fst)) := by
    unfold Mochi.Lines.full
    exact (List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)
  have ha := h.sublist hs
  have hp : live.Pairwise (fun p q => OrderedReach s L p.1 q.1) :=
    (List.pairwise_map.1 (List.pairwise_map.1 ha)).imp (fun hh => hh.2 _ _ rfl rfl)
  have pos (p : Nat × Nat) (hp : p ∈ live) : p.2 = L.idxOf p.1+1 := by
    simp only [live,liveOf,List.toList_toArray,List.toList_toArray] at hp
    have h' := segment_withRank_index hn (List.mem_filter.1 hp).1
    simpa only [Nat.add_comm] using h'.2
  have hr : live.Pairwise (fun p q => segReachF s L.toArray p.2 q.2 = true) := by
    apply hp.imp_of_mem
    intro p q hp hq hreach
    rw [pos p hp,pos q hq]
    exact (hreach.seg hn).2
  rw [chainF_ranks]
  exact chainRanks_of_pairwise s L.toArray _ (List.pairwise_map.2 hr)



theorem before_of_idx {α : Type} [DecidableEq α] (L : List α) (a b : α)
    (ha : a ∈ L) (hb : b ∈ L) (hlt : L.idxOf a < L.idxOf b) : [a,b].Sublist L := by
  induction L with
  | nil => cases ha
  | cons c L ih =>
    by_cases hac : a = c
    · subst c
      have hbc : b ≠ a := by intro he; rw [he] at hlt; omega
      exact List.Sublist.cons_cons a (List.singleton_sublist.2 ((List.mem_cons.1 hb).resolve_left hbc))
    · have hbc : b ≠ c := by
        intro he
        subst c
        simp only [List.idxOf_cons_self] at hlt
        omega
      have ha' := (List.mem_cons.1 ha).resolve_left hac
      have hb' := (List.mem_cons.1 hb).resolve_left hbc
      have hi : L.idxOf a < L.idxOf b := by
        simpa only [List.idxOf_cons,beq_eq_false_iff_ne.2 (Ne.symm hac),
          beq_eq_false_iff_ne.2 (Ne.symm hbc),Bool.false_eq_true,ite_false,Nat.add_lt_add_iff_right] using hlt
      exact List.Sublist.cons c (ih ha' hb' hi)

theorem OrderedReach.of_seg {s : FL} {L : List Nat} {a b : Nat} (hn : L.Nodup)
    (ha : a ∈ L) (hb : b ∈ L) (hab : L.idxOf a < L.idxOf b)
    (hseg : segReachF s L.toArray (L.idxOf a+1) (L.idxOf b+1) = true) : OrderedReach s L a b := by
  obtain ⟨P,M,Q,hL,_⟩ := between_sublist_expand a b [] L (before_of_idx L a b ha hb hab)
  subst L
  have hnA : (P ++ a::(M ++ b::Q)).Nodup := by
    simpa only [List.append_assoc,List.cons_append] using hn
  have haP : a ∉ P := fun he => (List.nodup_append.1 hnA).2.2 a he a (by simp) rfl
  have hnB : ((P ++ a::M) ++ b::Q).Nodup := by simpa [List.append_assoc] using hn
  have hbP : b ∉ P ++ a::M := fun he => (List.nodup_append.1 hnB).2.2 b he b (by simp) rfl
  have hia : (P ++ a::M ++ b::Q).idxOf a = P.length := by
    simpa [List.append_assoc] using segment_idxOf_mid P (M ++ b::Q) a haP
  have hib : (P ++ a::M ++ b::Q).idxOf b = P.length+M.length+1 := by
    simpa [List.length_append,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      segment_idxOf_mid (P ++ a::M) Q b hbP
  rw [hia,hib] at hseg
  refine ⟨P,M,Q,rfl,?_⟩
  rw [← segReachF_between s P M Q a b]
  simpa [Nat.add_assoc] using hseg




theorem chainF_refRel (s : FL) (L : List Nat) (hn : L.Nodup)
    (hc : chainF s L.toArray (liveOf s L.toArray) = true) :
    (Mochi.Lines.full (L.filter (alive s))).Pairwise (RefRel s L) := by
  let live := liveOf s L.toArray
  have hranks := chainRanks_pairwise s L.toArray (live.toList.map Prod.snd)
    (liveRanks_sorted s L.toArray) ((chainF_ranks s L.toArray live).symm.trans hc)
  have hpairs : live.toList.Pairwise (fun p q => OrderedReach s L p.1 q.1) := by
    have hs := List.pairwise_map.1 hranks
    have hsorted := List.pairwise_map.1 (liveRanks_sorted s L.toArray)
    apply (hs.and hsorted).imp_of_mem
    intro p q hp hq hh
    have hp0 : p ∈ withRank L 1 := by
      exact (List.mem_filter.1 (show p ∈ (withRank L 1).filter (fun p => alive s p.1) by
        simpa only [live,liveOf,List.toList_toArray] using hp)).1
    have hq0 : q ∈ withRank L 1 := by
      exact (List.mem_filter.1 (show q ∈ (withRank L 1).filter (fun p => alive s p.1) by
        simpa only [live,liveOf,List.toList_toArray] using hq)).1
    have hpi := segment_withRank_index hn hp0
    have hqi := segment_withRank_index hn hq0
    apply OrderedReach.of_seg hn hpi.1 hqi.1 (by omega)
    simpa only [hpi.2,hqi.2,Nat.add_comm] using hh.1
  have hpids : (L.filter (alive s)).Pairwise (OrderedReach s L) := by
    have h := List.pairwise_map.2 hpairs
    simpa only [live,liveOf,Array.toList_map,List.toList_toArray,LP.withRank_fst] using h
  apply List.pairwise_iff_forall_sublist.2
  intro a b hab
  refine ⟨hab.trans (SwapProof.full_sublist List.filter_sublist),?_⟩
  intro x y ha hb
  subst a; subst b
  rcases SwapProof.full_before_cases hab with hx | hx | ⟨u,v,hu,hv,huv⟩
  · cases hx
  · cases hx
  · cases hu; cases hv
    exact List.pairwise_iff_forall_sublist.1 hpids huv

theorem IncIncl.refl (s : FL) : IncIncl s s := fun _ _ h => h

theorem IncIncl.trans {s t u : FL} (h : IncIncl s t) (g : IncIncl t u) : IncIncl s u :=
  fun y e he => g y e (h y e he)

theorem addEdge_incIncl (s : FL) (e : FEdge) : IncIncl s (s.addEdge e) := by
  intro y old he
  unfold incoming addEdge
  cases ht : e.2.1 with
  | start => exact he
  | stop => exact he
  | atom x =>
    rw [tree_getD_insert]
    split
    · next hx => subst x; exact List.mem_cons_of_mem e he
    · exact he

theorem killIns_inc_delta (E : Env) (o : COp) (s : FL) (e : FEdge) :
    (killIns E o s e).inc = s.inc := by
  unfold killIns
  split
  · split <;> rfl
  · rfl

 theorem step_incIncl (E : Env) (o : COp) (s : FL) : IncIncl s (step E o s) := by
  cases hr : o.raw with
  | del x => intro y e he; simpa only [step,hr,incoming] using he
  | ins u v =>
    let base : FL := {s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id, verts := s.verts.insert o.id}
    let e1 : FEdge := (u,.atom o.id,o.id,false)
    let e2 : FEdge := (.atom o.id,v,o.id,true)
    have hb : IncIncl s base := fun _ _ h => h
    have ha := (hb.trans (addEdge_incIncl base e1)).trans (addEdge_incIncl (base.addEdge e1) e2)
    intro y e he
    change e ∈ (step E o s).incoming y
    simp only [step,hr,incoming,killIns_inc_delta]
    exact ha y e he

structure GraphRanked (s : FL) (L : List Nat) : Prop where
  nd : L.Nodup
  edges : ∀ e ∈ s.edgesRev, [e.1,e.2.1].Sublist (Mochi.Lines.full L)
  verts : ∀ x, s.verts.contains x = true → x ∈ L

theorem GraphRanked.parts {s : FL} {L : List Nat} (h : GraphRanked s L) :
    rankParts s.verts s.edgesRev (some L.toArray) = true := by
  simp only [rankParts,List.toList_toArray,List.size_toArray,LP.rank_size h.nd,
    beq_self_eq_true,Bool.true_and,Bool.and_eq_true,List.all_eq_true]
  constructor
  · intro e he
    have hed := h.edges e he
    have hm := SwapProof.before_mem hed
    have hi := Sound.idxOf_lt_of_sublist (SwapProof.full_nodup' h.nd) hed
    rw [LP.rank_pred h.nd]
    change ((Mochi.Lines.full L).contains e.1 && (Mochi.Lines.full L).contains e.2.1 &&
      decide ((Mochi.Lines.full L).idxOf e.1 < (Mochi.Lines.full L).idxOf e.2.1)) = true
    simp only [List.contains_iff_mem.mpr hm.1,
      List.contains_iff_mem.mpr hm.2, decide_eq_true hi, Bool.and_self]
  · intro x hx
    rw [LP.rank_contains h.nd]
    apply List.contains_iff_mem.2
    apply h.verts x
    simpa only [Std.TreeSet.mem_toList,Std.TreeSet.mem_iff_contains] using hx

theorem flattenOfCertificate (E : Env) (s : FL) (L : List Nat)
    (h : GraphRanked s L) (ho : order E s = some L.toArray) (hz : zombie s = false)
    (hc : (Mochi.Lines.full ((liveOf s L.toArray).toList.map Prod.fst)).Pairwise (RefRel s L)) :
    flatten E s = some ((liveOf s L.toArray).map Prod.fst).toList := by
  have hr := h.parts
  have hc := chainF_of_refRel s L h.nd hc
  simp only [rankParts,List.toList_toArray,List.size_toArray] at hr
  simp only [flatten,hz,Bool.false_eq_true,↓reduceIte,ho,List.toList_toArray,List.size_toArray]
  change (if (rankedOK s (rankList L 1 {}) L.length && _) && _ then _ else _) = _
  unfold rankedOK
  rw [hr,hc]
  rfl

theorem killIns_edges_cert (E : Env) (o : COp) (s : FL) (e : FEdge) :
    (killIns E o s e).edgesRev = s.edgesRev := by
  unfold killIns
  split
  · split <;> rfl
  · rfl

theorem killIns_verts_cert (E : Env) (o : COp) (s : FL) (e : FEdge) :
    (killIns E o s e).verts = s.verts := by
  unfold killIns
  split
  · split <;> rfl
  · rfl

theorem addEdge_edges_cert (s : FL) (e : FEdge) : (s.addEdge e).edgesRev = e::s.edgesRev := by
  unfold addEdge
  split <;> rfl

theorem addEdge_verts_cert (s : FL) (e : FEdge) : (s.addEdge e).verts = s.verts := by
  unfold addEdge
  split <;> rfl

theorem GraphRanked.del_step {s : FL} {L : List Nat} (h : GraphRanked s L)
    (E : Env) (o : COp) (x : Nat) (hr : o.raw = .del x) : GraphRanked (step E o s) L := by
  exact ⟨h.nd,by simpa only [step,hr] using h.edges,by simpa only [step,hr] using h.verts⟩

theorem GraphRanked.ins_step {s : FL} {L K : List Nat} (h : GraphRanked s L)
    (E : Env) (o : COp) (u v : Anchor) (hr : o.raw = .ins u v)
    (hn : K.Nodup) (hl : L.Sublist K) (hid : o.id ∈ K)
    (hu : [u,.atom o.id].Sublist (Mochi.Lines.full K))
    (hv : [.atom o.id,v].Sublist (Mochi.Lines.full K)) : GraphRanked (step E o s) K := by
  refine ⟨hn,?_,?_⟩
  · intro e he
    simp only [step,hr,killIns_edges_cert,addEdge_edges_cert,List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact hv
    · exact hu
    · exact (h.edges e he).trans (SwapProof.full_sublist hl)
  · intro x hx
    simp only [step,hr,killIns_verts_cert,addEdge_verts_cert,pPresent_insert,Bool.or_eq_true,
      beq_iff_eq] at hx
    rcases hx with he | hx
    · exact he ▸ hid
    · exact hl.subset (h.verts x hx)

theorem GraphRanked.of_checks {s : FL} {L : List Nat} (hn : L.Nodup)
    (hr : rankedOK s (rankList L 1 {}) L.length = true)
    (hv : (s.verts.toList.all fun x => (rankList L 1 {}).contains x) = true) : GraphRanked s L := by
  refine ⟨hn,?_,?_⟩
  · intro e he
    have hh : (s.edgesRev.all fun e => rankLt (rankList L 1 {}) L.length e.1 e.2.1) = true := by
      have ht : ((rankList L 1 {}).size == L.length) = true ∧
          (s.edgesRev.all fun e => rankLt (rankList L 1 {}) L.length e.1 e.2.1) = true := by
        simpa only [rankedOK,Bool.and_eq_true] using hr
      exact ht.2
    have hh := List.all_eq_true.1 hh e he
    rw [LP.rank_pred hn] at hh
    have hh : ((Mochi.Lines.full L).contains e.1 = true ∧ (Mochi.Lines.full L).contains e.2.1 = true) ∧
        (Mochi.Lines.full L).idxOf e.1 < (Mochi.Lines.full L).idxOf e.2.1 := by
      simpa only [Mochi.Lines.full,Bool.and_eq_true,decide_eq_true_eq] using hh
    exact before_of_idx _ _ _ (List.contains_iff_mem.1 hh.1.1) (List.contains_iff_mem.1 hh.1.2) hh.2
  · intro x hx
    have hmem : x ∈ s.verts.toList := by simpa only [Std.TreeSet.mem_toList,Std.TreeSet.mem_iff_contains] using hx
    have hh := List.all_eq_true.1 hv x hmem
    rw [LP.rank_contains hn] at hh
    exact List.contains_iff_mem.1 hh

theorem liveOf_ids (s : FL) (L : List Nat) :
    ((liveOf s L.toArray).map Prod.fst).toList = L.filter (alive s) := by
  simp only [liveOf,Array.toList_map,List.toList_toArray,LP.withRank_fst]

structure FlatView (E : Env) (s : FL) (L D : List Nat) : Prop where
  graph : GraphRanked s L
  order : s.ops.foldlM (LP.lstep E) [] = some L
  live : L.filter (alive s) = D
  refs : (Mochi.Lines.full D).Pairwise (RefRel s L)
  zombie : zombie s = false

theorem FlatView.flatten {E : Env} {s : FL} {L D : List Nat} (h : FlatView E s L D) :
    FL.flatten E s = some D := by
  have ho : FL.order E s = some L.toArray := by rw [LP.order_eq,h.order]; rfl
  have hc : (Mochi.Lines.full ((liveOf s L.toArray).toList.map Prod.fst)).Pairwise (RefRel s L) := by
    have hh := h.refs
    rw [←h.live,←liveOf_ids s L] at hh
    simpa only [Array.toList_map] using hh
  rw [flattenOfCertificate E s L h.graph ho h.zombie hc,liveOf_ids,h.live]

theorem FlatView.of_flatten {E : Env} {s : FL} {D : List Nat} (hf : FL.flatten E s = some D) :
    ∃ L, FlatView E s L D := by
  have hz : FL.zombie s = false := by
    cases hz : FL.zombie s with
    | false => rfl
    | true => simp only [FL.flatten,hz,ite_true] at hf; cases hf
  rw [FL.flatten,hz] at hf
  simp only [Bool.false_eq_true,ite_false] at hf
  cases hrun : s.ops.foldlM (LP.lstep E) [] with
  | none => rw [LP.order_eq,hrun] at hf; cases hf
  | some L =>
    rw [LP.order_eq,hrun] at hf
    simp only [Option.map_some,List.toList_toArray,List.size_toArray] at hf
    split at hf
    · next hchecks =>
      have hparts : (rankedOK s (rankList L 1 {}) L.length = true ∧
        (s.verts.toList.all fun x => (rankList L 1 {}).contains x) = true) ∧
        chainF s L.toArray (liveOf s L.toArray) = true := by
        simpa only [Bool.and_eq_true] using hchecks
      have hn : L.Nodup := (LP.fold_sub hrun (by simp)).2
      have he : L.filter (alive s) = D := (liveOf_ids s L).symm.trans (Option.some.inj hf)
      refine ⟨L,GraphRanked.of_checks hn hparts.1.1 hparts.1.2,hrun,he,?_,hz⟩
      rw [←he]
      exact chainF_refRel s L hn hparts.2
    · cases hf

theorem FlatView.mem {E : Env} {s : FL} {L D : List Nat} (h : FlatView E s L D) (x : Nat) :
    x ∈ D ↔ alive s x = true := by
  rw [←h.live,List.mem_filter]
  constructor
  · exact And.right
  · intro hx
    have hv : s.verts.contains x = true ∧ (incoming s x).all (fun e => !deadE s e) = true := by simpa only [alive,Bool.and_eq_true] using hx
    exact ⟨h.graph.verts x hv.1,hx⟩

theorem filter_eq_of_refs {s : FL} {L D : List Nat} (h : GraphRanked s L) (hd : D.Nodup)
    (href : (Mochi.Lines.full D).Pairwise (RefRel s L))
    (hm : ∀ x, x ∈ D ↔ alive s x = true) : L.filter (alive s) = D := by
  have hd0 : D.Pairwise (fun a b => [a,b].Sublist L) := by
    apply List.pairwise_iff_forall_sublist.2
    intro a b hab
    have hfull : [.atom a,.atom b].Sublist (Mochi.Lines.full D) := by
      exact List.Sublist.cons .start (List.sublist_append_of_sublist_left (hab.map Anchor.atom))
    have hh := (List.pairwise_iff_forall_sublist.1 href hfull).1
    rcases SwapProof.full_before_cases hh with hx | hx | ⟨x,y,hx,hy,hxy⟩
    · cases hx
    · cases hx
    · cases hx; cases hy; exact hxy
  have hfiltered : (L.filter (alive s)).Pairwise (fun a b => [a,b].Sublist L) :=
    (List.pairwise_iff_forall_sublist.2 (fun hab => hab)).sublist List.filter_sublist
  have hp : (L.filter (alive s)).Perm D := by
    apply (List.perm_ext_iff_of_nodup (h.nd.sublist List.filter_sublist) hd).2
    intro x
    rw [hm x,List.mem_filter]
    constructor
    · exact And.right
    · intro hx
      have hv : s.verts.contains x = true ∧ (incoming s x).all (fun e => !deadE s e) = true := by simpa only [alive,Bool.and_eq_true] using hx
      exact ⟨h.verts x hv.1,hx⟩
  apply List.Perm.eq_of_pairwise _ hfiltered hd0 hp
  intro a b ha hb hab hba
  have hi := Sound.idxOf_lt_of_sublist h.nd hab
  have hj := Sound.idxOf_lt_of_sublist h.nd hba
  omega

theorem lstep_mem {E : Env} (hE : E.WF) {L K : List Nat} {i : Nat}
    (hs : LP.lstep E L i = some K) {x : Nat} (hx : x ∈ K) : x ∈ L ∨ x = i := by
  unfold LP.lstep at hs
  split at hs
  · cases hs
  · next o ho =>
    split at hs
    · split at hs
      · cases hs
      · split at hs
        · cases hs
        · cases hs
          rcases SwapProof.mem_insertAt.1 hx with hx | hx
          · exact Or.inr (hx.trans (hE i o ho))
          · exact Or.inl hx
    · split at hs
      · cases hs; exact Or.inl hx
      · cases hs

theorem lrun_mem {E : Env} (hE : E.WF) : ∀ (ids L K : List Nat),
    ids.foldlM (LP.lstep E) L = some K → ∀ x ∈ K, x ∈ L ∨ x ∈ ids
  | [], L, K, hs, x, hx => by cases hs; exact Or.inl hx
  | i::ids, L, K, hs, x, hx => by
    rw [List.foldlM_cons] at hs
    cases hstep : LP.lstep E L i with
    | none => rw [hstep] at hs; cases hs
    | some M =>
      rw [hstep] at hs
      rcases lrun_mem hE ids M K hs x hx with hx | hx
      · rcases lstep_mem hE hstep hx with hx | rfl
        · exact Or.inl hx
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ hx)

theorem FlatView.candidate_mem {E : Env} {s : FL} {L D : List Nat} (h : FlatView E s L D)
    (hE : E.WF) {x : Nat} (hx : x ∈ L) : x ∈ s.ops := by
  exact (lrun_mem hE s.ops [] L h.order x hx).resolve_left (by simp)

theorem anchor_idx (L : List Nat) (a : Anchor) (ha : a ∈ Mochi.Lines.full L) :
    (Mochi.Lines.full L).idxOf a = LP.posA L a := by
  cases a with
  | start => simp [Mochi.Lines.full,LP.posA]
  | stop => simp only [Mochi.Lines.full,List.cons_append,List.idxOf_cons,
      show (Anchor.start == Anchor.stop) = false from rfl,Bool.false_eq_true,ite_false,LP.idxOf_stop,LP.posA]
  | atom x =>
    have hx : x ∈ L := by simpa [Mochi.Lines.full] using ha
    simp only [Mochi.Lines.full,List.cons_append,List.idxOf_cons,
      show (Anchor.start == Anchor.atom x) = false from rfl,Bool.false_eq_true,ite_false,LP.idxOf_atoms hx,LP.posA]

theorem anchor_idx? (L : List Nat) (a : Anchor) (ha : a ∈ Mochi.Lines.full L) :
    (Mochi.Lines.full L).idxOf? a = some (LP.posA L a) := by
  cases a with
  | start => simp [Mochi.Lines.full,List.idxOf?_cons,LP.posA]
  | stop => simp only [Mochi.Lines.full,List.cons_append,List.idxOf?_cons,
      show (Anchor.start == Anchor.stop) = false from rfl,Bool.false_eq_true,ite_false,
      LP.idxOf?_stop,Option.map_some,LP.posA]
  | atom x =>
    have hx : x ∈ L := by simpa [Mochi.Lines.full] using ha
    simp only [Mochi.Lines.full,List.cons_append,List.idxOf?_cons,
      show (Anchor.start == Anchor.atom x) = false from rfl,Bool.false_eq_true,ite_false,
      LP.idxOf?_atoms,hx,ite_true,Option.map_some,LP.posA]

theorem insert_candidate_bounds {L : List Nat} (hn : L.Nodup) {u v : Anchor}
    (h : [u,v].Sublist (Mochi.Lines.full L)) (id : Nat) :
    LP.okU L u = true ∧ LP.okV L v = true ∧
      [u,.atom id].Sublist (Mochi.Lines.full (insertAt id (LP.posA L u) L)) ∧
      [.atom id,v].Sublist (Mochi.Lines.full (insertAt id (LP.posA L u) L)) := by
  have hm := SwapProof.before_mem h
  have hlt : LP.posA L u < LP.posA L v := by
    rw [←anchor_idx L u hm.1,←anchor_idx L v hm.2]
    exact Sound.idxOf_lt_of_sublist (SwapProof.full_nodup' hn) h
  have hu : LP.okU L u = true := by
    cases u with
    | start => rfl
    | stop => exact (SwapProof.not_stop_before hn h).elim
    | atom x => simpa [LP.okU,Mochi.Lines.full] using hm.1
  have hv : LP.okV L v = true := by
    cases v with
    | stop => rfl
    | start => exact (SwapProof.not_before_start hn h).elim
    | atom x => simpa [LP.okV,Mochi.Lines.full] using hm.2
  exact ⟨hu,hv,SwapProof.ins_before (anchor_idx? L u hm.1) (anchor_idx? L v hm.2) (Nat.le_refl _) hlt⟩

end Mochi.Impl.Fast.FL
