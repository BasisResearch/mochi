import Mochi.Impl.Fast.LinesReach
import Mochi.Impl.Fast.LinesRankCache

/-! A positive chain certificate is hereditary under thinning a rank-sorted
live list. Exact candidate/incoming checks and a linear sublist check admit a
reuse; misses retain the batch reader. The whole prior cache result is preserved.
-/
namespace Mochi.Impl.Fast.FL
open Mochi.Lines

def sameOrdArray (a b : Array Nat) : Bool :=
  @decide (a = b) (withPtrEqDecEq a b fun _ => inferInstance)

theorem sameOrdArray_true (a b : Array Nat) : sameOrdArray a b = true ↔ a = b := by
  simp only [sameOrdArray, decide_eq_true_eq]

structure ChainMemo where
  inc : NMap (List FEdge)
  ord : Array Nat
  live : Array (Nat × Nat)
  good : Bool

def ChainMemo.core (m : ChainMemo) : FL := {inc := m.inc}

structure ChainMemo.OK (m : ChainMemo) : Prop where
  good : m.good = chainF m.core m.ord m.live
  sorted : (m.live.toList.map Prod.snd).Pairwise (· < ·)

def ChainMemoOK (old : Option ChainMemo) : Prop := ∀ m, old = some m → m.OK

def chainFresh (s : FL) (ord : Array Nat) (live : Array (Nat × Nat)) : ChainMemo :=
  ⟨s.inc, ord, live, chainF s ord live⟩

theorem chainFresh_ok (s : FL) (ord : Array Nat) (live : Array (Nat × Nat))
    (hl : (live.toList.map Prod.snd).Pairwise (· < ·)) : (chainFresh s ord live).OK :=
  ⟨chainF_inc s _ ord live rfl, hl⟩

def chainPick (s : FL) (ord : Array Nat) (live : Array (Nat × Nat))
    (old : Option ChainMemo) : ChainMemo :=
  match old with
  | none => chainFresh s ord live
  | some m =>
    if sameOrdArray m.ord ord && sharedMapEq m.inc s.inc && m.good &&
        ranksSub (live.toList.map Prod.snd) (m.live.toList.map Prod.snd)
    then {m with live := live} else chainFresh s ord live

theorem chainPick_ok (s : FL) (ord : Array Nat) (live : Array (Nat × Nat))
    (old : Option ChainMemo) (ho : ChainMemoOK old)
    (hl : (live.toList.map Prod.snd).Pairwise (· < ·)) : (chainPick s ord live old).OK := by
  cases old with
  | none => exact chainFresh_ok s ord live hl
  | some m =>
    simp only [chainPick]
    split
    · next hg =>
      obtain ⟨⟨⟨_,_⟩,hg⟩,hs⟩ := (by simpa only [Bool.and_eq_true] using hg)
      have h := ho m rfl
      have hs := (ranksSub_true _ _).1 hs
      have hc := chainF_thin m.core m.ord m.live live hs h.sorted (h.good.symm.trans hg)
      exact ⟨hg.trans hc.symm, hl⟩
    · exact chainFresh_ok s ord live hl

theorem chainPick_fields (s : FL) (ord : Array Nat) (live : Array (Nat × Nat))
    (old : Option ChainMemo) :
    (chainPick s ord live old).ord = ord ∧ (chainPick s ord live old).inc = s.inc ∧
      (chainPick s ord live old).live = live := by
  cases old with
  | none => exact ⟨rfl,rfl,rfl⟩
  | some m =>
    simp only [chainPick]
    split
    · next hg =>
      obtain ⟨⟨⟨ha,hi⟩,_⟩,_⟩ := (by simpa only [Bool.and_eq_true] using hg)
      exact ⟨(sameOrdArray_true _ _).1 ha,(sharedMapEq_true _ _).1 hi,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩

theorem chainPick_eq (s : FL) (ord : Array Nat) (live : Array (Nat × Nat))
    (old : Option ChainMemo) (ho : ChainMemoOK old)
    (hl : (live.toList.map Prod.snd).Pairwise (· < ·)) :
    (chainPick s ord live old).good = chainF s ord live := by
  have hm := chainPick_ok s ord live old ho hl
  obtain ⟨hor,hi,hli⟩ := chainPick_fields s ord live old
  rw [hm.good, hor, hli]
  exact chainF_inc _ s ord live hi

def liveForChain (s : FL) (ord : Array Nat) (graph : Option GraphMemo) : Array (Nat × Nat) :=
  match graph with
  | none => liveOf s ord
  | some g => classLive g.classes ord

theorem liveForChain_eq (s : FL) (ord : Array Nat) (graph : Option GraphMemo)
    (hg : ∀ g, graph = some g → g.classes.OK s) : liveForChain s ord graph = liveOf s ord := by
  cases graph with
  | none => rfl
  | some g => exact classLive_eq (hg g rfl) ord

def cleanRankChain (s : FL) (r : RankMemo) (graph : Option GraphMemo)
    (old : Option ChainMemo) : Bool × Option ChainMemo :=
  match r.ord with
  | none => (false,none)
  | some ord =>
    if r.good then
      let next := chainPick s ord (liveForChain s ord graph) old
      (next.good,some next)
    else (false,none)

theorem cleanRankChain_eq (s : FL) (r : RankMemo) (graph : Option GraphMemo)
    (hg : ∀ g, graph = some g → g.classes.OK s) (old : Option ChainMemo) (ho : ChainMemoOK old) :
    (cleanRankChain s r graph old).1 =
      (match r.ord with | none => false | some ord => r.good && chainF s ord (liveOf s ord)) := by
  unfold cleanRankChain
  cases hor : r.ord with
  | none => rfl
  | some ord =>
    dsimp only
    split
    · next hgood =>
      rw [liveForChain_eq s ord graph hg, chainPick_eq s ord _ old ho (liveRanks_sorted s ord)]
      simp [hgood]
    · next hgood => simp [hgood]

theorem cleanRankChain_ok (s : FL) (r : RankMemo) (graph : Option GraphMemo)
    (hg : ∀ g, graph = some g → g.classes.OK s) (old : Option ChainMemo) (ho : ChainMemoOK old) :
    ChainMemoOK (cleanRankChain s r graph old).2 := by
  intro m hm
  unfold cleanRankChain at hm
  split at hm
  · cases hm
  · split at hm
    · cases hm
      apply chainPick_ok s _ _ old ho
      rw [liveForChain_eq s _ graph hg]
      exact liveRanks_sorted s _
    · cases hm

def cleanCachedChains (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (ranks : Option RankMemo) (chains : Option ChainMemo) :
    ((Bool × Option OrdMemo × Option GraphMemo) × Option RankMemo) × Option ChainMemo :=
  let ord := ordCached E s.opsRev order
  let out := graphCached E s graph
  let dead := match out with | none => zombie s | some g => classZombie g.classes
  if dead then (((false,ord.2,out),none),none) else
  let rank := rankRead ord.1 s ranks
  let result := cleanRankChain s rank out chains
  (((result.1,ord.2,out),some rank),result.2)

theorem graphClasses_current (E : Env) (s : FL) (graph : Option GraphMemo) (hg : GraphMemoOK graph) :
    ∀ g, graphCached E s graph = some g → g.classes.OK s := by
  intro g h
  have good := graphCached_ok E s graph hg g h
  change g.classes.OK g.snap at good
  rw [graphCached_snap E s graph h] at good
  exact good

theorem cleanCachedChains_eq (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (hg : GraphMemoOK graph)
    (ranks : Option RankMemo) (chains : Option ChainMemo) (hc : ChainMemoOK chains) :
    (cleanCachedChains E s order graph ranks chains).1 = cleanCachedRanks E s order graph ranks := by
  have hgcur := graphClasses_current E s graph hg
  unfold cleanCachedChains cleanCachedRanks
  cases hx : graphCached E s graph with
  | none =>
    dsimp only
    split
    · rfl
    · next hz =>
      rw [cleanRankChain_eq s _ none (by intros; contradiction) chains hc]
      simp only [cleanRank, hz, Bool.false_eq_true, ↓reduceIte]
      rfl
  | some g =>
    have hm := hgcur g hx
    dsimp only
    split
    · rfl
    · next hz =>
      rw [cleanRankChain_eq s _ (some g) (fun _ he => by cases he; exact hm) chains hc]
      simp only [cleanRankClass, hz, Bool.false_eq_true, ↓reduceIte, classLive_eq hm]
      rfl

theorem cleanCachedChains_ok (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (hg : GraphMemoOK graph)
    (ranks : Option RankMemo) (chains : Option ChainMemo) (hc : ChainMemoOK chains) :
    ChainMemoOK (cleanCachedChains E s order graph ranks chains).2 := by
  have hgcur := graphClasses_current E s graph hg
  intro m hm
  simp only [cleanCachedChains] at hm
  split at hm
  · split at hm
    · cases hm
    · exact cleanRankChain_ok s _ _ hgcur chains hc m hm
  · split at hm
    · cases hm
    · exact cleanRankChain_ok s _ _ hgcur chains hc m hm

#print axioms cleanCachedChains_eq
#print axioms cleanCachedChains_ok
#print axioms cleanRankChain_eq
#print axioms cleanRankChain_ok
#print axioms chainPick_eq
#print axioms chainPick_ok
#print axioms liveRanks_sorted
#print axioms ranksSub_eq
#print axioms chainF_inc
#print axioms chainF_thin
#print axioms chainF_ranks
#print axioms reachList_expand
#print axioms reachList_sublist
#print axioms segReachF_trans
#print axioms chainRanks_thin
end Mochi.Impl.Fast.FL
