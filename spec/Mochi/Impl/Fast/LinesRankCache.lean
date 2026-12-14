import Mochi.Impl.Fast.LinesGraphCache

/-! Reuse the candidate walk and ranking checks when the linked order,
vertices and edge list are unchanged. All hits compare their complete
inputs; misses retain the old batch computation. No rank hash map is kept. -/

namespace Mochi.Impl.Fast.FL

def sameState (a b : Option POrdSt) : Bool :=
  match a, b with
  | none, none => true
  | some a, some b => a.size == b.size && sharedMapEq a.next b.next &&
      sharedSetEq a.present b.present
  | _, _ => false

theorem sameState_true (a b : Option POrdSt) : sameState a b = true ↔ a = b := by
  cases a with
  | none => cases b <;> simp [sameState]
  | some a =>
    cases b with
    | none => simp [sameState]
    | some b =>
      simp only [sameState, Bool.and_eq_true, beq_iff_eq, sharedMapEq_true,
        sharedSetEq_true, Option.some.injEq]
      constructor
      · rintro ⟨⟨hs, hn⟩, hp⟩
        cases a; cases b; cases hs; cases hn; cases hp; rfl
      · intro h; cases h; exact ⟨⟨rfl,rfl⟩,rfl⟩

def rankParts (verts : NSet) (edges : List FEdge) (ord : Option (Array Nat)) : Bool :=
  match ord with
  | none => false
  | some ord =>
    let rank := rankList ord.toList 1 {}
    (rank.size == ord.size && edges.all (fun e => rankLt rank ord.size e.1 e.2.1)) &&
      verts.toList.all (fun x => rank.contains x)

structure RankMemo where
  state : Option POrdSt
  ord : Option (Array Nat)
  verts : NSet
  edges : List FEdge
  good : Bool

structure RankMemo.OK (m : RankMemo) : Prop where
  ord : m.ord = orderFromState m.state
  good : m.good = rankParts m.verts m.edges m.ord

def RankMemoOK (old : Option RankMemo) : Prop := ∀ m, old = some m → m.OK

def rankFresh (state : Option POrdSt) (s : FL) : RankMemo :=
  let ord := orderFromState state
  ⟨state,ord,s.verts,s.edgesRev,rankParts s.verts s.edgesRev ord⟩

theorem rankFresh_ok (state : Option POrdSt) (s : FL) : (rankFresh state s).OK :=
  ⟨rfl,rfl⟩

def rankRead (state : Option POrdSt) (s : FL) (old : Option RankMemo) : RankMemo :=
  match old with
  | none => rankFresh state s
  | some m =>
    if sameState m.state state && sharedSetEq m.verts s.verts &&
      sharedListEq m.edges s.edgesRev then m else rankFresh state s

theorem rankRead_eq (state : Option POrdSt) (s : FL) (old : Option RankMemo)
    (h : RankMemoOK old) :
    (rankRead state s old).ord = orderFromState state ∧
      (rankRead state s old).good = rankParts s.verts s.edgesRev (orderFromState state) := by
  cases old with
  | none => exact ⟨rfl,rfl⟩
  | some m =>
    simp only [rankRead]
    by_cases hg : (sameState m.state state && sharedSetEq m.verts s.verts &&
        sharedListEq m.edges s.edgesRev) = true
    · rw [if_pos hg]
      obtain ⟨⟨hs,hv⟩,he⟩ := (by simpa only [Bool.and_eq_true] using hg)
      have hs := (sameState_true _ _).1 hs
      have hv := (sharedSetEq_true _ _).1 hv
      have he := (sharedListEq_true _ _).1 he
      obtain ⟨ho,hg⟩ := h m rfl
      constructor
      · exact ho.trans (congrArg orderFromState hs)
      · rw [hg,hv,he,ho,hs]
    · rw [if_neg hg]; exact ⟨rfl,rfl⟩

theorem rankRead_ok (state : Option POrdSt) (s : FL) (old : Option RankMemo)
    (h : RankMemoOK old) : (rankRead state s old).OK := by
  cases old with
  | none => exact rankFresh_ok state s
  | some m =>
    simp only [rankRead]
    split
    · exact h m rfl
    · exact rankFresh_ok state s

def cleanRank (s : FL) (r : RankMemo) : Bool :=
  if zombie s then false else
  match r.ord with
  | none => false
  | some ord => r.good && chainF s ord (liveOf s ord)

theorem cleanRank_eq (state : Option POrdSt) (s : FL) (old : Option RankMemo)
    (h : RankMemoOK old) :
    cleanRank s (rankRead state s old) = cleanFromOrder s (orderFromState state) := by
  obtain ⟨ho,hg⟩ := rankRead_eq state s old h
  simp only [cleanRank,ho,hg]
  cases hx : orderFromState state <;> simp only [hx,rankParts,cleanFromOrder,rankedOK]

def cleanRankClass (s : FL) (r : RankMemo) (m : ClassMemo) : Bool :=
  if classZombie m then false else
  match r.ord with
  | none => false
  | some ord => r.good && chainF s ord (classLive m ord)

theorem cleanRankClass_eq (state : Option POrdSt) (s : FL) (old : Option RankMemo)
    (h : RankMemoOK old) (m : ClassMemo) (hm : m.OK s) :
    cleanRankClass s (rankRead state s old) m =
      cleanFromOrder s (orderFromState state) := by
  rw [← cleanRank_eq state s old h]
  simp only [cleanRankClass,cleanRank,classZombie_eq hm,classLive_eq hm]

/-- A rejected or stale rank memo has no influence on either saved line memo.
The caller can carry the new rank memo independently of the environment. -/
def cleanCachedRanks (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (ranks : Option RankMemo) :
    (Bool × Option OrdMemo × Option GraphMemo) × Option RankMemo :=
  let ord := ordCached E s.opsRev order
  let out := graphCached E s graph
  let dead := match out with
    | none => zombie s
    | some g => classZombie g.classes
  if dead then ((false,ord.2,out),none) else
  let rank := rankRead ord.1 s ranks
  let b := match out with
    | none => cleanRank s rank
    | some g => cleanRankClass s rank g.classes
  ((b,ord.2,out),some rank)

theorem cleanCachedRanks_eq (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (hg : GraphMemoOK graph)
    (ranks : Option RankMemo) (hr : RankMemoOK ranks) :
    (cleanCachedRanks E s order graph ranks).1 = cleanCached2 E s order graph := by
  have good := graphCached_ok E s graph hg
  unfold cleanCachedRanks cleanCached2 graphClean
  cases hx : graphCached E s graph with
  | none =>
    simp only
    split
    · next hz => simp only [cleanFromOrder,hz,↓reduceIte]
    · rw [cleanRank_eq _ s ranks hr]
  | some g =>
    have hm : g.classes.OK s := by
      rw [← graphCached_snap E s graph hx]
      exact good g hx
    simp only
    split
    · next hz => simp only [cleanClass,hz,↓reduceIte]
    · rw [cleanRankClass_eq _ s ranks hr g.classes hm,cleanClass_eq hm]

theorem cleanCachedRanks_ok (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (ranks : Option RankMemo) (hr : RankMemoOK ranks) :
    RankMemoOK (cleanCachedRanks E s order graph ranks).2 := by
  intro m hm
  simp only [cleanCachedRanks] at hm
  split at hm <;> split at hm <;> cases hm <;> exact rankRead_ok _ _ _ hr

#print axioms cleanRankClass_eq
#print axioms cleanCachedRanks_eq
#print axioms cleanCachedRanks_ok

#print axioms rankRead_eq
#print axioms rankRead_ok
#print axioms cleanRank_eq
end Mochi.Impl.Fast.FL
