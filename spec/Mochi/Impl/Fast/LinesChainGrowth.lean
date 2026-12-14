import Mochi.Impl.Fast.LinesChainCache

/-! Positive chain reuse checks only the appended operations and their dead
edge result. A hit retains no live-rank array and does not scan the old order.
The source certificate is self-contained, independent of the current Env. -/

namespace Mochi.Impl.Fast.FL
open Mochi.Lines

def DeadIncl (s t : FL) : Prop := ∀ k, s.dead.contains k = true → t.dead.contains k = true

theorem DeadIncl.refl (s : FL) : DeadIncl s s := fun _ h => h

theorem DeadIncl.trans {s t u : FL} (h : DeadIncl s t) (g : DeadIncl t u) : DeadIncl s u :=
  fun k hk => g k (h k hk)

theorem killIns_dead_incl (E : Env) (o : COp) (s : FL) (e : FEdge) : DeadIncl s (killIns E o s e) := by
  intro k hk
  unfold killIns
  split
  · split
    · change (s.dead.insert (eKey e)).contains k = true
      rw [pPresent_insert,Bool.or_eq_true]
      exact Or.inr hk
    · exact hk
  · exact hk

theorem addEdge_dead_incl (s : FL) (e : FEdge) : DeadIncl s (s.addEdge e) := by
  unfold addEdge
  split <;> exact DeadIncl.refl s

theorem deadFold_incl (d : NSet) (es : List FEdge) (k : Nat) (hk : d.contains k = true) :
    (es.foldl (fun d e => d.insert (eKey e)) d).contains k = true := by
  induction es generalizing d with
  | nil => exact hk
  | cons e es ih =>
    apply ih
    rw [pPresent_insert,Bool.or_eq_true]
    exact Or.inr hk

theorem step_dead_incl (E : Env) (o : COp) (s : FL) : DeadIncl s (step E o s) := by
  cases hr : o.raw with
  | del x =>
    intro k hk
    simp only [step,hr]
    exact deadFold_incl s.dead _ k hk
  | ins u v =>
    let b : FL := {s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id, verts := s.verts.insert o.id}
    let e1 : FEdge := (u,.atom o.id,o.id,false)
    let e2 : FEdge := (.atom o.id,v,o.id,true)
    let t := (b.addEdge e1).addEdge e2
    have hb : DeadIncl s b := fun _ h => h
    have ht := (hb.trans (addEdge_dead_incl b e1)).trans (addEdge_dead_incl (b.addEdge e1) e2)
    have hd := (ht.trans (killIns_dead_incl E o t e1)).trans
      (killIns_dead_incl E o (killIns E o t e1) e2)
    simpa only [step,hr] using hd

theorem apply_dead_incl (E : Env) (ids : List Nat) (s : FL) : DeadIncl s (apply E ids s) := by
  induction ids generalizing s with
  | nil => exact DeadIncl.refl s
  | cons i ids ih =>
    unfold apply
    rw [List.foldl_cons]
    split
    · exact ih s
    · split
      · next o _ => exact (step_dead_incl E o s).trans (ih (step E o s))
      · exact ih s

def deadGrows (E : Env) (s old : FL) : Bool :=
  if sharedSetEq old.dead s.dead then true else
  match appended old.opsRev s.opsRev with
  | none => false
  | some delta => sharedSetEq (apply E delta old).dead s.dead

theorem deadGrows_sound (E : Env) (s old : FL) (h : deadGrows E s old = true) : DeadIncl old s := by
  unfold deadGrows at h
  split at h
  · next he =>
    have hd := (sharedSetEq_true _ _).1 he
    intro k hk
    rw [← hd]
    exact hk
  · split at h
    · cases h
    · next delta _ =>
      have hd := (sharedSetEq_true _ _).1 h
      intro k hk
      rw [← hd]
      exact apply_dead_incl E delta old k hk

theorem alive_of_growth (s old : FL) (hi : s.inc = old.inc) (hv : s.verts = old.verts)
    (hd : DeadIncl old s) (x : Nat) (hx : alive s x = true) : alive old x = true := by
  have hx : s.verts.contains x = true ∧ (incoming s x).all (fun e => !deadE s e) = true := by
    simpa only [alive,Bool.and_eq_true] using hx
  obtain ⟨hvert,hal⟩ := hx
  unfold alive
  rw [Bool.and_eq_true]
  refine ⟨hv ▸ hvert,?_⟩
  apply List.all_eq_true.2
  intro e he
  have hc : (!(s.deadE e)) = true := List.all_eq_true.1 hal e (by simpa only [incoming,hi] using he)
  by_cases ho : old.dead.contains (eKey e) = true
  · have hn := hd (eKey e) ho
    simp only [deadE,hn,Bool.not_true] at hc
    cases hc
  · simp only [deadE]
    cases hb : old.dead.contains (eKey e) with
    | false => rfl
    | true => exact (ho hb).elim

theorem filter_subset {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) : (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .refl []
  | cons x xs ih =>
    by_cases hp : p x = true
    · have hq := h x hp
      simpa only [List.filter_cons,hp,hq,Bool.false_eq_true,↓reduceIte] using ih.cons_cons x
    · by_cases hq : q x = true
      · simpa only [List.filter_cons,hp,hq,Bool.false_eq_true,↓reduceIte] using ih.cons x
      · simpa only [List.filter_cons,hp,hq,Bool.false_eq_true,↓reduceIte] using ih

theorem chainF_growth (s old : FL) (ord : Array Nat) (hi : s.inc = old.inc) (hv : s.verts = old.verts)
    (hd : DeadIncl old s) (hc : chainF old ord (liveOf old ord) = true) :
    chainF s ord (liveOf s ord) = true := by
  apply chainF_thin s ord (liveOf old ord) (liveOf s ord)
  · simp only [liveOf,List.toList_toArray]
    exact (filter_subset (withRank ord.toList 1) (fun p => alive s p.1) (fun p => alive old p.1)
      (fun p hp => alive_of_growth s old hi hv hd p.1 hp)).map Prod.snd
  · exact liveRanks_sorted old ord
  · rw [chainF_inc s old ord (liveOf old ord) hi]
    exact hc

#print axioms step_dead_incl
#print axioms apply_dead_incl
#print axioms deadGrows_sound
#print axioms alive_of_growth
#print axioms chainF_growth

structure GrowthMemo where
  snap : FL
  ord : Array Nat
  good : Bool

structure GrowthMemo.OK (m : GrowthMemo) : Prop where
  good : m.good = chainF m.snap m.ord (liveOf m.snap m.ord)

def GrowthMemoOK (old : Option GrowthMemo) : Prop := ∀ m, old = some m → m.OK

def growthFresh (s : FL) (ord : Array Nat) (graph : Option GraphMemo) : GrowthMemo :=
  ⟨s,ord,chainF s ord (liveForChain s ord graph)⟩

def growthRead (E : Env) (s : FL) (ord : Array Nat) (graph : Option GraphMemo)
    (old : Option GrowthMemo) : GrowthMemo :=
  match old with
  | none => growthFresh s ord graph
  | some m =>
    if m.good && sameOrdArray m.ord ord && sharedMapEq s.inc m.snap.inc &&
        sharedSetEq s.verts m.snap.verts && deadGrows E s m.snap
    then ⟨s,ord,true⟩ else growthFresh s ord graph

theorem growthRead_fields (E : Env) (s : FL) (ord : Array Nat) (graph : Option GraphMemo)
    (old : Option GrowthMemo) :
    (growthRead E s ord graph old).snap = s ∧ (growthRead E s ord graph old).ord = ord := by
  cases old with
  | none => exact ⟨rfl,rfl⟩
  | some m => simp only [growthRead]; split <;> exact ⟨rfl,rfl⟩

theorem growthRead_eq (E : Env) (s : FL) (ord : Array Nat) (graph : Option GraphMemo)
    (hg : ∀ g, graph = some g → g.classes.OK s) (old : Option GrowthMemo) (ho : GrowthMemoOK old) :
    (growthRead E s ord graph old).good = chainF s ord (liveOf s ord) := by
  cases old with
  | none => exact congrArg (chainF s ord) (liveForChain_eq s ord graph hg)
  | some m =>
    simp only [growthRead]
    split
    · next h =>
      have hh : (((m.good = true ∧ sameOrdArray m.ord ord = true) ∧ sharedMapEq s.inc m.snap.inc = true) ∧
        sharedSetEq s.verts m.snap.verts = true) ∧ deadGrows E s m.snap = true := by
          simpa only [Bool.and_eq_true] using h
      obtain ⟨⟨⟨⟨hp,ha⟩,hi⟩,hv⟩,hd⟩ := hh
      have hc : chainF m.snap m.ord (liveOf m.snap m.ord) = true := (ho m rfl).good.symm.trans hp
      rw [(sameOrdArray_true _ _).1 ha] at hc
      exact (chainF_growth s m.snap ord ((sharedMapEq_true _ _).1 hi)
        ((sharedSetEq_true _ _).1 hv) (deadGrows_sound E s m.snap hd) hc).symm
    · exact congrArg (chainF s ord) (liveForChain_eq s ord graph hg)

theorem growthRead_ok (E : Env) (s : FL) (ord : Array Nat) (graph : Option GraphMemo)
    (hg : ∀ g, graph = some g → g.classes.OK s) (old : Option GrowthMemo) (ho : GrowthMemoOK old) :
    (growthRead E s ord graph old).OK := by
  constructor
  obtain ⟨hs,hor⟩ := growthRead_fields E s ord graph old
  rw [hs,hor]
  exact growthRead_eq E s ord graph hg old ho

def cleanRankGrowth (E : Env) (s : FL) (r : RankMemo) (graph : Option GraphMemo)
    (old : Option GrowthMemo) : Bool × Option GrowthMemo :=
  match r.ord with
  | none => (false,none)
  | some ord =>
    if r.good then
      let next := growthRead E s ord graph old
      (next.good,some next)
    else (false,none)

theorem cleanRankGrowth_eq (E : Env) (s : FL) (r : RankMemo) (graph : Option GraphMemo)
    (hg : ∀ g, graph = some g → g.classes.OK s) (old : Option GrowthMemo) (ho : GrowthMemoOK old) :
    (cleanRankGrowth E s r graph old).1 =
      (match r.ord with | none => false | some ord => r.good && chainF s ord (liveOf s ord)) := by
  unfold cleanRankGrowth
  cases hor : r.ord with
  | none => rfl
  | some ord =>
    dsimp only
    split
    · next hgood => rw [growthRead_eq E s ord graph hg old ho]; simp [hgood]
    · next hgood => simp [hgood]

theorem cleanRankGrowth_ok (E : Env) (s : FL) (r : RankMemo) (graph : Option GraphMemo)
    (hg : ∀ g, graph = some g → g.classes.OK s) (old : Option GrowthMemo) (ho : GrowthMemoOK old) :
    GrowthMemoOK (cleanRankGrowth E s r graph old).2 := by
  intro m hm
  unfold cleanRankGrowth at hm
  split at hm
  · cases hm
  · split at hm
    · cases hm; exact growthRead_ok E s _ graph hg old ho
    · cases hm

#print axioms growthRead_eq
#print axioms growthRead_ok
#print axioms cleanRankGrowth_eq
#print axioms cleanRankGrowth_ok
def cleanCachedGrowth (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (ranks : Option RankMemo) (chains : Option GrowthMemo) :
    ((Bool × Option OrdMemo × Option GraphMemo) × Option RankMemo) × Option GrowthMemo :=
  let ord := ordCached E s.opsRev order
  let out := graphCached E s graph
  let dead := match out with | none => zombie s | some g => classZombie g.classes
  if dead then (((false,ord.2,out),none),none) else
  let rank := rankRead ord.1 s ranks
  let result := cleanRankGrowth E s rank out chains
  (((result.1,ord.2,out),some rank),result.2)

theorem cleanCachedGrowth_eq (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (hg : GraphMemoOK graph)
    (ranks : Option RankMemo) (chains : Option GrowthMemo) (hc : GrowthMemoOK chains) :
    (cleanCachedGrowth E s order graph ranks chains).1 = cleanCachedRanks E s order graph ranks := by
  have hgcur := graphClasses_current E s graph hg
  unfold cleanCachedGrowth cleanCachedRanks
  cases hx : graphCached E s graph with
  | none =>
    dsimp only
    split
    · rfl
    · next hz =>
      rw [cleanRankGrowth_eq E s _ none (by intros; contradiction) chains hc]
      simp only [cleanRank, hz, Bool.false_eq_true, ↓reduceIte]
      rfl
  | some g =>
    have hm := hgcur g hx
    dsimp only
    split
    · rfl
    · next hz =>
      rw [cleanRankGrowth_eq E s _ (some g) (fun _ he => by cases he; exact hm) chains hc]
      simp only [cleanRankClass, hz, Bool.false_eq_true, ↓reduceIte, classLive_eq hm]
      rfl

theorem cleanCachedGrowth_ok (E : Env) (s : FL) (order : Option OrdMemo)
    (graph : Option GraphMemo) (hg : GraphMemoOK graph)
    (ranks : Option RankMemo) (chains : Option GrowthMemo) (hc : GrowthMemoOK chains) :
    GrowthMemoOK (cleanCachedGrowth E s order graph ranks chains).2 := by
  have hgcur := graphClasses_current E s graph hg
  intro m hm
  simp only [cleanCachedGrowth] at hm
  split at hm
  · split at hm
    · cases hm
    · exact cleanRankGrowth_ok E s _ _ hgcur chains hc m hm
  · split at hm
    · cases hm
    · exact cleanRankGrowth_ok E s _ _ hgcur chains hc m hm


#print axioms cleanCachedGrowth_eq
#print axioms cleanCachedGrowth_ok
end Mochi.Impl.Fast.FL
