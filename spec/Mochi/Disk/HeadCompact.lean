import Mochi.Disk.HeadRead
/-! C27-S4-P1b: release the per-key op cache before constructing the graph.
Consecutive op stamps are kept as ranges; raw operations are consumed once.
Every compiler rewrite below is an unconditional equality. -/
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

abbrev OpStamp := Nat × Nat

def opStamp (o : COp) : OpStamp := (o.chg, o.pos)

structure StampRun where
  first : Nat
  len : Nat
  chg : Nat
  pos : Nat

def StampRun.get (r : StampRun) (x : Nat) : Option OpStamp :=
  if r.first ≤ x && x < r.first + r.len then some (r.chg, r.pos + (x - r.first)) else none

def stampGet (rs : List StampRun) (x : Nat) : Option OpStamp :=
  rs.findSome? (fun r => r.get x)

def stampPush (rs : List StampRun) (o : COp) : List StampRun :=
  match rs with
  | r::rs =>
    if o.id = r.first + r.len ∧ o.chg = r.chg ∧ o.pos = r.pos + r.len then
      {r with len := r.len + 1} :: rs
    else ⟨o.id,1,o.chg,o.pos⟩ :: r :: rs
  | [] => [⟨o.id,1,o.chg,o.pos⟩]

theorem stampRun_single (o : COp) (x : Nat) :
    StampRun.get ⟨o.id,1,o.chg,o.pos⟩ x = if o.id = x then some (opStamp o) else none := by
  simp only [StampRun.get, Bool.and_eq_true, decide_eq_true_eq, opStamp]
  split <;> split <;> simp_all <;> omega

theorem stampPush_get (rs : List StampRun) (o : COp) (x : Nat) :
    stampGet (stampPush rs o) x = if o.id = x then some (opStamp o) else stampGet rs x := by
  cases rs with
  | nil => simp [stampPush,stampGet,stampRun_single]
  | cons r rs =>
    simp only [stampPush]
    split
    · rename_i h
      rcases h with ⟨hi,hc,hp⟩
      simp only [stampGet,List.findSome?_cons,StampRun.get]
      by_cases hx : o.id = x
      · subst x
        simp [hi,hc,hp,opStamp]
      · have heq : (r.first ≤ x ∧ x < r.first + (r.len + 1)) ↔
            (r.first ≤ x ∧ x < r.first + r.len) := by omega
        simp only [Bool.and_eq_true,decide_eq_true_eq,ite_eq_right hx,heq]
    · simp only [stampGet,List.findSome?_cons,stampRun_single]
      split <;> simp_all

def stampRuns (ops : List COp) : List StampRun := ops.foldl stampPush []

theorem stampRuns_get (ops : List COp) (x : Nat) :
    stampGet (stampRuns ops) x = ((opsIndex ops)[x]?).map opStamp := by
  have H : ∀ (L : List COp) (rs : List StampRun) (m : Std.HashMap Nat COp),
      (∀ x, stampGet rs x = (m[x]?).map opStamp) →
      ∀ x, stampGet (L.foldl stampPush rs) x =
        ((L.foldl (fun m o => m.insert o.id o) m)[x]?).map opStamp := by
    intro L
    induction L with
    | nil => intro rs m h x; exact h x
    | cons o L ih =>
      intro rs m h
      simp only [List.foldl_cons]
      apply ih
      intro x
      rw [stampPush_get,Std.HashMap.getElem?_insert]
      by_cases hx : o.id = x
      · simp [hx]
      · have hn : (o.id == x) = false := by simpa using hx
        simp [hx,hn,h x]
  exact H ops [] {} (by simp [stampGet]) x

/-- Reuse a graph anchor when it is exactly the requested anchor. -/
def reuseAnchor (s : FL) (a : Lines.Anchor) : Lines.Anchor :=
  match a with
  | .atom x =>
    match (s.inc.getD x []).head? with
    | some e => if e.2.1 = a then e.2.1 else a
    | none => a
  | _ => a

theorem reuseAnchor_eq (s : FL) (a : Lines.Anchor) : reuseAnchor s a = a := by
  simp only [reuseAnchor]
  split
  · split
    · split <;> simp_all
    · rfl
  · rfl

def hbStamp (anc : Nat → Option NSet) (a b : OpStamp) : Bool :=
  (a.1 == b.1 && a.2 < b.2) || ((anc b.1).getD {}).contains a.1

def killStamped (tags : Nat → Option OpStamp) (anc : Nat → Option NSet)
    (o : COp) (s : FL) (e : FEdge) : FL :=
  match e.2.1 with
  | .atom y => if (s.dels.getD y []).any (fun q => match tags q with
      | some q => hbStamp anc (opStamp o) q
      | none => false) then {s with dead := s.dead.insert (eKey e)} else s
  | _ => s

def stepStamped (tags : Nat → Option OpStamp) (anc : Nat → Option NSet) (o : COp) (s : FL) : FL :=
  let s := {s with opsRev := o.id :: s.opsRev,has := s.has.insert o.id}
  match o.raw with
  | .ins u v =>
    let u := reuseAnchor s u
    let v := reuseAnchor s v
    let e₁ : FEdge := (u,.atom o.id,o.id,false)
    let e₂ : FEdge := (.atom o.id,v,o.id,true)
    let s := FL.addEdge (FL.addEdge {s with verts := s.verts.insert o.id} e₁) e₂
    killStamped tags anc o (killStamped tags anc o s e₁) e₂
  | .del x =>
    let s := {s with dels := s.dels.insert x (o.id :: s.dels.getD x [])}
    let ks := (s.inc.getD x []).filter fun e => match tags e.creator with
      | some c => hbStamp anc c (opStamp o)
      | none => false
    {s with dead := ks.foldl (fun d e => d.insert (eKey e)) s.dead}

theorem killStamped_eq (op : Nat → Option COp) (anc : Nat → Option NSet)
    (tags : Nat → Option OpStamp) (hm : ∀ x, tags x = (op x).map opStamp)
    (o : COp) (s : FL) (e : FEdge) : killStamped tags anc o s e = killFunctional op anc o s e := by
  have h : (fun q => match tags q with | some q => hbStamp anc (opStamp o) q | none => false) =
      (fun q => match op q with | some q => hbRead anc o q | none => false) := by
    funext q
    rw [hm q]
    cases op q <;> rfl
  simp only [killStamped,killFunctional,h]
  rfl

theorem stepStamped_eq (op : Nat → Option COp) (anc : Nat → Option NSet)
    (tags : Nat → Option OpStamp) (hm : ∀ x, tags x = (op x).map opStamp)
    (o : COp) (s : FL) : stepStamped tags anc o s = stepFunctional op anc o s := by
  have h : (fun e : FEdge => match tags e.creator with | some c => hbStamp anc c (opStamp o) | none => false) =
      (fun e => match op e.creator with | some c => hbRead anc c o | none => false) := by
    funext e
    rw [hm e.creator]
    cases op e.creator <;> rfl
  simp only [stepStamped,stepFunctional,reuseAnchor_eq,killStamped_eq op anc tags hm,h]
  rfl

/-- One insertion for both trees when their complete representations coincide. -/
def stepShared (tags : Nat → Option OpStamp) (anc : Nat → Option NSet) (o : COp) (s : FL) : FL :=
  match o.raw with
  | .ins u v =>
    let has := s.has.insert o.id
    let s := {s with opsRev := o.id :: s.opsRev,has,verts := has}
    let u := reuseAnchor s u
    let v := reuseAnchor s v
    let e₁ : FEdge := (u,.atom o.id,o.id,false)
    let e₂ : FEdge := (.atom o.id,v,o.id,true)
    let s := FL.addEdge (FL.addEdge s e₁) e₂
    killStamped tags anc o (killStamped tags anc o s e₁) e₂
  | .del _ => stepStamped tags anc o s

theorem stepShared_eq (tags : Nat → Option OpStamp) (anc : Nat → Option NSet)
    (o : COp) (s : FL) (h : s.has = s.verts) :
    stepShared tags anc o s = stepStamped tags anc o s := by
  cases hr : o.raw with
  | ins u v => simp only [stepShared,stepStamped,hr,h,reuseAnchor_eq]
  | del x => simp only [stepShared,hr]

theorem killStamped_has_verts (tags : Nat → Option OpStamp) (anc : Nat → Option NSet)
    (o : COp) (s : FL) (e : FEdge) :
    (killStamped tags anc o s e).has = s.has ∧ (killStamped tags anc o s e).verts = s.verts := by
  simp only [killStamped]
  split <;> (try split) <;> exact ⟨rfl,rfl⟩

theorem addEdge_has_verts (s : FL) (e : FEdge) :
    (s.addEdge e).has = s.has ∧ (s.addEdge e).verts = s.verts := by
  simp only [FL.addEdge]
  split <;> exact ⟨rfl,rfl⟩

theorem stepShared_ins (tags : Nat → Option OpStamp) (anc : Nat → Option NSet)
    (o : COp) (s : FL) (u v : Lines.Anchor) (hr : o.raw = .ins u v) :
    (stepShared tags anc o s).has = (stepShared tags anc o s).verts := by
  simp only [stepShared,hr]
  simp only [(killStamped_has_verts ..).1,(killStamped_has_verts ..).2,
    (addEdge_has_verts ..).1,(addEdge_has_verts ..).2]

structure SharedLines where
  graph : FL
  shared : Bool
  valid : shared = true → graph.has = graph.verts

def sharedEmpty : SharedLines := ⟨FL.empty,true,fun _ => rfl⟩

def sharedStep (tags : Nat → Option OpStamp) (anc : Nat → Option NSet) (o : COp) (s : SharedLines) : SharedLines :=
  if h : s.shared = true then
    match hr : o.raw with
    | .ins u v => ⟨stepShared tags anc o s.graph,true,fun _ => stepShared_ins tags anc o s.graph u v hr⟩
    | .del _ => ⟨stepStamped tags anc o s.graph,false,by simp⟩
  else ⟨stepStamped tags anc o s.graph,false,by simp⟩

theorem sharedStep_graph (tags : Nat → Option OpStamp) (anc : Nat → Option NSet) (o : COp) (s : SharedLines) :
    (sharedStep tags anc o s).graph = stepStamped tags anc o s.graph := by
  simp only [sharedStep]
  split
  · split
    · exact stepShared_eq tags anc o s.graph (s.valid ‹_›)
    · rfl
  · rfl

def lineHeadIds (R : Rd) (p : Path) : List Nat :=
  let writers := Std.HashSet.ofList (R.writers p)
  R.main.toList.flatMap fun i => if writers.contains i then lidsOf R i p else []

theorem headFunctional_lines (R : Rd) (k : String) (ks : Path) :
    headFunctional R (k::ks) = .lines (applyFunctional R.op R.anc (lineHeadIds R (k::ks)) FL.empty) := by
  let writers := Std.HashSet.ofList (R.writers (k::ks))
  have aux (xs : List Nat) (s : FL) :
      xs.foldl (fun h i => if writers.contains i then ownFunctional R i (k::ks) h else h) (.lines s) =
      .lines (applyFunctional R.op R.anc
        (xs.flatMap fun i => if writers.contains i then lidsOf R i (k::ks) else []) s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons,List.flatMap_cons]
      by_cases h : writers.contains i = true
      · simp only [ite_eq_left h]
        change xs.foldl _ (FRC.lines (applyFunctional R.op R.anc (lidsOf R i (k::ks)) s)) = _
        rw [ih]
        simp only [applyFunctional,List.foldl_append]
      · simp only [ite_eq_right h,List.nil_append]
        exact ih s
  change R.main.foldl _ (FRC.lines FL.empty) = _
  rw [← Array.foldl_toList]
  exact aux R.main.toList FL.empty

def cachedStamps (R : Rd) (rs : List StampRun) (x : Nat) : Option OpStamp :=
  match stampGet rs x with
  | some a => some a
  | none => (R.op x).map opStamp

theorem cachedStamps_eq (R : Rd) (ops : List COp) (x : Nat) :
    cachedStamps R (stampRuns ops) x = (headOps R (opsIndex ops) x).map opStamp := by
  simp only [cachedStamps,stampRuns_get,headOps]
  cases (opsIndex ops)[x]? <;> rfl

/-- Common work stores only id/raw; arbitrary aliases retain the full op. -/
inductive CompactWork where
  | simple (id : Nat) (raw : Lines.Raw)
  | full (input : Nat) (op : COp)

def makeWork (tags : Nat → Option OpStamp) (i : Nat) (o : COp) : CompactWork :=
  if o.id = i ∧ tags i = some (opStamp o) then .simple i o.raw else .full i o

def workStep (tags : Nat → Option OpStamp) (anc : Nat → Option NSet) (s : SharedLines) : CompactWork → SharedLines
  | .simple i raw =>
    if s.graph.has.contains i then s else
      let a := (tags i).getD (0,0)
      sharedStep tags anc ⟨i,raw,a.1,a.2⟩ s
  | .full i o => if s.graph.has.contains i then s else sharedStep tags anc o s

theorem workStep_makeWork (tags : Nat → Option OpStamp) (anc : Nat → Option NSet)
    (s : SharedLines) (i : Nat) (o : COp) :
    workStep tags anc s (makeWork tags i o) =
      if s.graph.has.contains i then s else sharedStep tags anc o s := by
  simp only [makeWork]
  split
  · rename_i h
    rcases h with ⟨hi,ht⟩
    simp only [workStep,ht,Option.getD_some,opStamp]
    have he : (⟨i,o.raw,o.chg,o.pos⟩ : COp) = o := by cases o; simp_all
    rw [he]
  · rfl

def applyWork (tags : Nat → Option OpStamp) (anc : Nat → Option NSet) (work : List CompactWork) : FL :=
  (work.foldl (workStep tags anc) sharedEmpty).graph

theorem applyWork_eq (op : Nat → Option COp) (anc : Nat → Option NSet)
    (tags : Nat → Option OpStamp) (hm : ∀ x, tags x = (op x).map opStamp) (ids : List Nat) :
    applyWork tags anc (ids.filterMap fun i => (op i).map (makeWork tags i)) =
      applyFunctional op anc ids FL.empty := by
  have aux (xs : List Nat) (s : SharedLines) :
      ((xs.filterMap fun i => (op i).map (makeWork tags i)).foldl (workStep tags anc) s).graph =
      applyFunctional op anc xs s.graph := by
    induction xs generalizing s with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.filterMap_cons,applyFunctional,List.foldl_cons]
      cases ho : op i with
      | none =>
        simp only [Option.map_none]
        rw [ih]
        split <;> rfl
      | some o =>
        simp only [Option.map_some,List.foldl_cons,workStep_makeWork]
        rw [ih]
        split
        · rfl
        · rw [sharedStep_graph,stepStamped_eq op anc tags hm]; rfl
  exact aux ids sharedEmpty

/-- Keep the small ID lists before building the full op hash table, so a
second decode of a large object cannot overlap that table. -/
def headLineIdsCache (R : Rd) (p : Path) : Std.HashMap Nat (List Nat) :=
  KeyEnv.buildMap (fun i => some (lidsOf R i p)) (R.writers p)

def headCachedIds (R : Rd) (p : Path) (C : Std.HashMap Nat (List Nat)) (i : Nat) : List Nat :=
  match C[i]? with
  | some ids => ids
  | none => lidsOf R i p

theorem headCachedIds_eq (R : Rd) (p : Path) :
    headCachedIds R p (headLineIdsCache R p) = fun i => lidsOf R i p := by
  funext i
  have h := KeyEnv.buildMap_inv (fun j => some (lidsOf R j p)) (R.writers p) {}
    (fun _ => .inl (by simp)) i
  change (headLineIdsCache R p)[i]? = none ∨ (headLineIdsCache R p)[i]? = some (lidsOf R i p) at h
  rcases h with h|h <;> simp only [headCachedIds,h]

def compactHeadIds (R : Rd) (p : Path) (C : Std.HashMap Nat (List Nat)) : List Nat :=
  let writers := Std.HashSet.ofList (R.writers p)
  R.main.toList.flatMap fun i => if writers.contains i then headCachedIds R p C i else []

theorem compactHeadIds_eq (R : Rd) (p : Path) :
    compactHeadIds R p (headLineIdsCache R p) = lineHeadIds R p := by
  simp only [compactHeadIds,lineHeadIds,headCachedIds_eq]

/-- This boundary returns only resolved work and compact stamps, releasing the
hash table and all decoded objects before any graph node is allocated. -/
@[noinline] def prepareCompactHead (R : Rd) (p : Path) : List StampRun × List CompactWork :=
  let ids := headLineIdsCache R p
  let ops := (R.writers p).flatMap fun c => (R.obj c).toList.flatMap fun o => objOpsAt o p
  let C := opsIndex ops
  let rs := stampRuns ops
  let work := (compactHeadIds R p ids).filterMap fun i =>
    (headOps R C i).map (makeWork (cachedStamps R rs) i)
  (rs,work)

@[noinline] def headFastCompact (R : Rd) : Path → FRC
  | [] => headSelected R []
  | k::ks =>
    let (rs,work) := prepareCompactHead R (k::ks)
    .lines (applyWork (cachedStamps R rs) R.anc work)

/-- `headFastCompact` with the head's tree read from the table beside the store
(C31-G7-mapped-indexes): the tree path takes `headSelectedTab`, every other key
is unchanged. -/
def headFastCompactTab (tab : Option (Nat × Array Tree.Op)) (R : Rd) : Path → FRC
  | [] => headSelectedTab tab R []
  | k::ks => headFastCompact R (k::ks)

/-- **It is `headFastCompact`**, given only that the table's ops are the covered
prefix's (`headSelectedTab_eq`). -/
theorem headFastCompactTab_eq {tab : Option (Nat × Array Tree.Op)} {R : Rd}
    (h : ∀ base tops, tab = some (base, tops) →
      tops = allTops R (Std.HashSet.ofList (R.writers [])) (R.main.toList.take base))
    (p : Path) : headFastCompactTab tab R p = headFastCompact R p := by
  cases p with
  | nil => exact (headSelectedTab_eq h []).trans rfl
  | cons k ks => rfl

#print axioms headFastCompactTab_eq

theorem headFastCompact_eq (R : Rd) (p : Path) : headFastCompact R p = headFast R p := by
  cases p with
  | nil => rfl
  | cons k ks =>
    simp only [headFastCompact,prepareCompactHead,compactHeadIds_eq]
    rw [applyWork_eq _ _ _ (cachedStamps_eq R _)]
    simp only [headFast,headFunctional_lines]
    rfl

@[csimp] theorem headFast_eq_compact : @headFast = @headFastCompact := by
  funext R p
  exact (headFastCompact_eq R p).symm

#print axioms headFastCompact_eq
#print axioms headFast_eq_compact
end Mochi.Disk
