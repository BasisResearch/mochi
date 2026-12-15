import Mochi.Foot.ColdRows
import Mochi.Impl.Fast.LinesOrderCache
import Mochi.Impl.Fast.TreePlacesCache
/-! Keep the serial line order and certified per-inode tree placements between
prefix checks. The op callback is fixed for this request; exact prefix checks
and the placement cache retain every old failure and fallback result. -/
set_option autoImplicit false
namespace Mochi.Foot.ConflictsCold
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Lines

def step (op : Nat → Option COp) (st : FL.POrdSt) (i : Nat) : Option FL.POrdSt :=
  match op i with
  | none => none
  | some o => match o.raw with
    | .ins u v =>
      if st.present.contains o.id then none else
      if !(FL.pOkUp st.present u && FL.pOkDown st.present v) then none else
      let n := st.next.getD (aKey u) (aKey .stop)
      some ⟨(st.next.insert (aKey u) (o.id+2)).insert (o.id+2) n,
        st.present.insert o.id, st.size+1⟩
    | .del x => if st.present.contains x then some st else none

theorem step_sim (op : Nat → Option COp) {p : FL.POrdSt} {s : FL.OrdSt}
    (h : p.Rel s) (i : Nat) :
    (step op p i = none ∧ FL.ordRead op s i = none) ∨
      ∃ p' s', step op p i = some p' ∧ FL.ordRead op s i = some s' ∧ p'.Rel s' := by
  unfold step FL.ordRead
  cases ho : op i with
  | none => exact .inl ⟨rfl,rfl⟩
  | some o =>
    cases hr : o.raw with
    | del x =>
      simp only [hr,h.present]
      split
      · exact .inr ⟨p,s,rfl,rfl,h⟩
      · exact .inl ⟨rfl,rfl⟩
    | ins u v =>
      simp only [hr,h.present,FL.pOkUp_eq h,FL.pOkDown_eq h]
      split
      · exact .inl ⟨rfl,rfl⟩
      · split
        · exact .inl ⟨rfl,rfl⟩
        · refine .inr ⟨_,_,rfl,rfl,?_,?_,?_⟩
          · intro k; simp only [FL.pNext_insert,FL.hNext_insert,h.next]
          · intro k; simp only [FL.pPresent_insert,FL.hPresent_insert,h.present]
          · rw [h.size]

theorem fold_sim (op : Nat → Option COp) : ∀ (ids : List Nat) {p : FL.POrdSt} {s : FL.OrdSt},
    p.Rel s →
    (ids.foldlM (step op) p = none ∧ ids.foldlM (FL.ordRead op) s = none) ∨
      ∃ p' s', ids.foldlM (step op) p = some p' ∧
        ids.foldlM (FL.ordRead op) s = some s' ∧ p'.Rel s' := by
  intro ids
  induction ids with
  | nil => intro p s h; exact .inr ⟨p,s,rfl,rfl,h⟩
  | cons i ids ih =>
    intro p s h
    simp only [List.foldlM_cons]
    rcases step_sim op h i with ⟨hp,hs⟩ | ⟨p',s',hp,hs,hr⟩
    · simp only [hp,hs,bind,Option.bind_none,and_self,true_or]
    · simpa only [hp,hs,bind,Option.bind_some] using ih hr

theorem order_eq (op : Nat → Option COp) (s : FL) :
    FL.orderFromState (s.opsRev.reverse.foldlM (step op) {}) = FL.orderRead op s := by
  unfold FL.orderFromState FL.orderRead FL.ops
  rcases fold_sim op s.opsRev.reverse FL.pOrd_empty with ⟨hp,hs⟩ | ⟨p,st,hp,hs,hr⟩
  · rw [hp,hs]; rfl
  · rw [hp,hs]
    simp only [Option.map_some]
    rw [FL.pWalk_eq p st hr,hr.size,hr.next]

structure Memo where
  rev : List Nat
  state : Option FL.POrdSt

def Memo.OK (op : Nat → Option COp) (m : Memo) : Prop :=
  m.state = m.rev.reverse.foldlM (step op) {}

def OK (op : Nat → Option COp) (old : Option Memo) : Prop :=
  ∀ m, old = some m → m.OK op

def advance (op : Nat → Option COp) (rev : List Nat) (old : Option Memo) : Memo :=
  ⟨rev, match old with
    | none => rev.reverse.foldlM (step op) {}
    | some m => match FL.appended m.rev rev with
      | none => rev.reverse.foldlM (step op) {}
      | some delta => m.state.bind fun s => delta.foldlM (step op) s⟩

theorem advance_eq (op : Nat → Option COp) (rev : List Nat) (old : Option Memo)
    (h : OK op old) :
    (advance op rev old).state = rev.reverse.foldlM (step op) {} := by
  cases old with
  | none => rfl
  | some m =>
    simp only [advance]
    cases hd : FL.appended m.rev rev with
    | none => rfl
    | some delta =>
      simp only
      rw [h m rfl,FL.appended_spec hd,List.foldlM_append]
      cases m.rev.reverse.foldlM (step op) {} <;> rfl

theorem advance_ok (op : Nat → Option COp) (rev : List Nat) (old : Option Memo)
    (h : OK op old) : OK op (some (advance op rev old)) := by
  intro m hm
  cases hm
  exact advance_eq op rev old h

def lineCheck (s : FL) (order : Option (Array Nat)) : Option Bool :=
  match order with
  | none => none
  | some ord =>
    let rank := FL.rankList ord.toList 1 {}
    if FL.rankedOK s rank ord.size && s.verts.toList.all (rank.contains ·) then
      some (if FL.zombie s then false else FL.chainF s ord (FL.liveOf s ord))
    else none

structure Cache where
  line : Option Memo := none
  tree : TreeK.PlaceCache := {}

def Cache.OK (c : Cache) (op : Nat → Option COp) : Prop := Mochi.Foot.ConflictsCold.OK op c.line

def check (R : Rd) (p : Path) (X : FRC) (old : Cache) : Option Bool × Cache :=
  match p with
  | [] =>
    let result := TreeK.flattenCached ⟨X.treeOps.toList⟩ old.tree
    (some result.1.isSome,{old with tree := result.2})
  | _::_ =>
    let next := advance R.op X.asLines.opsRev old.line
    (lineCheck X.asLines (FL.orderFromState next.state),{old with line := some next})

theorem check_eq (R : Rd) (p : Path) (X : FRC) (old : Cache) (h : old.OK R.op) :
    (check R p X old).1 = PrefixClean.check R p X := by
  cases p with
  | nil =>
    simp only [check,TreeK.flattenCached_eq,PrefixClean.check]
  | cons k ks =>
    simp only [check,advance_eq R.op _ old.line h,order_eq]
    rfl

theorem check_ok (R : Rd) (p : Path) (X : FRC) (old : Cache) (h : old.OK R.op) :
    (check R p X old).2.OK R.op := by
  cases p with
  | nil => exact h
  | cons k ks => exact advance_ok R.op _ old.line h


def trace (cache : KeyCache) (R : Rd) (p : Path) (ws : Std.HashSet ChangeId) :
    List ChangeId → FRC → Bool → Array Bool → Cache → Option (Array Bool)
  | [],_,_,out,_ => some out
  | i::is,X,old,out,memo =>
    if ws.contains i then
      let Y := snapshotOwnKeys cache R i p X
      let checked := check R p Y memo
      checked.1.bind fun b => trace cache R p ws is Y b (out.push b) checked.2
    else trace cache R p ws is X old (out.push old) memo

theorem trace_eq (cache : KeyCache) (R : Rd) (p : Path) (ws : Std.HashSet ChangeId) :
    ∀ (xs : List ChangeId) (X : FRC) (old : Bool) (out : Array Bool) (memo : Cache),
      memo.OK R.op → trace cache R p ws xs X old out memo =
        PrefixClean.traceGo cache R p ws xs X old out := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons i xs ih =>
    intro X old out memo hm
    simp only [trace,PrefixClean.traceGo,PrefixClean.next]
    split
    · next hw =>
      rw [← check_eq R p _ memo hm]
      cases hc : (check R p (snapshotOwnKeys cache R i p X) memo).1 with
      | none => rfl
      | some b =>
        simp only [Option.map_some,bind,Option.bind_some]
        exact ih _ _ _ _ (check_ok R p _ memo hm)
    · next hw =>
      exact ih X old _ memo hm

def keyTrace (cache : KeyCache) (R : Rd) (p : Path) : Option (Array Bool) :=
  trace cache R p (Std.HashSet.ofList (R.writers p)) R.main.toList (FRC.empty p) true #[] {}

theorem keyTrace_eq (cache : KeyCache) (R : Rd) (p : Path) :
    keyTrace cache R p = PrefixClean.keyTrace cache R p := by
  exact trace_eq cache R p _ _ _ _ _ {} (fun _ h => by cases h)

def collect (cache : KeyCache) (R : Rd) : List Path → Array Bool → Option (Array Bool)
  | [],out => some out
  | p::ps,out => do
    let bits ← keyTrace cache R p
    collect cache R ps (ColdBad.join R.main.size out (ColdBad.marked R p bits))

theorem collect_eq (cache : KeyCache) (R : Rd) : ∀ (ps : List Path) (out : Array Bool),
    collect cache R ps out = ColdBad.collect cache R ps out := by
  intro ps
  induction ps with
  | nil => intros; rfl
  | cons p ps ih =>
    intro out
    simp only [collect,ColdBad.collect,keyTrace_eq]
    cases PrefixClean.keyTrace cache R p <;> simp only [bind,Option.bind] <;> try rfl
    exact ih _

def flags (cache : KeyCache) (R : Rd) : Option (Array Bool) :=
  collect cache R (ColdBad.keys cache R) (Array.replicate R.main.size false)

theorem flags_eq (cache : KeyCache) (R : Rd) : flags cache R = ColdBad.flags cache R :=
  collect_eq cache R _ _

def cold (cache : KeyCache) (R : Rd) : Option (List (ChangeId × List Flag)) := do
  unless ColdRows.mainOK cache R do none
  let bad ← flags cache R
  pure (ColdRows.rows R bad)

theorem cold_eq (cache : KeyCache) (R : Rd) : cold cache R = ColdRows.cold cache R := by
  simp only [cold,ColdRows.cold,flags_eq]

#print axioms step_sim
#print axioms fold_sim
#print axioms order_eq
#print axioms advance_eq
#print axioms advance_ok
#print axioms check_eq
#print axioms check_ok
#print axioms trace_eq
#print axioms keyTrace_eq
#print axioms collect_eq
#print axioms flags_eq
#print axioms cold_eq
end Mochi.Foot.ConflictsCold
