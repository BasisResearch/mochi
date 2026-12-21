import Mochi.Foot.RetreatTab
import Mochi.Foot.P4TabRead

/-! A mapped writer reads its numbered base several times. Share one line index
across these reads. A linear suffix only requires re-reading keys it wrote.
Across forks and merges build the base once from its own snapshot. -/
namespace Mochi.Foot.LandBase
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def table (t : TabI) (cache : KeyCache) (R : Rd) (n : Nat) : TabI :=
  if t.c == n || !R.main.contains n then t else
  match retreat cache R n with
  | some fr => if fr.last == t.c then retreatTab R fr.writes t n else buildFlatTab R n
  | none => buildFlatTab R n

theorem table_ok {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (t : TabI) (ht : t.OK st) (cache : KeyCache) (hc : cache.Valid R) (n : Nat) :
    (table t cache R n).OK st := by
  have hb : (buildFlatTab R n).OK st := by
    rw [buildFlatTab_eq I hR]
    exact TabI.build_ok st n
  unfold table
  split
  · exact ht
  · cases h : retreat cache R n with
    | none => exact hb
    | some fr =>
      dsimp only
      split
      · next he =>
        refine retreatTab_ok I hR ht fr.writes n ?_
        intro p hp
        rw [← eq_of_beq he]
        exact retreat_sound hl I hR cache hc n fr h p hp
      · exact hb

def select (tab : Option TabI) (cache : KeyCache) (S : RdMachine.SnapF)
    (inp : InputB) : Option TabI :=
  match tab, S.rd, Base.parse inp.base.toList with
  | some t, .ok D, some (.change n) => some (table t cache D.reads n)
  | _, _, _ => tab

theorem select_ok (tab cache S T inp)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab)
    (st) (hs : T.st = .ok st) : TabIFor st (select tab cache S inp) := by
  cases tab with
  | none => exact ht st hs
  | some t =>
    cases hd : S.rd with
    | error e => simpa only [select,hd] using ht st hs
    | ok D =>
      have hD := h.2.2.2.1
      rw [hd,hs] at hD
      simp only [select,hd]
      cases Base.parse inp.base.toList with
      | none => exact ht st hs
      | some b =>
        cases b with
        | head fr => exact ht st hs
        | change n =>
          intro u hu
          cases hu
          exact table_ok (h.2.2.2.2 st hs) (I st hs) hD.reads t (ht st hs t rfl) cache (hc D hd) n

/-- If the base really is the head, declaration reconciliation has two
identical inputs. Being last in the log alone would be insufficient. -/
def p4 (tab : Option TabI) (R : Rd) (files : WorkspaceB) (base : Option ChangeId) :
    WorkspaceB × List (List String × String) :=
  if R.headIs == base then (files, []) else P4TabRead.on tab R files base

theorem p4_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (files base) :
    p4 tab R files base = P4TabRead.on tab R files base := by
  unfold p4
  split
  · next he =>
    rw [P4TabRead.on_eq tab I hR ht]
    cases base with
    | none => rfl
    | some i =>
      obtain ⟨hm,hs⟩ := I.headIs i (hR.headIs.symm.trans (eq_of_beq he))
      have same : R.snap i = R.head := funext fun p =>
        (hR.snap i hm p).trans ((hs p).symm.trans (hR.head p).symm)
      simp only [p4OnRd]
      split
      · rw [same]
        have step (x) : p4StepRd R R.head R.head (viewLiveRd R.head) (viewLiveRd R.head) x =
            (x, []) := by
          unfold p4StepRd
          dsimp only
          split
          · rfl
          · cases linesAtLRd R R.head (viewLiveRd R.head) x.1 <;> simp
        unfold p4RebaseRd
        induction files with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons, step, List.flatMap_cons, List.nil_append, Prod.mk.injEq] at ih ⊢
          rw [← ih.1, ← ih.2]
          exact ⟨rfl, rfl⟩
      · rfl
  · rfl

#print axioms table_ok
#print axioms select_ok
#print axioms p4_eq
end Mochi.Foot.LandBase

