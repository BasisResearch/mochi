import Mochi.Foot.ResolveAdmission

/-! Share the existing request-local root reader with refresh. -/
set_option autoImplicit false

namespace Mochi.Diag.RefreshRoots
open Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot
open Mochi.Remote

def refreshRootSnapshot (cache : KeyCache) (inp : Mochi.Remote.InputB) (S : Mochi.Remote.RdMachine.SnapF) : Mochi.Remote.RdMachine.SnapF :=
  {S with rd := S.rd.map (resolveSharedRootStore cache inp)}

theorem refreshRootSnapshot_eq (cache inp S T) (h : Mochi.Remote.RdMachine.RelF2 S T) (I : Mochi.Remote.InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    refreshRootSnapshot cache inp S = S := by
  obtain ⟨ho,hot,hlog,hreads,hload⟩ := h
  cases hr : S.rd with
  | error e => simp only [refreshRootSnapshot,hr,Except.map]; cases S; simp_all
  | ok D =>
    cases hs : T.st with
    | error e => rw [hr,hs] at hreads; exact hreads.elim
    | ok st =>
      rw [hr,hs] at hreads
      simp only [refreshRootSnapshot,hr,Except.map,
        resolveSharedRootStore_eq (hload st hs) (I st hs) hreads cache (hc D hr)]
      cases S
      simp_all

def planRefreshRoots (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : Mochi.Remote.ReqB) (S : Mochi.Remote.RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.refresh ..) inp =>
    planResolveSharedAdmission tab cache prov rows now req (refreshRootSnapshot cache inp S)
  | _ => planResolveSharedAdmission tab cache prov rows now req S

theorem planRefreshRoots_eq (tab cache prov rows now req S T)
    (h : Mochi.Remote.RdMachine.RelF2 S T) (I : Mochi.Remote.InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads) :
    planRefreshRoots tab cache prov rows now req S =
      planResolveSharedAdmission tab cache prov rows now req S := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> try rfl
    simp only [planRefreshRoots,refreshRootSnapshot_eq cache inp S T h I hc]

theorem planRefreshRoots_sound (tab cache prov rows now req S T)
    (h : Mochi.Remote.RdMachine.RelF2 S T) (I : Mochi.Remote.InvSnap T) (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    planRefreshRoots tab cache prov rows now req S =
      RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [planRefreshRoots_eq tab cache prov rows now req S T h I hc]
  exact planResolveSharedAdmission_sound tab cache prov rows now req S T h I hc ht

#print axioms refreshRootSnapshot_eq
#print axioms planRefreshRoots_eq
#print axioms planRefreshRoots_sound
end Mochi.Diag.RefreshRoots
