import Mochi.Remote.StatusRefs
import Mochi.Remote.LoadedStatus
import Mochi.Remote.StatusInput

/-! The compact status route keeps an exact canonical basis. Its agreement
premise is explicit: the I/O shell obtains it from the pinned snapshot. -/
namespace Mochi.Remote.StatusBasis
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

def plan (n : Nat) (basis : WorkspaceB) (j : Bool) (ws : String) (files : WorkspaceB) : Plan :=
  ReplanMemo.actsPlan (statusReport j ws n
    (Agent.LoadedStatus.diff (mkWorkspaceB (files.filter fun (p, _) => !p.contains ".mochi")) basis) [])

theorem plan_eq (n : Nat) (basis : WorkspaceB) (j : Bool) (ws : String) (inp : InputB)
    (S : SnapT) (st : FState) (hs : S.st = .ok st)
    (hb : Base.parse inp.base.toList = some (.change n))
    (hm : st.mainSet.contains n = true)
    (hw : viewFilesBA (st.changeView n) = some basis) :
    plan n basis j ws inp.files = LoadedStatus.plan j ws inp S := by
  simp only [LoadedStatus.plan, hs, Agent.LoadedStatus.run, hb, hm, hw,
    ↓reduceIte, plan]

theorem full_plan_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now n : Nat) (basis : WorkspaceB)
    (j : Bool) (ws : String) (inp : InputB) (S : SnapT) (st : FState)
    (hs : S.st = .ok st) (hb : Base.parse inp.base.toList = some (.change n))
    (hm : st.mainSet.contains n = true) (hw : viewFilesBA (st.changeView n) = some basis) :
    plan n basis j ws inp.files = mkOfResolveCT prov rows kept tab now (.agent (.status ws j) inp) S := by
  rw [plan_eq n basis j ws inp S st hs hb hm hw]
  exact LoadedStatus.plan_eq prov rows kept tab now j ws inp S

/-- No ordering, uniqueness, content-hash or well-formed-workspace assumption is
needed to reconstruct exactly the files the original client sent. -/
theorem request_roundtrip (basis files : WorkspaceB) :
    StatusRefs.unpack basis (StatusRefs.pack basis files) = some files := StatusRefs.unpack_pack basis files

/-- The cached dictionary can name an older immutable change than the actual
workspace base. Its only premise is byte-for-byte dictionary agreement; no
hash-injectivity, path uniqueness, ordering or clean-workspace premise. -/
theorem referenced_plan_eq (dict : WorkspaceB) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option TabI)
    (now n : Nat) (basis : WorkspaceB) (j : Bool) (ws : String) (inp : InputB)
    (S : SnapT) (st : FState) (hs : S.st = .ok st)
    (hb : Base.parse inp.base.toList = some (.change n))
    (hm : st.mainSet.contains n = true) (hw : viewFilesBA (st.changeView n) = some basis) :
    (StatusRefs.unpack dict (StatusRefs.pack dict inp.files)).map (plan n basis j ws) =
      some (mkOfResolveCT prov rows kept tab now (.agent (.status ws j) inp) S) := by
  rw [StatusRefs.unpack_pack]
  exact congrArg some (full_plan_eq prov rows kept tab now n basis j ws inp S st hs hb hm hw)

#print axioms plan_eq
#print axioms full_plan_eq
#print axioms request_roundtrip
#print axioms referenced_plan_eq
end Mochi.Remote.StatusBasis
