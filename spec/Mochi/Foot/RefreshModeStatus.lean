import Mochi.Foot.LocalRefreshPair
import Mochi.Foot.BasisTree
import Mochi.Foot.BasisSaved

/-! The mode-preservation preflight reads only the workspace's own base, with
refresh's exact prepared source. It does not build a head-wide flat table that
is then unused for an older base. No compact query reader is asserted to agree. -/
namespace Mochi.Foot.RefreshModeStatus
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Remote Mochi.Disk

def withBasis (R : Rd) (basis : ChangeId → Option WorkspaceB) (j : Bool)
    (ws : String) (inp : InputB) : List Action :=
  match Base.parse inp.base.toList with
  | none => failA j s!"{ws} is not a workspace (no {baseFile (wsDir ws)})"
  | some (.head _) => failA j s!"{ws} is based on the head of an older mochi; make a new workspace"
  | some (.change n) =>
    if !readMainHas R n then failA j s!"change {n} has not landed" else
    match basis n with
    | some W => statusReport j ws n
        (wsDiffB (mkWorkspaceB (inp.files.filter fun (p,_) => !p.contains ".mochi")) W) []
    | none => statusV j ws inp.toInput (readMainHas R) (readSides R) (readView R)

theorem withBasis_eq (R : Rd) (basis : ChangeId → Option WorkspaceB)
    (hb : ∀ n, basis n = readFilesB R n) (j ws inp) :
    withBasis R basis j ws inp = statusB R j ws inp := by
  rw [show basis = readFilesB R from funext hb]
  rfl

/-- Compact directory observations and one shared dense line schedule, using
exactly the existing status-basis implementation and its proved equality. -/
def basis (cache : KeyCache) (R : Rd) (n : ChangeId) : Option WorkspaceB :=
  SavedBasis.basis none none (BasisTree.readerAt cache R n) n

theorem basis_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hr : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (n : ChangeId) :
    basis cache R n = readFilesB R n := by
  unfold basis
  rw [BasisTree.readerAt_eq,BasisTree.saved_eq hl I hr cache hc]
  change basisAt R n = readFilesB R n
  have hb : basisRd R n = readFilesB R n := by
    simp only [basisRd,viewFilesRd,readFilesB,readLinesA_fileLinesARd]
    rfl
  exact (basisAt_eq hr I n).trans ((basisRd_eq hr I n).symm.trans hb)

@[noinline] def actions (D : RdTables) (tm : Option Mmap) (j : Bool)
    (ws : String) (inp : InputB) : List Action :=
  let P := LocalRRPair.prepare D tm
  withBasis P.source.reads (basis P.keys P.source.reads) j ws inp

theorem actions_eq {D : RdTables} {tm : Option Mmap} {objects : Thunk ByteArray}
    {lb : ByteArray} {st : FState} (hl : FState.loadB objects.get lb = .ok st)
    (I : st.Inv) (hD : D.Written objects.get lb) (hT : TextIndexWritten D tm)
    (j : Bool) (ws : String) (inp : InputB) :
    actions D tm j ws inp = statusActs j ws inp.toInput st := by
  have hr : (LocalRRPair.prepare D tm).source.reads.Agrees st := by
    rw [LocalRRPair.prepare_eq]
    exact (LocalRRQueries.source_agrees hl I hD hT).reads
  have hc : (LocalRRPair.prepare D tm).keys.Valid (LocalRRPair.prepare D tm).source.reads := by
    rw [LocalRRPair.prepare_eq]
    exact LocalRRQueries.keys_valid D tm
  have hs := funext (readSides_eq hr I)
  have hv := funext (readView_eq hr I)
  unfold actions
  dsimp only
  rw [withBasis_eq _ _ (basis_eq hl I hr _ hc)]
  rw [statusB_eq _ j ws inp inp.now, hs, hv,
    readMainHas_eq hr I, statusV_eq]
  rfl

#print axioms withBasis_eq
#print axioms basis_eq
#print axioms actions_eq
end Mochi.Foot.RefreshModeStatus
