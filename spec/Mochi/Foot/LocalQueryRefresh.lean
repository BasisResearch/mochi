import Mochi.Foot.TreeQueryRefresh
import Mochi.Foot.LocalRefreshViews

namespace Mochi.Foot.LocalQueryRefresh
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Foot.TreeReadMap
set_option maxHeartbeats 2000000

theorem readPlan_clean (R : Rd) (inp : Input) (files : WorkspaceB) (ws : String) (n h : Nat)
    (hh : undecidedRd R (some h) [] = []) (acts : List Action) :
    RefreshRd.readPlan R inp files ws n h acts = actionsPlan acts := by
  have he : RefreshRd.postSidesRd R inp files ws n h = id := by
    funext xs
    simp only [RefreshRd.postSidesRd,hh,List.isEmpty_nil,ite_true]
    split <;> rfl
  unfold RefreshRd.readPlan
  rw [he]
  generalize actionsPlan acts = p
  cases p with
  | mk b s r => cases r <;> rfl

/-- The caller already checked both historical views for unresolved files. -/
def singlePlan (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) (n h : Nat) : Option Plan :=
  if (splitPath (wsDir ws)).contains ".mochi" then none else
  if !R.main.contains n then none else
  (RefreshByteViews.singleClean R rows {PreviewRd.replyInput inp with now}
    inp.files json ws n h).map actionsPlan

theorem singlePlan_eq (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) (n h : Nat)
    (hb : Base.parse inp.base.toList = some (.change n)) (hf : frontierRd R = [h])
    (hn : undecidedRd R (some n) [] = []) (hh : undecidedRd R (some h) [] = []) :
    singlePlan R rows now ws json inp n h = RefreshByteViews.tryPlan R rows now ws json inp := by
  simp only [singlePlan,RefreshByteViews.tryPlan,hb,RefreshByteViews.routeAll,hf,
    RefreshByteViews.singleAny,hn,hh,List.isEmpty_nil,Bool.not_true,Bool.false_or,ite_false]
  have he : RefreshRd.readPlan R {PreviewRd.replyInput inp with now} inp.files ws n h = actionsPlan :=
    funext (readPlan_clean R _ inp.files ws n h hh)
  rw [he]
  rfl

def flatPlan (tn th : TabI) (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) (n h : Nat) : Option Plan :=
  if (splitPath (wsDir ws)).contains ".mochi" then none else
  if !R.main.contains n then none else
  (LocalRefreshViews.singleClean tn th R rows {PreviewRd.replyInput inp with now}
    inp.files json ws n h).map actionsPlan

theorem flatPlan_eq (tn th : TabI) (R rows now ws json inp n h)
    (hn : LocalFlatRead.Exact R tn) (hh : LocalFlatRead.Exact R th) :
    flatPlan tn th R rows now ws json inp n h = singlePlan R rows now ws json inp n h := by
  simp only [flatPlan,singlePlan,LocalRefreshViews.singleClean_eq tn th _ _ _ _ _ _ _ _ hn hh]

@[noinline] def refresh (cache : KeyCache) (N : Rd) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (ws : String) (json : Bool)
    (inp : InputB) (S : RdMachine.SnapF) (D : StoreRd) : Plan :=
  let req := ReqB.agent (.refresh ws json) inp
  let fallback := Thunk.mk fun _ => LocalRefreshResolveStream.inner cache prov rows now req S
  match rows with
  | none => fallback.get
  | some rs =>
    if prov && cachedGate cache N then
      match RefreshRd.early N (.refresh ws json) inp.base.toList with
      | some _ => fallback.get
      | none =>
        match Base.parse inp.base.toList with
        | some (.change n) =>
          match frontierRd N with
          | [h] =>
            let tn := buildFlatTab N n
            let th := buildFlatTab N h
            if (undecidedTab (some tn) N (some n) []).isEmpty &&
                (undecidedTab (some th) N (some h) []).isEmpty then
              match flatPlan tn th N rs now ws json inp n h with
              | none => fallback.get
              | some p =>
                if admitRd D (TreeGate.checkedReqB req) (RepairGate.baseReqB req) p then p
                else LocalLand.inner none cache prov rows now req S
            else fallback.get
          | _ => fallback.get
        | _ => fallback.get
    else fallback.get

theorem refresh_eq {D : StoreRd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId D.reads)
    (B : TreePastSafe.KeyBound index st.nextId) (cache : KeyCache)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) (S : RdMachine.SnapF) (hS : S.rd = .ok D) :
    refresh cache (reader (TreePastSafe.retain index) D.reads) prov rows now ws json inp S D =
      LocalRefreshResolveStream.inner cache prov rows now (.agent (.refresh ws json) inp) S := by
  let g := TreePastSafe.retain index
  have V := TreePastSafe.valid H
  have hg : cachedGate cache (reader g D.reads) = cachedGate cache D.reads := rfl
  have hearly : RefreshRd.early (reader g D.reads) (.refresh ws json) inp.base.toList =
      RefreshRd.early D.reads (.refresh ws json) inp.base.toList := rfl
  have hfront : frontierRd (reader g D.reads) = frontierRd D.reads := rfl
  dsimp only [g] at hg hearly hfront
  unfold refresh
  dsimp only
  simp only [LocalRefreshViews.undecided_eq _ _ (LocalFlatRead.build_exact _ _),
    flatPlan_eq _ _ _ _ _ _ _ _ _ _ (LocalFlatRead.build_exact _ _) (LocalFlatRead.build_exact _ _)]
  cases rows with
  | none => rfl
  | some rs =>
    simp only [hg,hearly,hfront,TreeQueryRefresh.undecided (TreePastSafe.retain index) D.reads V]
    split
    · cases he : RefreshRd.early D.reads (.refresh ws json) inp.base.toList with
      | some a => simp only [he,Thunk.get]
      | none =>
        try simp only [he]
        cases hb : Base.parse inp.base.toList with
        | none => rfl
        | some b =>
          cases b with
          | head ds => rfl
          | change n =>
            cases hf : frontierRd D.reads with
            | nil => rfl
            | cons h hs =>
              cases hs with
              | cons h' hs' => rfl
              | nil =>
                try simp only
                split
                · next hclean =>
                  have hc : (undecidedRd D.reads (some n) []).isEmpty = true ∧
                      (undecidedRd D.reads (some h) []).isEmpty = true := by
                    simpa only [Bool.and_eq_true] using hclean
                  have hcn : undecidedRd (reader (TreePastSafe.retain index) D.reads) (some n) [] = [] :=
                    (TreeQueryRefresh.undecided (TreePastSafe.retain index) D.reads V _ _).trans (List.isEmpty_iff.mp hc.1)
                  have hch : undecidedRd (reader (TreePastSafe.retain index) D.reads) (some h) [] = [] :=
                    (TreeQueryRefresh.undecided (TreePastSafe.retain index) D.reads V _ _).trans (List.isEmpty_iff.mp hc.2)
                  rw [singlePlan_eq _ rs now ws json inp n h hb (hfront.trans hf) hcn hch]
                  rw [TreeQueryRefresh.tryPlan_single I hD.reads index H B rs now ws json inp n h hb hf
                    (List.isEmpty_iff.mp hc.1) (List.isEmpty_iff.mp hc.2)]
                  cases hp : RefreshByteViews.tryPlan D.reads rs now ws json inp with
                  | none => rfl
                  | some p =>
                    have hold : LocalResolveKeys.plan cache prov (some rs) now D.reads
                        (.agent (.refresh ws json) inp) ⟨S.bytes,S.l,.ok default⟩ = p := by
                      simp only [LocalResolveKeys.plan,he,RefreshByteViews.rrPlan,hp]
                      simp_all only [ite_true]
                    simp only [LocalRefreshResolveStream.inner,hS,LocalRefreshResolveStream.attempt,
                      refreshReadStore_eq I hD inp,hold]
                · rfl
    · rfl

#print axioms refresh_eq
end Mochi.Foot.LocalQueryRefresh
