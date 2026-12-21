import Mochi.Foot.TreeReadMapActions
import Mochi.Foot.TreePastSafe

namespace Mochi.Foot.TreeReadMap
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Forge.HeadTree

theorem flatRetryView (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (tab : Option TabI) (on : Option ChangeId) :
    UFlatRetry.view tab (reader g R) on = UFlatRetry.view tab R on := by
  have K := base_keeps V on
  simp only [UFlatRetry.view,baseGet,get_treeOps,TreePastCut.lenientTree_map K,
    liveFiles_map K.id K.raw,fileLinesTab_map,sides]

theorem flatRetryGo (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (tab : Option TabI) (keys : Nat → Option ChangeKeys) (ag it : String)
    (b : Base) (W : WorkspaceB) (xs : List ChangeId) :
    UFlatRetry.go tab keys (reader g R) ag it b W xs = UFlatRetry.go tab keys R ag it b W xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [UFlatRetry.go,flatRetryView g R V,ih]

theorem flatRetry (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (tab : Option TabI) (cache : KeyCache) (ag it : String) (b : Base) (files : WorkspaceB) :
    UFlatRetry.retry tab cache (reader g R) ag it b files = UFlatRetry.retry tab cache R ag it b files := by
  exact flatRetryGo g R V tab _ ag it b _ _

/-- **The mode ops a landing would add are the same through the mapped reader**
(C27-R-modes-land): the map keeps every op's id and raw, which is all the mode step
reads -- the tree's own modes (`modeOf`), its places (`lenientTree`) and its live files. -/
theorem modeOpsRd (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (inp : Input) :
    PreviewRd.modeOpsRd (reader g R) inp = PreviewRd.modeOpsRd R inp := by
  have K := V.1
  unfold PreviewRd.modeOpsRd
  split
  · rfl
  · dsimp only
    simp only [reader, get_treeOps, TreePastCut.lenientTree_map K, liveFiles_map K.id K.raw,
      Agent.modeOpsFor, TreePastCut.modeOf_map K]

theorem modeEditsRd (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (inp : Input) :
    PreviewRd.modeEditsRd (reader g R) inp = PreviewRd.modeEditsRd R inp := by
  unfold PreviewRd.modeEditsRd
  rw [modeOpsRd g R V]
  have hm : (reader g R).main = R.main := rfl
  rw [hm]
  have K := V.1
  have prior : modePrior (((reader g R).head treePath).treeOps.toList) =
      modePrior (R.head treePath).treeOps.toList := by
    funext modes raw
    simp only [modePrior, reader, get_treeOps, TreePastCut.lenientTree_map K,
      liveFiles_map K.id K.raw]
  rw [prior]
  unfold editedModes
  split
  · rfl
  · cases Base.parse inp.base with
    | none => rfl
    | some b =>
      cases b with
      | head fr => rfl
      | change n =>
        cases R.main.back? with
        | none => rfl
        | some c =>
          simp only [reader, get_treeOps, TreePastCut.lenientTree_map (V.2 c),
            modeEdit, TreePastCut.modeOf_map (V.2 n)]

#print axioms modeEditsRd


theorem landCertified (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (tab : Option TabI) (cache : KeyCache) (o : CObj) (inp : Input)
    (json : Bool) (ws dir : String) (on : Option ChangeId)
    (dropped : List (List String × String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ R, NativeThin.ExtraThin (extra R))
    (he : extra (reader g R) = extra R) :
    ReplyTabPlan.landCertified tab cache (reader g R) o inp json ws dir on dropped extra h =
      ReplyTabPlan.landCertified tab cache R o inp json ws dir on dropped extra h := by
  unfold ReplyTabPlan.landCertified
  rw [report g R V,he]
  cases NativeThin.report cache R o.id with
  | error e => rfl
  | ok x =>
    rcases x with ⟨c,r⟩
    simp only [replyDirect g R V]

theorem patch_root (R : Rd) (la : List (Nat × ChangeId)) :
    (UntouchedRd.patch R la)[treePath]? = none := by
  apply Std.HashMap.getElem?_ofList_of_contains_eq_false
  apply Bool.eq_false_iff.mpr
  intro hm
  obtain ⟨p,hp,hp0⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
  obtain ⟨a,_,ha⟩ := List.mem_map.mp hp
  have : fileKey a.1 = treePath := by simpa [← ha] using hp0
  cases this

end Mochi.Foot.TreeReadMap
