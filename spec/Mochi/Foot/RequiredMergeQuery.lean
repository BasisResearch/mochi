import Mochi.Foot.RequiredMerge
import Mochi.Foot.TreeQueryReader
import Mochi.Foot.TreeReadMapRefresh

/-! Policy detection needs directory queries, not the quadratic raw tree
predecessor lists. Keep its reference definition and prove this observation. -/
namespace Mochi.Foot.RequiredMerge
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge.HeadTree

theorem marker_map (g : Tree.Op → Tree.Op) (tops : List Tree.Op) (K : Keeps tops g) :
    marker (tops.map g) = marker tops := by
  simp only [marker,TreePastCut.lenientTree_map K,liveFiles_map K.id K.raw]

theorem pinnedAt_map (g : Tree.Op → Tree.Op) (R : Rd) (V : TreeReadMap.Valid g R)
    (fr : List Nat) : pinnedAt (TreeReadMap.reader g R) fr = pinnedAt R fr := by
  have hm (on) : marker (ReplyRd.view (TreeReadMap.reader g R) on).tree =
      marker (ReplyRd.view R on).tree := by
    rw [TreeRefreshMap.replyView]
    exact marker_map g _ (TreeRefreshMap.replyKeeps g R V on)
  simp only [pinnedAt,hm]

theorem pinnedAt_known (R : Rd) (fr : List Nat) :
    pinnedAt (TreeQueryReader.known R) fr = pinnedAt R fr := by
  have hm (on) : (ReplyRd.view (TreeQueryReader.known R) on).tree =
      (ReplyRd.view R on).tree := by
    cases on with
    | none => rfl
    | some i =>
      simp only [ReplyRd.view,ReplyRd.snap,TreeQueryReader.known]
      by_cases hi : R.main.contains i = true
      · simp only [hi,ite_true]
      · simp only [hi,ite_false]
        rfl
  simp only [pinnedAt,hm]

def queryRefusal (cache : KeyCache) (R : Rd) (cmd : ACmd) (base : Bytes)
    (fr : List Nat) (evidence : ByteArray) : Option Resp :=
  readRefusal (TreeQueryReader.reader cache R) cmd base fr evidence

theorem queryRefusal_eq (cache : KeyCache) {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R)
    (cmd : ACmd) (base : Bytes) (fr : List Nat) (evidence : ByteArray) :
    queryRefusal cache R cmd base fr evidence = readRefusal R cmd base fr evidence := by
  have V := TreePastSafe.valid (TreeQueryReader.known_safe I hR)
  simp only [queryRefusal,TreeQueryReader.reader_eq cache hl I hR hc,
    readRefusal,requiredAt,pinnedAt_map _ _ V,pinnedAt_known]

#print axioms marker_map
#print axioms pinnedAt_map
#print axioms pinnedAt_known
#print axioms queryRefusal_eq
end Mochi.Foot.RequiredMerge
