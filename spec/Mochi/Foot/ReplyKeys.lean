import Mochi.Foot.RetryKeys
import Mochi.Foot.Reply
import Mochi.Foot.ReplyEarly
import Mochi.Foot.DeclTouched
namespace Mochi.Foot.ReplyRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

theorem thinEdit_key (ed : CEdit) : (Mochi.Forge.Thin.thinEdit ed).path = ed.key := by
  cases ed <;> rfl

theorem thinWrites (o : CObj) : (Mochi.Forge.Thin.expandT o).writes = o.edits.map (·.key) := by
  simp only [Mochi.Forge.Thin.expandT,Change.writes,List.map_map]
  congr 1
  funext ed
  cases ed <;> rfl

def pastKeys (cache : KeyCache) (R : Rd) (c : ChangeId) : Option (Std.HashSet ChangeId) :=
  let deps := cachedDeps cache R
  if ordGo deps {} R.storeOrder.toList then some (pastOf deps R.storeOrder.toList c) else none

theorem pastKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) : pastKeys cache R = pastQ R := by
  funext c
  rw [pastKeys,cachedDeps_eq cache R h]
  rfl

def writtenKeys (cache : KeyCache) (R : Rd) (q : Nat → Bool) : List Nat :=
  let ms := Std.HashSet.ofList R.main.toList
  dedupH (R.storeOrder.toList.flatMap fun i => match readKeysCache R.obj cache i with
    | none => []
    | some m => if ms.contains m.id then ((expandWriteRuns m.writes).filterMap keyInode).filter q else [])

theorem writtenKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) (q) : writtenKeys cache R q = written R q := by
  unfold writtenKeys written flatScan
  rw [KeyCache.read_eq cache R h]
  dsimp only
  congr 1
  apply Mochi.Impl.Fast.flatMap_congr'
  intro i hi
  cases ho : R.obj i <;> simp only [Option.map_none,Option.map_some,changeKeys,expandWriteRuns_eq,thinWrites,Mochi.Forge.Thin.expandT,Change.writes,List.map_map,Function.comp_def,thinEdit_key] <;> rfl

def droppedOnKeys (cache : KeyCache) (R : Rd) (q : Nat → Bool) : List (Nat × List ChangeId) :=
  (writtenKeys cache R q).filterMap fun f =>
    if gone (src R []) f then match droppedBy R f with | [] => none | cs => some (f,cs) else none

theorem droppedOnKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) (q) :
    droppedOnKeys cache R q = droppedOn R q := by
  rw [droppedOnKeys,writtenKeys_eq cache R h]
  rfl

/-- Share the change's own-key and removal sets across all written files. -/
def droppedOwnKeys (cache : KeyCache) (R : Rd) (c : Change Mochi.Impl.R) :
    List (Nat × List ChangeId) :=
  let written : Std.HashSet Path := Std.HashSet.ofList c.writes
  let removed : Std.HashSet Nat := Std.HashSet.ofList (rmInodes c)
  droppedOnKeys cache R fun f => written.contains (fileKey f) || removed.contains f

theorem droppedOwnKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) (c : Change Mochi.Impl.R) :
    droppedOwnKeys cache R c = droppedOn R (ownInode c) := by
  rw [droppedOwnKeys, droppedOnKeys_eq cache R h, ← ownInode_sets]
end Mochi.Foot.ReplyRd
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge Mochi.Forge.Json
@[nospecialize] def replyKeys (cache : KeyCache) (R2 : Rd) (inp : Input) (json : Bool) (ws : String) (dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  landingReply R2 inp json ws dir cid extra dropped retry rep with c P =>
    ReplyRd.pastKeys cache R2 c.id,
    ReplyRd.declReadsV (ReplyRd.view R2 (some c.id)) c (spanWith (ReplyRd.spanTabW R2 (ReplyRd.view R2 (some c.id)) c P)),
    ReplyRd.droppedOwnKeys cache R2 c

theorem replyKeys_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R)
    (inp json ws dir cid extra dropped retry rep) :
    replyKeys cache R inp json ws dir cid extra dropped retry rep =
      replyF R inp json ws dir cid extra dropped retry rep := by
  simp only [replyKeys,replyF,ReplyRd.pastKeys_eq cache R h,ReplyRd.droppedOwnKeys_eq cache R h]
  rfl
#print axioms replyKeys_eq
end Mochi.Foot
