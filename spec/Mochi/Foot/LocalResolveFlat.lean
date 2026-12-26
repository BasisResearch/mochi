import Mochi.Foot.TreeQueryResolve
import Mochi.Foot.LocalLandQueries
import Mochi.Foot.LocalResolveSparse
import Mochi.Foot.LocalResolveReply

namespace Mochi.Foot.LocalResolveFlat
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
open Mochi.Foot.TreeReadMap
set_option maxHeartbeats 2000000

def table (N : Rd) (on : Option ChangeId) : Option TabI := on.map (buildFlatTab N)

theorem table_ok {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (g : Tree.Op → Tree.Op) (V : Valid g R) (on : Option ChangeId) :
    TabIFor st (table (reader g R) on) := by
  intro t ht
  cases on with
  | none => cases ht
  | some n =>
    simp only [table,Option.map_some,Option.some.injEq] at ht
    subst t
    rw [TreeReadMap.buildFlat g R V,buildFlatTab_eq I hR]
    exact TabI.build_ok st n

@[noinline] def checked (tab : Option TabI) (cache : KeyCache) (N : Rd) (inp : Input) (json : Bool)
    (ws dir : String) (files : WorkspaceB) (b : Base) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) (extra : PreviewRd.ReadCallback)
    (h : ∀ A, NativeThin.ExtraThin (extra A)) : Option (List Action × CObj) :=
  let pr := P4TabRead.on tab N files on
  if !wfB (mkWorkspaceB pr.1).paths then none else
  if on.any (fun i => !N.main.contains i) then none else
  let o := SnapshotArrays.snapshot tab N {} (mkWorkspaceB pr.1) on ag it rd
  if N.hasObj (objHash (cobjC.enc o)) then none else
  let A := WriteTreeMemo.reader (PreviewRd.result N o) o.id
  let added := cache.add o
  let stored := LocalResolveReply.landCertified added A o inp json ws dir on pr.2 extra h
  if stored.2 then
    if !(PreviewRd.modeEditsRd A inp).isEmpty then none else
    if RetryRd.findKeys added A ag it b files == some (some o.id) then some (stored.1,o) else none
  else none

theorem checked_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (g : Tree.Op → Tree.Op) (V : Valid g R) (tab : Option TabI) (ht : TabIFor st tab)
    (cache : KeyCache) (inp : Input) (json : Bool) (ws dir : String) (files : WorkspaceB)
    (b : Base) (on : Option ChangeId) (ag it : String) (rd : List (List String))
    (extra : PreviewRd.ReadCallback) (h : ∀ A, NativeThin.ExtraThin (extra A)) :
    checked tab cache (reader g R) inp json ws dir files b on ag it rd extra h =
      TreeQueryResolve.checked cache (reader g R) inp json ws dir files b on ag it rd extra h := by
  have hp : P4TabRead.on tab (reader g R) files on = P4TabRead.on none (reader g R) files on := by
    rw [TreeReadMap.p4On g R V tab,TreeReadMap.p4On g R V none]
    simp only [P4TabRead.on_eq tab I hR ht,P4TabRead.on_eq none I hR (tabIFor_none st)]
  have hs (W : WorkspaceB) :
      SnapshotArrays.snapshot tab (reader g R) {} W on ag it rd =
        SnapshotArrays.snapshot none (reader g R) {} W on ag it rd := by
    rw [TreeReadMap.snapshot g R V tab {} (by simp),TreeReadMap.snapshot g R V none {} (by simp),
      SnapshotArrays.snapshot_eq,SnapshotArrays.snapshot_eq,
      PatchFlatLand.snapshot_plain_eq tab I hR ht,
      PatchFlatLand.snapshot_plain_eq none I hR (tabIFor_none st)]
  unfold checked TreeQueryResolve.checked
  simp only [LocalResolveReply.landCertified_eq,hp,hs]

theorem sparse_thin (N : Rd) (rows : List (ChangeId × List Flag)) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (ids : List String) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) :
    ∀ A, NativeThin.ExtraThin (LocalResolveSparse.callback N rows inp files json ws ids gr fc un mg A) := by
  rw [LocalResolveSparse.callback_eq]
  exact LocalResolveKeys.callback_thin N rows inp files json ws ids gr fc un mg

@[noinline] def actsWith (getTab : Option ChangeId → Option TabI) (cache : KeyCache) (N : Rd) (rows : List (ChangeId × List Flag))
    (inp : Input) (files : WorkspaceB) (ids : List String) (ws it : String)
    (rd : List (List String)) (json : Bool) : Option (List Action × Option CObj) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    let rit := ResolveRd.intent it ids
    match RetryRd.findKeys cache N (wsId ws) rit b files with
    | some none =>
      ResolveContext.validate ids (LocalResolveSparse.items ids N rows) (fun e => some (failA json e,none)) fun _ =>
        if !(baseOnRd N b).2 then
          some (failA json "main has moved since this workspace was checked out from the head; make a new workspace",none)
        else
          let rd := rd ++ parseReads inp.reads
          let on := (baseOnRd N b).1
          let tab := getTab on
          let gr := WriteReadCache.graphA tab N inp files on rd
          let fs := WriteReadCache.fields tab N on files
          let us := undecidedTab tab N on ids
          if !us.isEmpty then some (failA json (undecidedMsg us),none) else
          (checked tab cache N inp json (wsId ws) dir files b on (wsId ws) rit (rd ++ gr)
            (LocalResolveSparse.callback N rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)
            (sparse_thin N rows inp files json (wsId ws) ids gr fs.1 fs.2.1 fs.2.2)).map
              fun (a,o) => (a,some o)
    | _ => none

theorem actsWith_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (g : Tree.Op → Tree.Op) (V : Valid g R)
    (getTab : Option ChangeId → Option TabI) (ht : ∀ on, TabIFor st (getTab on))
    (cache : KeyCache) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (ids : List String) (ws it : String) (rd : List (List String)) (json : Bool) :
    actsWith getTab cache (reader g R) rows inp files ids ws it rd json =
      TreeQueryResolve.acts cache (reader g R) rows inp files ids ws it rd json := by
  have hg (on rd) : WriteReadCache.graphA (getTab on) (reader g R) inp files on rd =
      WriteReadCache.graphA none (reader g R) inp files on rd := by
    rw [TreeReadMap.graph g R V (getTab on),TreeReadMap.graph g R V none]
    simp only [WriteReadCache.graphA_eq (getTab on) I hR (ht on),
      WriteReadCache.graphA_eq none I hR (tabIFor_none st)]
  have hf (on) : WriteReadCache.fields (getTab on) (reader g R) on files =
      WriteReadCache.fields none (reader g R) on files := by
    rw [TreeReadMap.fields g R V (getTab on),TreeReadMap.fields g R V none]
    simp only [WriteReadCache.fields_eq (getTab on) I hR (ht on),
      WriteReadCache.fields_eq none I hR (tabIFor_none st)]
  have hu (on) : undecidedTab (getTab on) (reader g R) on ids =
      undecidedTab none (reader g R) on ids := by
    rw [TreeReadMap.undecided g R V,TreeReadMap.undecided g R V]
    simp only [undecidedTab_eq (getTab on) I hR (ht on),
      undecidedTab_eq none I hR (tabIFor_none st)]
  unfold actsWith TreeQueryResolve.acts
  simp only [LocalResolveSparse.items_eq,LocalResolveSparse.callback_eq,hg,hf,hu,checked_eq I hR g V _ (ht _)]
  rfl

@[noinline] def acts (cache : KeyCache) (N : Rd) (rows : List (ChangeId × List Flag))
    (inp : Input) (files : WorkspaceB) (ids : List String) (ws it : String)
    (rd : List (List String)) (json : Bool) : Option (List Action × Option CObj) :=
  actsWith (table N) cache N rows inp files ids ws it rd json

theorem acts_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (g : Tree.Op → Tree.Op) (V : Valid g R)
    (cache rows inp files ids ws it rd json) :
    acts cache (reader g R) rows inp files ids ws it rd json =
      TreeQueryResolve.acts cache (reader g R) rows inp files ids ws it rd json :=
  actsWith_eq I hR g V _ (table_ok I hR g V) cache rows inp files ids ws it rd json

#print axioms acts_eq
end Mochi.Foot.LocalResolveFlat
