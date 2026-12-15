import Mochi.Hot.RefreshFilesArray
import Mochi.Remote.Wire

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.Cli Mochi.Remote

namespace SnapshotCheck
@[noinline] def reference (st : FState) (files : List (List String × Bytes))
    (on : Option ChangeId) (rd : List (List String)) : Bytes :=
  encodeResp (.acts (snapOn st files on "agent" "refresh" rd))

@[noinline] def candidate (st : FState) (files : List (List String × Bytes))
    (on : Option ChangeId) (rd : List (List String)) : Bytes :=
  encodeResp (.acts (refreshSnapA st files on "agent" "refresh" rd))

def fixtures : List (List CObj) :=
  let tree : CObj := ⟨1, [], [], ⟨"setup", "tree"⟩,
    [.tree 1 (.mk .root "f.txt" .file)], []⟩
  let edit : CObj := ⟨2, [1], [fileKey 1], ⟨"alice", "edit"⟩,
    [.line "f" ["1"] 2 (.ins .start .stop)], [(2, "alice\n".toUTF8)]⟩
  let other : CObj := ⟨3, [1], [fileKey 1], ⟨"bob", "concurrent"⟩,
    [.line "f" ["1"] 3 (.ins .start .stop)], [(3, "bob\n".toUTF8)]⟩
  let clash : CObj := ⟨4, [1], [], ⟨"setup", "clash"⟩,
    [.tree 4 (.mk .root "f.txt" .file)], []⟩
  let missing : CObj := { edit with texts := [] }
  [[], [tree], [tree, edit], [tree, edit, other], [tree, clash], [tree, missing]]

def files : List (List (List String × Bytes)) :=
  [[], [(["f.txt"], [])], [(["f.txt"], "alice\n".toUTF8.toList)],
    [(["f.txt"], "bob\n".toUTF8.toList)], [(["f.txt"], [0,255,10,13,0])],
    [(["f.txt"], [10]), (["new"], [1,2])],
    [(["f.txt"], [1]), (["f.txt"], [2])],
    [(["dir"], [1]), (["dir", "f"], [2])],
    [([".mochi", "ignored"], [1]), (["f.txt"], [2])], [([], [1])]]

end SnapshotCheck

open SnapshotCheck in
def main : IO Unit := do
  let mut cases := 0
  let mut mismatches := 0
  let mut seeds := 0
  for objs in fixtures do
    let o := objs.flatMap fun c => frame (cobjC.enc c)
    let l := writeRecords Codec.bytes (objs.flatMap fun c =>
      [.submit (objHash (cobjC.enc c)), .land c.id])
    let st ← match FState.load o l with
      | .error e => throw (IO.userError s!"fixture load: {e}")
      | .ok st => pure st
    seeds := seeds + 1
    for state in [st, { st with snaps := ∅ }] do
      for fs in files do
        for on in [none, some 0, some 1, some 2, some 999] do
          for rd in [[], [["f.txt"]], [["missing"]]] do
            cases := cases + 1
            if reference state fs on rd != candidate state fs on rd then
              mismatches := mismatches + 1
    for n in [0, 1, 2, 3, 4, 999] do
      for m in [0, 1, 2, 3, 4, 999] do
        cases := cases + 1
        if RefreshFilesArray.changed (st.changeView n) (st.changeView m) !=
            changedCaches (fileCache (st.changeView n)) (fileCache (st.changeView m)) then
          mismatches := mismatches + 1
  IO.println s!"snapshot seeds {seeds}; native cases {cases}; mismatches {mismatches}"
  if mismatches != 0 then throw (IO.userError "snapshot action mismatch")
