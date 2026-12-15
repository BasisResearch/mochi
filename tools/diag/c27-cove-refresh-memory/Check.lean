import Reference
import Mochi.Remote.RefreshCheckoutB
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Impl.Cli Mochi.Remote
namespace RefreshMemoryCheck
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
  let rewrite : CObj := ⟨3, [2], [], ⟨"alice", "same bytes, new line id"⟩,
    [.line "f" ["1"] 3 (.del 2), .line "f" ["1"] 4 (.ins .start .stop)],
    [(4, "alice\n".toUTF8)]⟩
  let replace : CObj := ⟨3, [2], [], ⟨"alice", "same bytes, new inode"⟩,
    [.tree 3 (.rm 1), .tree 4 (.mk .root "f.txt" .file),
      .line "f" ["4"] 5 (.ins .start .stop)], [(5, "alice\n".toUTF8)]⟩
  [[], [tree], [tree, edit], [tree, edit, other], [tree, clash], [tree, missing],
    [tree, edit, rewrite], [tree, edit, replace]]

def files : List (List (List String × Bytes)) :=
  [[], [(["f.txt"], [])], [(["f.txt"], "alice\n".toUTF8.toList)],
    [(["f.txt"], "bob\n".toUTF8.toList)], [(["f.txt"], [0,255,10,13,0])],
    [(["f.txt"], [10]), (["new"], [1,2])],
    [(["f.txt"], [1]), (["f.txt"], [2])],
    [(["dir"], [1]), (["dir", "f"], [2])],
    [([".mochi", "ignored"], [1]), (["f.txt"], [2])], [([], [1])]]


@[noinline] def candidate (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (ws : String) (json : Bool) (i : InputB) (S : SnapT) : Bytes :=
  encodePlan (mkOfRefreshCheckoutB prov rows none none now (.agent (.refresh ws json) i) S)
end RefreshMemoryCheck
open RefreshMemoryCheck in
def main : IO Unit := do
  let mut cases := 0
  let mut mismatches := 0
  let mut accepted := 0
  for objs in fixtures do
    let o := objs.flatMap fun c => frame (cobjC.enc c)
    let l := writeRecords Codec.bytes (objs.flatMap fun c =>
      [.submit (objHash (cobjC.enc c)), .land c.id])
    let st ← match FState.load o l with
      | .error e => throw (IO.userError s!"fixture load: {e}")
      | .ok st => pure st
    for state in [.ok st, .ok {st with snaps := ∅}, .error "fixture refusal"] do
      let S : SnapT := ⟨Thunk.pure o.toByteArray, .empty, l.toByteArray, state⟩
      -- The old conflict hunk renderer panics on invalid UTF-8; test binary sync separately.
      for fs in files.filter (fun fs => fs.all (fun x => !x.2.contains 255)) do
        for base in ["", (Base.change 0).render, (Base.change 1).render, (Base.change 2).render,
          (Base.change 999).render, (Base.head []).render] do
          for ws in ["agent", ".mochi/inside"] do
            for json in [false, true] do
              for prov in [false, true] do
                for rows in [none, some [], some [(1,[Flag.stale]),(2,[Flag.conflicted])]] do
                  for rd in [ByteArray.empty, "f.txt\n".toUTF8] do
                    let i : InputB := { files := refreshWorkspaceA fs, base := base.toUTF8, reads := rd }
                    cases := cases + 1
                    let before := reference prov rows 42 ws json i S
                    if before != candidate prov rows 42 ws json i S then
                      mismatches := mismatches + 1
                    if let some p := decodePlan before then
                      if let .acts acts := p.reply then
                        if acts.any (fun a => match a with | .exit n => n == exitOk | _ => false) then
                          accepted := accepted + 1
  for before in files do
    for after in files do
      cases := cases + 1
      let A := refreshWorkspaceA before
      let B := refreshWorkspaceA after
      if encodeResp (.acts (Mochi.Foot.RefreshRd.syncActsB "ws/test" A B)) !=
          encodeResp (.acts (syncActs "ws/test" before after)) then
        mismatches := mismatches + 1
      for lost in [[], [["f.txt"]], [["dir"]]] do
        for baseAt in [fun _ => none, fun _ => some [0,255,10,13,0]] do
          cases := cases + 1
          if (Mochi.Foot.RefreshRd.dropViewB A B baseAt lost).toW !=
              dropView before after baseAt lost then
            mismatches := mismatches + 1
          if (Mochi.Foot.RefreshRd.keptEditsB A baseAt B).toW !=
              keptEdits before baseAt after then
            mismatches := mismatches + 1
  IO.println s!"native refresh cases {cases}; accepted {accepted}; mismatches {mismatches}"
  if accepted == 0 then throw (IO.userError "no successful refresh was exercised")
  if mismatches != 0 then throw (IO.userError "refresh action mismatch")
