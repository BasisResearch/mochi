import Mochi.Forge.FileAt
import Mochi.Remote.WireB

/-!
# `GET /api/forge/file-at/C/F[?from=A&to=B]` (C16-R-fileat)

A file's lines at a change, for the forge viewer's "expand context" (C16-R-scale (b), Kiran
2026-12-10): change `C`'s own snapshot of file inode `F` (`Forge.Site.fileAt`), lines `A` (default
0) up to `B` (default the end), each with its id and text, and the file's line count. The
diff's new side is these lines (`Forge.Site.diffOf_new`), so the viewer fills the lines between
two hunks from them. Answered from the daemon's grouped writers (`Forge.Site.fileAtJF_eq`): one
file's writers in the change's past, not the store. Read-only; 404 for an unknown change or a
snapshot that does not place, 503 while the store is not loaded.
-/

namespace Mochi.Remote.FileAtR

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge.Json

/-- `A=N` among a query string's `&`-separated pairs. -/
def param (qs : String) (k : String) : Option Nat :=
  ((qs.splitOn "&").findSome? fun kv => match kv.splitOn "=" with
    | [k', v] => if k' = k then some v else none
    | _ => none).bind String.toNat?

/-- The change, the inode and the range a request asks for, if it is a file-at request. -/
def parse (h : Http.Head) : Option (ChangeId × Nat × Option Nat × Option Nat) :=
  if h.method ≠ "GET" then none else
  let parts := h.target.splitOn "?"
  let qs := (parts.drop 1).headD ""
  match splitPath (parts.headD "") with
  | ["api", "forge", "file-at", c, f] => do
    let c ← c.toNat?
    let f ← f.toNat?
    pure (c, f, param qs "from", param qs "to")
  | _ => none

/-- The reply: `fileAtJF`'s answer as one JSON line, or the error. -/
def reply (st : Except String FState) (bg : Mochi.Remote.Flat.BixG) (cid : ChangeId) (f : Nat)
    (a b : Option Nat) : ByteArray :=
  match st with
  | .error _ => responseB 503 "text/plain; charset=utf-8" "the store is not loaded\n".toUTF8
  | .ok st => match Forge.Site.fileAtJF st bg cid f a b with
    | some j => responseB 200 "application/json" (Forge.Site.lineSF j).toUTF8
    | none => responseB 404 "text/plain; charset=utf-8" "no such change, or its snapshot of the file does not place\n".toUTF8

/-- **The reply carries `fileAtJ`'s answer** (with the daemon's index the snapshot's). -/
theorem reply_ok (st : FState) (bg : Mochi.Remote.Flat.BixG) (h : bg = Mochi.Remote.Flat.BixG.of st)
    (cid : ChangeId) (f : Nat) (a b : Option Nat) :
    reply (.ok st) bg cid f a b = match Forge.Site.fileAtJ st cid f a b with
      | some j => responseB 200 "application/json" (Forge.Site.lineS j).toUTF8
      | none => responseB 404 "text/plain; charset=utf-8" "no such change, or its snapshot of the file does not place\n".toUTF8 := by
  show (match Forge.Site.fileAtJF st bg cid f a b with
    | some j => responseB 200 "application/json" (Forge.Site.lineSF j).toUTF8
    | none => _) = _
  rw [Forge.Site.fileAtJF_eq st bg h]
  cases Forge.Site.fileAtJ st cid f a b <;> simp only [Forge.Site.lineSF_eq]

#guard parse ⟨"GET", "/api/forge/file-at/12/7", 0, false, none⟩ == some (12, 7, none, none)
#guard parse ⟨"GET", "/api/forge/file-at/12/7?from=10&to=30", 0, false, none⟩ == some (12, 7, some 10, some 30)
#guard parse ⟨"GET", "/api/forge/file-at/12/7?to=5", 0, false, none⟩ == some (12, 7, none, some 5)
#guard parse ⟨"GET", "/api/forge/file-at/x/7", 0, false, none⟩ == none
#guard parse ⟨"POST", "/api/forge/file-at/12/7", 0, false, none⟩ == none
#guard parse ⟨"GET", "/api/forge/change/12", 0, false, none⟩ == none
#guard Forge.Site.slice [0, 1, 2, 3, 4] (some 1) (some 3) == [1, 2]
#guard Forge.Site.slice [0, 1, 2, 3, 4] none none == [0, 1, 2, 3, 4]
#guard Forge.Site.slice [0, 1, 2, 3, 4] (some 3) none == [3, 4]
#guard Forge.Site.slice [0, 1, 2] (some 5) (some 9) == []

end Mochi.Remote.FileAtR
