import Mochi.Fields.Main

/-!
# Fields: the three behaviours, as checks

The behaviours C15c asks for, on a manifest shaped like a real
`lake-manifest.json`, checked two ways: against the executable view
(`conflictKeys`, `docOf`) and against the executable serial explanations
(`specValuesAt`, whose listings are real schedules by
`exec_of_mem_specValuesAt`).

A change that rewrites one field is a *remove* followed by a *set*, as the
line diff of a one-field edit is a delete followed by an insert. Both see the
whole base, and the set also sees the remove, as the `k`-th op of a change
sees the first `k-1` (`Fast.Env.expand`).

The wider evidence is `tools/fields_check.py` (111,453 histories).
-/

namespace Mochi.Fields.Tests

open Mochi.Fields

/-- One change that writes every field of a document, seeing nothing. -/
def baseChange (fs : List (Key × Val)) : List Op :=
  (fs.zipIdx).map fun ((k, v), i) => ⟨i, k, some v, (List.range i)⟩

/-- A change `c` (ids `100 * c`, `100 * c + 1`) that rewrites one field. -/
def bump (base : List Op) (c : Nat) (k : Key) (v : Val) : List Op :=
  let past := base.map (·.id)
  [⟨100 * c, k, none, past⟩, ⟨100 * c + 1, k, some v, past ++ [100 * c]⟩]

/-! ## The manifest -/

def kVersion : Key := ["version"]
def kBatRev : Key := ["packages", "batteries", "rev"]
def kBatUrl : Key := ["packages", "batteries", "url"]
def kPlsRev : Key := ["packages", "plausible", "rev"]

def manifest : List (Key × Val) :=
  [(kVersion, "\"1.1.0\""), (kBatUrl, "\"https://github.com/x/batteries\""),
   (kBatRev, "\"aaaa\""), (kPlsRev, "\"bbbb\"")]

def base : List Op := baseChange manifest

-- the base alone is clean and is the manifest
#guard cleanB base == true
#guard docOf base kBatRev == some "\"aaaa\""
#guard docOf base kPlsRev == some "\"bbbb\""
#guard docOf base ["nope"] == none

/-! ## B1: two agents bumping different dependencies merge cleanly -/

def bumpBat : List Op := bump base 1 kBatRev "\"cccc\""
def bumpPls : List Op := bump base 2 kPlsRev "\"dddd\""

#guard conflictKeys (base ++ bumpBat ++ bumpPls) == []
#guard docOf (base ++ bumpBat ++ bumpPls) kBatRev == some "\"cccc\""
#guard docOf (base ++ bumpBat ++ bumpPls) kPlsRev == some "\"dddd\""
#guard docOf (base ++ bumpBat ++ bumpPls) kVersion == some "\"1.1.0\""
-- and in the other landing order
#guard conflictKeys (base ++ bumpPls ++ bumpBat) == []
#guard docOf (base ++ bumpPls ++ bumpBat) kBatRev == some "\"cccc\""
-- the serial specification agrees: one value, whatever the order
#guard specValuesAt (base ++ bumpBat ++ bumpPls) kBatRev == [some "\"cccc\""]
#guard specValuesAt (base ++ bumpBat ++ bumpPls) kPlsRev == [some "\"dddd\""]

/-! ## B2: the same dependency to different revisions conflicts on that field only -/

def bumpBat' : List Op := bump base 2 kBatRev "\"eeee\""

#guard conflictKeys (base ++ bumpBat ++ bumpBat') == [kBatRev]
#guard cleanB (base ++ bumpBat ++ bumpBat') == false
-- two serial explanations: that is what the conflict is
#guard (specValuesAt (base ++ bumpBat ++ bumpBat') kBatRev).length == 2
-- the rest of the manifest is still readable
#guard valuesAt (base ++ bumpBat ++ bumpBat') kBatRev
  == [some "\"cccc\"", some "\"eeee\""]
#guard docOf (base ++ bumpBat ++ bumpBat') kPlsRev == some "\"bbbb\""
#guard docOf (base ++ bumpBat ++ bumpBat') kVersion == some "\"1.1.0\""
#guard docOf (base ++ bumpBat ++ bumpBat') kBatUrl == some "\"https://github.com/x/batteries\""
#guard conflictAtB (base ++ bumpBat ++ bumpBat') kPlsRev == false

/-! ## B3: the same dependency to the same revision merges cleanly -/

def bumpBatSame : List Op := bump base 2 kBatRev "\"cccc\""

#guard cleanB (base ++ bumpBat ++ bumpBatSame) == true
#guard docOf (base ++ bumpBat ++ bumpBatSame) kBatRev == some "\"cccc\""
#guard specValuesAt (base ++ bumpBat ++ bumpBatSame) kBatRev == [some "\"cccc\""]

/-! ## A dependency dropped, and a sequential bump -/

-- a change that removes a package's rev: the field goes away
def dropRev : List Op := [⟨300, kPlsRev, none, base.map (·.id)⟩]
#guard cleanB (base ++ dropRev) == true
#guard docOf (base ++ dropRev) kPlsRev == none
-- removing while someone else bumps it: a conflict on that field
#guard conflictKeys (base ++ dropRev ++ bumpPls) == [kPlsRev]
-- a bump that saw the earlier bump wins, with no conflict (sequential)
def bumpAfter : List Op :=
  [⟨400, kBatRev, none, base.map (·.id) ++ bumpBat.map (·.id)⟩,
   ⟨401, kBatRev, some "\"ffff\"", base.map (·.id) ++ bumpBat.map (·.id) ++ [400]⟩]
#guard cleanB (base ++ bumpBat ++ bumpAfter) == true
#guard docOf (base ++ bumpBat ++ bumpAfter) kBatRev == some "\"ffff\""

/-! ## The toolchain: one field -/

def kTool : Key := ["toolchain"]
def tbase : List Op := baseChange [(kTool, "leanprover/lean4:v4.34.1")]
def up : List Op := bump tbase 1 kTool "leanprover/lean4:v4.35.0"
def down : List Op := bump tbase 2 kTool "leanprover/lean4:v4.36.0"
def upSame : List Op := bump tbase 2 kTool "leanprover/lean4:v4.35.0"

#guard docOf tbase kTool == some "leanprover/lean4:v4.34.1"
-- two different bumps conflict, on the toolchain field
#guard conflictKeys (tbase ++ up ++ down) == [kTool]
#guard (specValuesAt (tbase ++ up ++ down) kTool).length == 2
-- identical bumps do not
#guard cleanB (tbase ++ up ++ upSame) == true
#guard docOf (tbase ++ up ++ upSame) kTool == some "leanprover/lean4:v4.35.0"
#guard specValuesAt (tbase ++ up ++ upSame) kTool == [some "leanprover/lean4:v4.35.0"]

end Mochi.Fields.Tests
