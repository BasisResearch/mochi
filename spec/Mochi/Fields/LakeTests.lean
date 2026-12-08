import Mochi.Fields.Lake

/-!
# The two typed files, as checks

`lean-toolchain` and `lake-manifest.json` read into fields and print back.
The manifest text here is canonical JSON (no whitespace), which is what
`Forge.Json.parse` reads and what `printManifest` writes; reading the
whitespace Lake itself writes is the next step (`docs/proof-plan-fields.md`,
"Reading Lake's formatting").
-/

namespace Mochi.Fields.LakeTests

open Mochi.Fields Mochi.Fields.Lake

/-! ## `lean-toolchain` -/

#guard toolchainFields ["leanprover/lean4:v4.34.1", ""] == [(toolchainKey, "leanprover/lean4:v4.34.1")]
#guard toolchainFields [] == []
#guard toolchainFields ["", ""] == []
#guard toolchainLines "leanprover/lean4:v4.34.1" == ["leanprover/lean4:v4.34.1", ""]
#guard toolchainFields (toolchainLines "leanprover/lean4:v4.35.0")
  == [(toolchainKey, "leanprover/lean4:v4.35.0")]

/-! ## `lake-manifest.json` -/

/-- Mochi's own manifest, canonically encoded. -/
def mochiManifest : String :=
  "{\"version\":\"1.2.0\",\"packagesDir\":\".lake/packages\",\"packages\":[],\"name\":\"mochi\",\"lakeDir\":\".lake\",\"fixedToolchain\":false}"

#guard (manifestOf mochiManifest.toList).map (·.top.map (·.1))
  == some ["version", "packagesDir", "name", "lakeDir", "fixedToolchain"]
#guard (manifestOf mochiManifest.toList).map (·.pkgs) == some []
#guard (manifestOf mochiManifest.toList).map (fun m => m.fields.lookup ["version"])
  == some (some "\"1.2.0\"")
#guard (manifestOf mochiManifest.toList).map (fun m => m.fields.lookup ["fixedToolchain"])
  == some (some "false")
-- it prints back canonically (`packages` last) and reads back as itself
-- (`manifest_roundtrip`)
#guard ((manifestOf mochiManifest.toList).bind printManifest).map String.ofList
  == some ("{\"version\":\"1.2.0\",\"packagesDir\":\".lake/packages\",\"name\":\"mochi\"," ++
          "\"lakeDir\":\".lake\",\"fixedToolchain\":false,\"packages\":[]}")
#guard (((manifestOf mochiManifest.toList).bind printManifest).bind
  (fun cs => manifestOf cs)) == manifestOf mochiManifest.toList

/-- A manifest with two dependencies. -/
def twoDeps : String :=
  "{\"version\":\"1.1.0\",\"packagesDir\":\".lake/packages\",\"packages\":" ++
  "[{\"url\":\"https://github.com/x/batteries\",\"rev\":\"aaaa\",\"name\":\"batteries\",\"inputRev\":\"main\"}," ++
  "{\"url\":\"https://github.com/x/plausible\",\"rev\":\"bbbb\",\"name\":\"plausible\",\"inputRev\":\"main\"}]," ++
  "\"name\":\"spec\",\"lakeDir\":\".lake\"}"

#guard (manifestOf twoDeps.toList).map (·.pkgs.map (·.1)) == some ["batteries", "plausible"]
-- packages are keyed by name, so a dependency's revision is one field
#guard (manifestOf twoDeps.toList).map (fun m => m.fields.lookup ["packages", "batteries", "rev"])
  == some (some "\"aaaa\"")
#guard (manifestOf twoDeps.toList).map (fun m => m.fields.lookup ["packages", "plausible", "rev"])
  == some (some "\"bbbb\"")
#guard (manifestOf twoDeps.toList).map (fun m => m.fields.lookup ["packages", "nope", "rev"])
  == some none
#guard (manifestOf twoDeps.toList).map (·.fields.length) == some 12
#guard ((manifestOf twoDeps.toList).bind printManifest).map String.ofList == some
  ("{\"version\":\"1.1.0\",\"packagesDir\":\".lake/packages\",\"name\":\"spec\",\"lakeDir\":\".lake\"," ++
   "\"packages\":[{\"url\":\"https://github.com/x/batteries\",\"rev\":\"aaaa\",\"name\":\"batteries\",\"inputRev\":\"main\"}," ++
   "{\"url\":\"https://github.com/x/plausible\",\"rev\":\"bbbb\",\"name\":\"plausible\",\"inputRev\":\"main\"}]}")
-- the printed form has the same fields: `packages` moves to the end, and that
-- is not a change (`manifest_reparse`)
#guard (((manifestOf twoDeps.toList).bind printManifest).bind manifestOf).map Manifest.fields
  == (manifestOf twoDeps.toList).map Manifest.fields

/-- Reordering the `packages` array changes no field but the order of the
package groups; each dependency's fields are the same. -/
def twoDepsSwapped : String :=
  "{\"version\":\"1.1.0\",\"packagesDir\":\".lake/packages\",\"packages\":" ++
  "[{\"url\":\"https://github.com/x/plausible\",\"rev\":\"bbbb\",\"name\":\"plausible\",\"inputRev\":\"main\"}," ++
  "{\"url\":\"https://github.com/x/batteries\",\"rev\":\"aaaa\",\"name\":\"batteries\",\"inputRev\":\"main\"}]," ++
  "\"name\":\"spec\",\"lakeDir\":\".lake\"}"

#guard (manifestOf twoDepsSwapped.toList).map
    (fun m => m.fields.lookup ["packages", "batteries", "rev"])
  == (manifestOf twoDeps.toList).map (fun m => m.fields.lookup ["packages", "batteries", "rev"])
#guard (manifestOf twoDepsSwapped.toList).map (fun m => (m.fields.map (·.1)).length)
  == some 12

/-! ## What is not a manifest -/

#guard manifestOf "[]".toList == none                      -- not an object
#guard manifestOf "{\"packages\":[{}]}".toList == none      -- a package with no name
#guard manifestOf "{\"a\":{}}".toList == none               -- a composite top-level value
#guard manifestOf "{\"packages\":3}".toList == none         -- packages is not an array
#guard manifestOf "nonsense".toList == none

/-! ## Reading the whitespace Lake writes

`manifestOfFile` strips whitespace outside string literals (untrusted) and
then *checks* the file against the canonical encoding of what it parsed, so a
reading carries `WsEq` (`manifestOfFile_wsEq`). -/

/-- Mochi's own `spec/lake-manifest.json`, exactly as Lake wrote it. -/
def lakeWritten : String :=
  "{\"version\": \"1.2.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n" ++
  " \"name\": \"mochi\",\n \"lakeDir\": \".lake\",\n \"fixedToolchain\": false}\n"

#guard (manifestOfFile lakeWritten.toList).isSome
#guard (manifestOfFile lakeWritten.toList) == manifestOf mochiManifest.toList
#guard (manifestOfFile lakeWritten.toList).map (fun m => m.fields.lookup ["version"])
  == some (some "\"1.2.0\"")

/-- A pretty-printed manifest with dependencies, as Lake writes one. -/
def lakeWrittenDeps : String :=
  "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\":\n" ++
  " [{\"url\": \"https://github.com/x/batteries\",\n" ++
  "   \"type\": \"git\",\n   \"subDir\": null,\n   \"rev\": \"aaaa\",\n" ++
  "   \"name\": \"batteries\",\n   \"inputRev\": \"main\",\n   \"inherited\": false}],\n" ++
  " \"name\": \"spec\",\n \"lakeDir\": \".lake\"}\n"

#guard (manifestOfFile lakeWrittenDeps.toList).map (·.pkgs.map (·.1)) == some ["batteries"]
#guard (manifestOfFile lakeWrittenDeps.toList).map
    (fun m => m.fields.lookup ["packages", "batteries", "rev"]) == some (some "\"aaaa\"")
#guard (manifestOfFile lakeWrittenDeps.toList).map
    (fun m => m.fields.lookup ["packages", "batteries", "subDir"]) == some (some "null")
#guard (manifestOfFile lakeWrittenDeps.toList).map
    (fun m => m.fields.lookup ["packages", "batteries", "inherited"]) == some (some "false")

-- whitespace *inside* a value is kept, not stripped: these are two documents
def spacedValue : String := "{\"name\": \"a b\",\"packages\":[]}"
def squeezedValue : String := "{\"name\":\"ab\",\"packages\":[]}"
#guard (manifestOfFile spacedValue.toList).map (fun m => m.fields.lookup ["name"])
  == some (some "\"a b\"")
#guard (manifestOfFile squeezedValue.toList).map (fun m => m.fields.lookup ["name"])
  == some (some "\"ab\"")
#guard manifestOfFile spacedValue.toList != manifestOfFile squeezedValue.toList

-- an escaped quote inside a value survives the strip and the check
def escaped : String := "{\"name\": \"a\\\"b\",\"packages\": []}"
#guard (manifestOfFile escaped.toList).map (fun m => m.fields.lookup ["name"])
  == some (some "\"a\\\"b\"")

-- the checker itself: canonical text matches itself, and whitespace is allowed
-- only outside literals
#guard wsEqB mochiManifest.toList mochiManifest.toList == true
#guard wsEqB mochiManifest.toList lakeWritten.toList == true
#guard wsEqB squeezedValue.toList spacedValue.toList == false
#guard wsEqB "{\"a\":1}".toList " { \"a\" : 1 } \n".toList == true
#guard wsEqB "{\"a\":1}".toList "{\"a \":1}".toList == false

-- and nonsense is still refused
#guard manifestOfFile "{\"packages\": [{}]}".toList == none
#guard manifestOfFile "nonsense".toList == none
#guard manifestOfFile "".toList == none

end Mochi.Fields.LakeTests
