import Mochi.Shell.NextAction

/-! Compile-time checks of `mochi next`: the byte reader against the proved
`Forge.Json.parse`, and each kind of reply. `lake env lean Mochi/Shell/NextActionTests.lean`. -/
namespace Mochi.Shell.NextActionTests
open Mochi.Forge.Json (J encS)
open Mochi.Impl.Agent.NextAction

private def enc (j : J) : String := encS j ""

/-- Same value as the proved reader on what the encoder prints. `J` has no
decidable equality, so compare the encodings, which are injective. -/
private def agrees (j : J) : Bool :=
  (NextAction.parse (enc j).toUTF8).map enc == some (enc j) &&
    (Mochi.Forge.Json.parse (enc j).toList).map enc == some (enc j)

#guard [J.null, .bool true, .bool false, .num 0, .num 90071992547409931, .str "", .arr [], .obj [],
  .str "a\"b\\c\n\t\u0001 é 🍡", .arr [.num 1, .arr [], .obj [("k", .null)]],
  .obj [("a", .arr [.str "]", .str "}"]), ("b\"", .obj [("c", .bool false)])]].all agrees

private def bad (s : String) : Bool := (NextAction.parse s.toUTF8).isNone
#guard ["", "{", "[1,", "[1 2]", "{\"a\"}", "\"x", "\"\\", "\"\\u12", "\"\\ud800\"", "\"\\q\"", "{} {}", "-1",
  "nul", " 1", "[1, 2]", "\"\\n\"", "\"\\u000A\"", "01", "{\"a\":1,}", "[1,]", String.ofList (List.replicate 65 '[' ++ List.replicate 65 ']')].all bad
private def run (s : String) (o : Opts := {}) : Option (String × Nat) :=
  ((NextAction.parse s.toUTF8).bind (answer o)).map fun (j, n) => (enc j, n)

-- a stale landing: refresh, then resolve that landing
#guard run "{\"ok\":true,\"workspace\":\"bob\",\"change\":3,\"flags\":[\"stale\"],\"stale\":[{\"change\":2,\"workspace\":\"al\",\"paths\":[\"a\",\"b\",\"c\",\"d\"]}],\"conflicts\":[],\"changed\":[{\"path\":\"a\",\"diff\":\"@@ -1 +1 @@\\u000a-x\\u000a+y\"}],\"sides\":[],\"exit\":3}" ==
  some ("{\"ok\":true,\"exit\":3,\"next\":[\"mochi refresh bob --json\",\"mochi resolve L3 --workspace bob --json\"],\"note\":\"after refresh, rerun the tests before resolving\",\"ids\":[\"L3\"],\"witnesses\":[{\"kind\":\"stale\",\"id\":\"L3\",\"change\":2,\"workspace\":\"al\",\"paths\":[\"a\",\"b\",\"c\"],\"more_paths\":1},{\"kind\":\"changed\",\"path\":\"a\",\"at\":\"@@ -1 +1 @@\",\"omitted_diff_lines\":2}],\"omitted_witnesses\":0}", 3)

-- joined conflicts: every id of the group, the unrelated stale landing left in `open`,
-- the resolved one counted, and the witness cut counted
#guard run "{\"ok\":true,\"items\":[{\"id\":\"F1\",\"kind\":\"file\",\"path\":\"a\",\"open\":true},{\"id\":\"F2\",\"kind\":\"tree\",\"path\":\"b\",\"open\":true},{\"id\":\"L4\",\"kind\":\"landing\",\"open\":false,\"open_by\":[]},{\"id\":\"L5\",\"kind\":\"landing\",\"change\":5,\"open\":true,\"open_by\":[\"F1\"],\"stale\":[]},{\"id\":\"L9\",\"kind\":\"landing\",\"change\":9,\"open\":true,\"open_by\":[\"stale\"],\"stale\":[]}],\"open\":[\"F1\",\"F2\",\"L5\",\"L9\"],\"exit\":4}" { limit := 1, workspace := some "me" } ==
  some ("{\"ok\":true,\"exit\":4,\"next\":[\"mochi conflict claim F1 --workspace me --json\",\"mochi refresh me --json\",\"mochi resolve F1 F2 L5 --workspace me --json\"],\"note\":\"after refresh, read the sides in ws/me/.mochi/conflicts/, write the intended files and run the tests; resolve exactly the ids the claim returns\",\"ids\":[\"F1\",\"F2\",\"L5\"],\"witnesses\":[{\"id\":\"F1\",\"kind\":\"file\",\"path\":\"a\"}],\"omitted_witnesses\":2,\"open\":[\"F1\",\"F2\",\"L5\",\"L9\"],\"omitted_resolved\":1}", 4)

private def next (s : String) (o : Opts := {}) : Option (List String × Nat) := do
  let (j, n) ← (NextAction.parse s.toUTF8).bind (answer o)
  return (strsF j "next", n)

#guard next "{\"ok\":true,\"items\":[],\"open\":[],\"exit\":0}" == some ([], 0)
-- a name that is not a workspace name never reaches a command
#guard next "{\"ok\":true,\"workspace\":\"a;rm x\",\"base\":1,\"clean\":false,\"changed\":[\"p\"],\"exit\":0}" ==
  some (["mochi land WS --json"], 0)
-- nor does an id that is not one
#guard next "{\"ok\":true,\"items\":[{\"id\":\"F1;x\",\"open\":true}],\"exit\":4}" == some ([], 4)
#guard next "{\"ok\":false,\"workspace\":\"b\",\"error\":\"main has open conflicts\",\"conflicts\":[{\"id\":\"F12\",\"path\":\"m\"}],\"exit\":4}" ==
  some (["mochi workspace new b-fix --base head --json", "mochi conflict claim F12 --workspace b-fix --json"], 4)
#guard next "{\"ok\":false,\"workspace\":\"b\",\"error\":\"your edits conflict\",\"conflicts\":[\"m\"],\"sides\":[],\"exit\":3}" ==
  some (["mochi workspace new b-fix --base head --json"], 3)
#guard next "{\"ok\":true,\"status\":\"claimed\",\"owner\":\"b\",\"ids\":[\"L5\",\"F1\"],\"remaining\":[\"L5\",\"F1\"],\"change\":null,\"exit\":0}" ==
  some (["mochi refresh b --json", "mochi resolve L5 F1 --workspace b --json"], 0)
#guard next "{\"ok\":false,\"status\":\"contended\",\"owner\":\"b\",\"ids\":[\"L5\"],\"remaining\":[\"L5\"],\"exit\":6}" { workspace := some "c" } ==
  some (["mochi conflict wait L5 --workspace c --timeout 30 --json"], 6)
#guard next "{\"ok\":true,\"workspace\":\"b\",\"from\":3,\"base\":5,\"changed\":[],\"kept\":[],\"open\":[\"L3\"],\"exit\":0}" ==
  some (["mochi resolve L3 --workspace b --json"], 0)
#guard next "{\"ok\":false,\"error\":\"no\",\"exit\":1}" == some ([], 1)
-- not a reply, or a reply with no exit code: refused rather than guessed
#guard next "{\"entries\":[]}" == none
#guard next "{\"ok\":true,\"items\":[]}" == none

#print axioms accept_sound
#print axioms shown_bounded
#print axioms shown_hidden
end Mochi.Shell.NextActionTests
