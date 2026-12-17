# The source-text gate

Land and resolve now refuse supplied `.lean` files containing a token forbidden
by `tools/no_sorry_text.py`, before entering the store protocol (one-shot) or
joining the worker queue (`serve`). The check runs even when elaborated facts
are absent. It covers every supplied Lean file, excluding `.lake`, `.mochi`
and `lake-packages` components, as the script does.

**It runs locally too** (C31-R-textgate-scope). The gate used to live only in
`Mochi.Remote`, so a store on this disk had none: `mochi land` there got the
facts gate, which cannot see a `sorry` that never runs, and the text rule
reached a local project only by an agent remembering to run the script. The
same comparison now runs on both local paths -- loaded (`agent`) and mapped
(`agentMapped`) -- from `Mochi.Shell.TextGate.check`, before anything is
planned. `Remote.TextGate.findingCmd_all` is the equality to the server's gate
at the default setting, `refusalFor_no_effect` (and `refusalForB_no_effect` for
the byte-array path) that a refusal appends nothing, writes nothing, removes
nothing and records no event, and `refusalForB_eq` that the two local paths
refuse the same thing. `tools/textgate_local_test.sh` is the end-to-end check:
a dead `sorry`, a standalone `admit` and a dead `native_decide` refused on both
paths with the store unchanged; a comment, a string, an `admit` identifier and
a `.md` file carrying the token still landing.

## Scope: the whole tree, or the files a change writes

By default the gate reads every supplied Lean file -- 941 of them on this
repository, on every landing. A project may instead say that the gate covers
**the files its change writes**, with one line in `.mochi/textgate`:

```
scope written      # only the files the change writes
scope all          # every supplied Lean file (the default)
gate off           # the local gate does not run
gate on            # it does (the default)
```

`Remote.TextGate.parseSetting` reads it like `.mochi/pinned`: one directive a
line, unknown directives ignored, absent or unparsed means `scope all`. So a
project has to opt in, and a typo cannot silently narrow the check.

The written set is the supplied files whose bytes the recorded base does not
already hold (`writtenOnly`). The base is the dictionary `status` keeps in
`WS/.mochi/status-basis`, read back only when it came from the URL the
workspace records; its change number is not checked, because numbered changes
are immutable and each landed through this same gate. With no such dictionary
-- a purely local store, or a workspace made before it existed -- there is no
written set and the gate reads everything, so a missing or stale base can only
make the gate read more, never less (`scopedFiles_noBasis`).

Two theorems bound what the opt-in costs:

* `findingFor_sound`: the scoped list is a sublist of the supplied files
  (`scopedFiles_sublist`), so whatever a scoped check refuses the full check
  refuses too. Scoping never invents a refusal.
* `findingFor_written_complete`: **if every file the base holds is clean**, a
  clean scoped check means a clean full check. That hypothesis is the whole of
  what `scope written` trusts, and it is what a history that landed through
  this gate gives. A project that imported an ungated history should not opt
  in until it has run `tools/no_sorry_text.py` over the tree once.

## `gate off`, and P6

`docs/design.md` P6 says "A change may land with `sorry`s. Each one is a
tracked obligation ... that the forge queues for prover agents". A project
cannot have both that queue and this rule, and over `--remote` it never could:
the box refuses such a landing, so the obligation queue of a served store can
never become non-empty (`tools/fuzz/regress/textgate_local_vs_remote.sh`,
item 3). Locally the queue did work, because there was no local gate; turning
the gate on would have taken that away silently. So a project that wants P6
says `gate off` and keeps it, which is what `tools/agent_workflow_test.sh`
(P6 and P4), `tools/p4_race_check.sh` and `tools/fuzz/mochifuzz.py` now do for
their fixtures -- their landings carry sorry text on purpose. The default is
on, and `gate off` does not reach the box: a served store refuses such a
landing whatever the project says. Which of the two Mochi wants served is
Kiran's call, unchanged by this.

`tools/textgate_scope_test.sh` drives it end to end on a local store: with the
default, a landing that edits only `g.txt` is refused for a `D.lean` it never
touches (which is what the box does today, and what
`tools/fuzz/regress/textgate_local_vs_remote.sh` reported as item 1); with
`scope written` that landing is accepted, and a bad file the change *does*
write is still refused.

The script honours the same setting: `tools/no_sorry_text.py --change WS spec`
reads `.mochi/textgate` (looking upward, so it works from the store or from
inside the workspace) and, when it says `scope written`, checks only the files
`mochi workspace status WS --json` reports as changed or added -- four files
instead of 941 on a typical landing. Without `--change` it is the full scan,
byte for byte the old output. If the status cannot be had, it says so on stderr
and reads everything.

**The box is not scoped yet.** `mochid`'s gate runs at request admission, where
the base view is not in hand, so it keeps the full check whatever the setting
says -- sound, and the behaviour that has always been there. Scoping it means
running the same comparison as a guard over the computed plan, where the
change's write ops name exactly the files it writes (`TextGate.guard` and
`guard_rejected` already give a refusal with no batch and no server actions).

`Mochi.Search.TextGate.fileCheck_eq_scriptFileRule` proves equality to the
recursive transcription of the script's rule. Supporting proofs are
`eraseAcc_eq`, `firstToken_eq`, `check_eq_scriptRule` and `newlinesAcc_eq`.
`Mochi.Remote.TextGate.fileFinding_utf8`, `findingB_eq` and `refusalB_eq`
connect the rule to decoded files and both wire representations;
`guard_rejected` proves a refusal has no batch or server actions.

The exact current script rule is preserved: `admit` is flagged only when it
is the first token match and its entire stripped line is whitespace plus
`admit`. Thus an identifier named admit is permitted; this heuristic also
permits inline tactic occurrences that the script permits. Strings vanish,
nested block comments retain whitespace/newlines, line comments vanish,
three-character character literals vanish, and token boundaries use the
pinned Unicode 16.0.0 word/space classes. Python universal newlines are
normalized before checking. Invalid UTF-8 Lean source is rejected.
The proof concerns the Lean transcription of the rule; differential tests
compare it with the Python implementation. No new axioms or compiler overrides.

Validation after `cd spec && lake build mochi mochid`:

```
python3 tools/unicode16_classes.py
python3 tools/no_sorry_text_test.py
python3 tools/no_sorry_text_server_test.py
tools/textgate_local_test.sh
tools/textgate_scope_test.sh
tools/fuzz/regress/textgate_local_vs_remote.sh
```

The differential test checks all 1,114,112 Unicode code points for each
character class and 28,985 fixed, seeded-random and boundary cases. Its
two classes are pinned rather than read from the running Python:
`tools/unicode16_classes.py` carries the Unicode 16.0.0 word and space
classes derived from
`https://www.unicode.org/Public/16.0.0/ucd/UnicodeData.txt` (sha256
ff58e582..., in full in the module) by CPython's own rule for them;
running the module checks that rule against the running `re` at every
one of those code points, and the pinned table against it wherever the
running Unicode assigns the character at all. Up to Python 3.13 the
ambient `re` is Unicode 15.1.0 and has none of the 4,382 code points
Unicode 16 added, so a test that read it disagreed with the proved rule
on exactly those (C27-R-text-sorry-unicode); pinned, it agrees on every
Python. `tools/no_sorry_text.py` takes the same two classes from the
module (C27-R-text-sorry-script), so the script, this test and the
proved rule agree on every Python: before that it flagged `sorry`
followed by U+1C89, which the proved rule does not, the proved rule
being the one that matches Lean's own lexer, which reads those code
points as identifier characters. That correction changed no verdict on
the trees the gate runs over -- `spec machine tools viewer`, 941 Lean
files, byte-identical output and 0 found before and after, none of them
containing any of the 4,382 code points.

The server test uses temporary local stores and real native clients in both
serving modes. It attempts land and resolve with dead `all_goals sorry`,
a dead standalone `admit`, and dead `all_goals native_decide`; all 12
requests must fail without modifying log, objects or checkpoint. Four clean
land/resolve commands with keywords in comments/strings and an admit
identifier must succeed. The dead sorry fixture first elaborates without
`sorryAx`, demonstrating why checking elaborated axioms alone missed it.
