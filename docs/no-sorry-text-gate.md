# Server source-text gate

Land and resolve now refuse supplied `.lean` files containing a token forbidden
by `tools/no_sorry_text.py`, before entering the store protocol (one-shot) or
joining the worker queue (`serve`). The check runs even when elaborated facts
are absent. It covers every supplied Lean file, excluding `.lake`, `.mochi`
and `lake-packages` components, as the script does.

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
python3 tools/no_sorry_text_test.py
python3 tools/no_sorry_text_server_test.py
```

The differential test checks all 1,114,112 Unicode code points for each
character class and 28,985 fixed, seeded-random and boundary cases. The
server test uses temporary local stores and real native clients in both
serving modes. It attempts land and resolve with dead `all_goals sorry`,
a dead standalone `admit`, and dead `all_goals native_decide`; all 12
requests must fail without modifying log, objects or checkpoint. Four clean
land/resolve commands with keywords in comments/strings and an admit
identifier must succeed. The dead sorry fixture first elaborates without
`sorryAx`, demonstrating why checking elaborated axioms alone missed it.
