# Declaration span ranks

`SpanRanksBaseline` is compiled from the existing CLI before the new
substitutions are imported. The native differential test therefore compares
against the linked old callers, including their missing early substitutions.

From this directory:

```
LEAN_NUM_THREADS=6 nice lake build span_ranks_check
nice .lake/build/bin/span_ranks_check
python3 check_calls.py ../../../spec/.lake/build/bin/mochid
```

The test covers missing anchors, reversed and repeated endpoints, duplicate
serial ids, empty serials and read ids, invalid histories, valid insertions,
deleted tombstones, fallback multiplicity, missing and duplicate path entries,
and first-match path behavior. Synthetic forward-edge checks also report
scaling at 500, 1000, 2000 and 4000 lines. These are supporting component
measurements; the task report records full private daemon replays separately.

The shipping change is `Hot/SpanRanks.lean` plus an import before the current
`ResolveOwn.groupedSpans` caller is compiled. Existing spec definitions,
theorem statements, serial replay, and the conservative fallback are retained.
