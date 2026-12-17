# Mapped refresh flags-cache recovery

Production build 1832, copied into an isolated store, refuses a workspace refresh from 1819 to 1836 when its saved flags table certifies 1,832 landings. The same request succeeds with an exact table for 1,836 landings. A workspace already at head also reaches the memory cap with the older table. The triggering distance is the saved flags table’s gap behind committed history.

Production journal access is pending. Root SSH is denied, and the working syp account lacks journal permissions. The copied production flags file and controlled refusals establish the cache-gap failure condition. Journal attribution for the individual production requests remains open.

## Cause

The mapped daemon’s `rowsFoot` function accepted an exact saved table and extended it by one landing. A larger gap returned `none` and left the old table installed. A daemon can start with a valid flags file for an earlier log prefix after several further landings. The copied production cache has that shape. Subsequent publications keep declining the older table as the gap grows.

A mode-changing landing supplies the live two-landing trigger. `Agent.modeChange` appends a content change and a mode change in the same batch. Production history pairs 1833/1834 and 1835/1836 have that shape immediately after the cached prefix at 1832. Our own landing produced 1849/1850 in one request. The saved count therefore advances by two while the old cache extension accepts one.

Missing rows make `LocalRefreshPair.refreshWith` enter `LocalRefreshResolveStream`. That path constructs canonical head and base memo readers, including expanded tree predecessor lists. Native boundary probes observed 4,239 MiB of child-private memory by entry to `LocalResolveKeys.plan`. With both row-driven planners unavailable, `reloadPlanHash` additionally replays the complete store. `FState` retains expanded tree operations, ancestor metadata and per-change snapshots. The untraced planning child crosses its 8 GiB private-memory cap.

The diagnostic gdb trace reached 7,463 MiB before its configured 600-second time cap. Its elapsed time is excluded from timing comparisons.

## Change and proof

A missing or outdated mapped flags cache is rebuilt through `ColdKeysTasks.cold`. The producer runs in a child under the daemon’s configured memory and time limits and planning-pool admission. The key-cache thunk is forced in that child. Its serialized table returns to the parent. The parent validates the table encoding and snapshot stamp, installs it, and persists it through the cache writer.

`ColdKeysTasks.cold_sound` proves the complete `TabOK` contract. Successful recovery gives the canonical flags table and a replay witness. The proof composes the producer equalities and `ColdRows.cold_sound`, using `propext`, `Classical.choice` and `Quot.sound`. Native decoding, mapped-table validity, child transport and shell cache publication use the established trusted contracts.

## Copied-store results

| Build and cache | Workspace base | Refresh result | Sampled child-private peak | Client time |
| --- | --- | --- | --- | --- |
| Original, table at 1832 | 1819 | Memory-cap refusal | 8,196 MiB | 95.3 s |
| Original, exact table | 1819 | Success | 1,389 MiB | 34.3 s |
| Initial candidate, table at 1832 | 1819 | Success | 1,325 MiB | 30.4 s |
| Original, table at 1832 | 1836 | Memory-cap refusal | 8,186 MiB | 63.8 s |
| Initial candidate, table at 1832 | 1836 | Success | 1,313 MiB | 21.9 s |

Memory samples are lower bounds taken every 200 ms. The cap monitor samples independently. Timings are individual shared-host observations.

The candidate also succeeds when the cache file is absent. All three candidate checkouts and recovered flags files match the original controls. Both complete 1819 CLI JSON replies match the original exact-cache reply. Canonical objects and log hashes stay equal throughout.

At startup, the candidate recovers 1,836 landings and 285 flagged rows in 11.34 s. Cold startup takes 28.67 s, including recovery. The independent compact producer returns the loaded reference’s exact 285 rows in 11.61 s. Its process high-water mark is 519 MiB, including reader preparation.

The final source-head 1842 build repeats the 1819-to-1836 recovery successfully at 1,381 MiB of sampled child-private memory in 28.6 s. Its complete CLI JSON reply and recovered flags file match the original controls. Canonical store hashes stay equal. The generated C places thunk evaluation and compact flags computation in the child callback. The parent wrapper calls the existing child transport and planning-pool boundaries.

## Checks and coordination

The extended refresh regression compares loaded and mapped replies, files, metadata and canonical store bytes. Its seed preserves a valid flags file across two further canonical snapshots before daemon startup. It checks that the persisted cache catches up while retaining another workspace’s stale flag. All 43 checks pass. The original binary fails this same historical-prefix fixture with its cache still at one landing.

Refresh-keeps, mapped table-conflict and resolve-race suites pass. Remote suites pass in loaded mode, mapped mode and mapped mode with refresh snapshots disabled. The final checked-head build covers 1,026 modules. Its statement audit reports exact meaning and zero changed existing statements, specification definitions, approved changes or meanings. Normal native builds, the standard-axiom audit, no-sorry scan and TCB inventory pass. The inventory has 103 entries covering 134 files. Exact binary hashes and gate details appear in the accompanying evidence JSON.

P6b owns K8f conflicted-landing refresh. Kraken owns flags-cache recovery. Direct Cove delivery is unavailable from this session. The board publication carries the ownership split. C27-T-K machine-code work is paused at its recorded private reader repairs and instruction-fetch lemmas.

Reproduction uses copied canonical files, their original log byte prefix through 1836, the copied production flags file and loopback daemons. Every test and build runs in kraken’s directories. The production store was copied through read-only SSH access.

Remote suites use `MOCHI_TEST_EXPORT=0`. The first production board refresh reached its memory cap. Publication uses a fresh checked-head checkout, whose source identities and upstream guards were verified before staging.

## Publication

The implementation and pause/coordination notes landed as 1849, with mode follow-up 1850. The landing had four stale-read witnesses from changes 1844–1847. A checked-head checkout at 1854 contains all seven published paths, and its exact statement audit has zero old-statement or specification-definition deltas. The combined native build succeeds. Clearing L1849 rereads the six affected paths. The server proof gate was off for 1849. Independent local kernel, axiom, statement and runtime gates supplied the verification.

The combined head 1854 passes the 43-check regression and resolve-race suite. Its subsequent L1849 resolve was refused at production’s memory cap. Production still reports build 1832 and the flags cache at 1832. The implementation is landed, with flag clearance and production journal attribution pending deployment and access from the lead.

## Deployment follow-up

The lead confirmed build 1855 deployment. A read-only copy taken after restart contains 1856 landings and an exact 1856 flags table. The earlier1832-build and1832-cache observations above describe the preceding deployment. The new boot regression and repair are tracked by C27-R-boot1855-kraken. Its copied-store1819 to 1856 refresh succeeds with about 1.39 GiB of child-private memory and unchanged canonical bytes. Production journal access remains unavailable to this account, so post-deploy refusal counts and workspace/RSS attribution await the lead.
