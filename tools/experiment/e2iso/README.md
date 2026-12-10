# E2-iso: what the eval agents can reach

Applied on the box 2026-12-10 13:38 CET by e2-pfr (`apply.sh`, run as root from a copy of this
directory). Backups and the matching `restore.sh` are in `/root/e2iso-backup-20261210`. Protocol:
`../PREREG.md`, amendment 2026-12-10 "E2-iso".

| Layer | What |
|---|---|
| Claude Code | every `/etc/mochi-evals/arm-*.json` denies WebFetch, WebSearch and the MCP servers by name; the launch line sets `ENABLE_CLAUDEAI_MCP_SERVERS=false` and `--strict-mcp-config` (`prepare_run.launch_cmd`): `mcp list` as `evals` goes from six claude.ai connectors (Gmail, Drive, Calendar, Docs, Nextcloud, Slack) to none |
| network | `egress.nft` (table `inet e2iso_egress`, unit `e2iso-egress.service`): for uid `evals` only, DNS to the local resolver and TCP 443 to Anthropic (160.79.104.0/23, 2607:6bc0::/48); everything else is rejected, loopback included (mochid, Caddy's admin port, llama-server) |
| files | `setfacl -m u:evals:---` on every copy of a held-out source or oracle in `targets.txt`, plus each task's `orig` and `store-orig` |
| runs | finished runs are `root:root 700` (`/srv/e2/finish.sh` locks each run after grading and metering), so a later run cannot read an earlier one's solutions; W2/W3 oracles stay in `RUN/sealed` (root, 700) and not in `run.json`, and `finish.sh` copies them in once the agents are stopped |

## Transcripts and one finish (2026-12-10, E2-iso-transcripts)

`finish_run.sh RUN STATUS` is the finish for every claude-harness run, E1 and E2 (`/srv/e2/finish.sh` calls
it with E2's status file). It stops the run, moves the run's transcripts (every agent-profile of the owner)
and Claude scratch folders to `/root/eval-transcripts` (`archive_transcripts.py`, root, 700), exposes the
sealed oracles, grades as the agents' user, meters, and locks the run. `meter.py` reads the archive beside
each live projects folder. The 23 runs finished before this were archived the same way: 128 items, every
run's token total the same before and after. `patch_e1.py` gave E1's older harness copy (`/srv/e1`) the
same oracle sealing, grader and meter code; that copy also holds `finish_run.sh` and
`archive_transcripts.py`. Restore: `restore.sh` (the box's copy in the backup directory is the one to run).
