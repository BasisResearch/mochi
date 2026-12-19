# The dashboard server as it actually is

HOST, 2026-12-18, read over SSH with the key Kiran approved. **Read only: nothing was
changed, and nothing will be until the lead has seen a diff and said go.**

| | |
|---|---|
| OS | Ubuntu 26.04 LTS, kernel 7.0.0-15-generic |
| CPU | 4 cores |
| RAM | 7,932,000 kB (7.6 GiB) |
| Disk | `/dev/sda1`, 150 G, **142 G used, 7.3 G free, 96%** |

The brief said "~7.8 GB disk free". It is **7.3 G, at 96%**. `/opt/pldb` alone is 12 G,
`/opt/android-sdk` 4.7 G, `/opt/dashboard` 4.1 G, `/opt/flutter` 2.1 G.

## It serves four sites, not three

`/etc/nginx/sites-enabled/` holds `dashboard.conf`, `pldb.conf`, `plwiki.conf` and
**`razzle.conf`**, which the brief did not mention:

| Site | nginx upstream |
|---|---|
| `dashboard.kirancodes.me` | `127.0.0.1:8080`, with `/` paths proxied to `:8090` |
| `pldb.kirancodes.me` | `127.0.0.1:8095`, plus Anubis on `:8097` |
| `plwiki.kirancodes.me` | `127.0.0.1:8100`, plus Anubis on `:8101` |
| `razzle.kirancodes.me` | **`127.0.0.1:7878`** — "the public studio" from `/opt/razzle` |

So **Razzle already owns port 7878**, which is Mochi's daemon port everywhere else. The
mirror on this box must not use 7878, and anyone transplanting Mochi's Caddy or unit
config here without noticing would take Kiran's studio down. That is the single most
likely way to break this server by accident, so it is worth saying twice.

**Port 7900, the one I proposed for the tunnel, is free.** Nothing in 78xx–79xx is
listening except 7878.

## kiranbot

The lead's instruction included "zoomerlip's llama-server (kiranbot) must not be
disturbed". I looked for it here and **did not find it**: no `llama`, `kiranbot` or
`zoomer` unit in `/etc/systemd/system`, none in `systemctl list-units --all`, no matching
process, and nothing listening that looks like it. Either it is on another machine
("zoomerlip" is not this host) or it is not running. I am not treating that as "it does
not exist" — I am reporting that I looked on this box and it is not here, and I would
rather be told where it is than find out by colliding with it.

## What this means for the front door

Nothing in the design changes, and two numbers get tighter:

* **The added nginx config stays one `server` block plus one `upstream`.** No existing
  block is edited. The four sites above each terminate their own TLS from
  `/etc/letsencrypt/live/<name>/`, so `mochi.kirancodes.me` is one more certificate on a
  box already doing this four times.
* **Disk is now the binding constraint, and `build-cache` must be excluded** (board
  `H19-mirror-www`). The mirror needs 446 MB of stores, 95 MB of footprint tables and
  about 3.5 GB of forge pages — roughly 4.1 GB against 7.3 GB free on a disk at 96%.
  That leaves about 3.2 GB of headroom on a machine whose own sites are still growing,
  which is thin enough that the per-project cap and the headroom check in
  `H6-mirror-disk` stop being nice-to-have.
* **Memory is fine, but only because the mirror is mapped.** 7.6 GiB of RAM, already
  running postgres, nginx, two Anubis instances, plwiki, pldb, dashboard and Razzle. The
  measured mapped daemons are 538 MB (`mochi`), 426 MB (`kensa`) and 228 MB (`cove`),
  1.19 GB together. A *loaded* daemon on the `mochi` store alone is 7.13 GB and would
  not fit at all. So `--footprint` is not a tuning choice on this box, it is the
  difference between working and not, and the unit must say it explicitly rather than
  rely on a default that the binary I tested did not apply.

## Proposed, not done

Before anything is changed here I will put in front of the lead: the exact nginx server
block, the exact `authorized_keys` line for a forwarding-only `mochi-tunnel` account, and
the `systemctl`/`nginx -t` commands, with a backup of every file touched and a one-line
rollback for each. The test hostname is `H5-test-hostname` and still unanswered.
