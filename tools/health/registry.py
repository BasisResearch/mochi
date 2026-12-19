#!/usr/bin/env python3
"""Which projects exist, from the registry -- never a list written here.

With the git hook steering every project to Mochi there will be tens to hundreds
of them, so the health view discovers them the way the server does:
`/etc/mochid/projects` (docs/mochid.md, "Projects"), read through
`mochid projects list FILE`, which resolves each row to
    NAME PORT STORE MIRROR GITHUB BRANCH
The file itself is parsed as a fallback, so the view still works on a box where
the binary moved: its rows are `NAME PORT GITHUB BRANCH` with `#` comments.

The daemon unit follows the server's own convention: `mochid` serves the project
called `mochi`, and every other project is `mochid-project@NAME`.

PUBLIC AND PRIVATE. The registry has no public/private column -- every row it
lists is published by `mochid projects caddy`. So privacy cannot be derived from
it, and this does NOT guess: a project is treated as private when it is named in
`projects.private` beside the registry (one name per line), and the health view
is private for every project regardless, because it is written under its own
directory and never under the public forge tree. `public_names()` is what a
public artefact may name; nothing else should be.
"""
import os
import subprocess

MOCHID = "/srv/mochid/bin/mochid"
REGISTRY = "/etc/mochid/projects"


def _rows_from_binary(registry, mochid):
    try:
        r = subprocess.run([mochid, "projects", "list", registry],
                           capture_output=True, text=True, timeout=60)
    except Exception:
        return None
    if r.returncode != 0:
        return None
    out = []
    for line in r.stdout.splitlines():
        f = line.split()
        if len(f) >= 3 and not line.startswith("#"):
            out.append({"name": f[0], "port": f[1], "store": f[2]})
    return out or None


def _rows_from_file(registry):
    out = []
    try:
        with open(registry, encoding="utf-8") as f:
            for line in f:
                line = line.split("#", 1)[0].strip()
                if not line:
                    continue
                f2 = line.split()
                if len(f2) >= 2:
                    out.append({"name": f2[0], "port": f2[1],
                                "store": "/srv/mochi" if f2[0] == "mochi"
                                         else "/srv/projects/" + f2[0]})
    except OSError:
        return []
    return out


def unit_of(name):
    """The systemd unit serving one project, by the server's own convention."""
    return "mochid" if name == "mochi" else "mochid-project@%s" % name


def private_names(registry=REGISTRY):
    """Projects named in `projects.private` beside the registry, one per line."""
    path = os.path.join(os.path.dirname(registry), "projects.private")
    names = set()
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                line = line.split("#", 1)[0].strip()
                if line:
                    names.add(line)
    except OSError:
        pass
    return names


def projects(registry=REGISTRY, mochid=MOCHID):
    """Every project the registry knows, with its unit and whether it is private."""
    rows = _rows_from_binary(registry, mochid) or _rows_from_file(registry)
    priv = private_names(registry)
    for r in rows:
        r["unit"] = unit_of(r["name"])
        r["private"] = r["name"] in priv
    return rows


def public_names(rows):
    """The names a public artefact may carry. Private ones are not among them."""
    return [r["name"] for r in rows if not r.get("private")]
