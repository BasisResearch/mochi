#!/usr/bin/env python3
"""Build a fixture's PATH from the tools it actually needs.

A test that hardcodes PATH=/usr/bin:/bin is doing the right thing for the wrong reason:
it must not inherit whatever is on the developer's path, but that constant encodes an FHS
layout. On this NixOS box /usr/bin holds exactly one file (env) and /bin exactly one (sh),
so such a fixture cannot find curl, ssh or script at all -- and the failure arrives as
whatever the code under test says when a spawn fails, which is rarely "no PATH". That is
how `workspace gc` came to report "kept (status unavailable or timed out)" for a missing
curl, and why `tools/workspace_gc_test.py` sat failing in no gate.

So: name the tools, and let this resolve them. The fixture still does not inherit the
caller's PATH -- it gets a path containing exactly the directories its named tools live
in, and a clear error naming any tool that is missing instead of a puzzle later.

P6c's `default_search_path` in tools/validated_snapshot.py (2035) solves the same problem
by probing for an FHS layout and appending the system profile. The two should be one
helper once 2035 and this are on the same head; the difference is that this one makes the
fixture DECLARE its dependencies, which is what makes the missing-tool error good.

  from search_path import path_for
  env = dict(PATH=path_for("curl", "stat"), HOME=...)

As a command, for shell fixtures:

  PATH=$(python3 tools/search_path.py curl script sh) || exit 1
"""
import os
import shutil
import sys

__all__ = ["path_for", "MissingTool"]


class MissingTool(Exception):
    """A named tool is on no searched path, so the fixture cannot run honestly."""


def path_for(*tools, search=None):
    """A PATH holding the directory of each named tool, in the order given.

    `search` overrides where to look (default: the caller's PATH, which is the only
    place that knows where this machine keeps things). Directories are de-duplicated
    with the first mention kept, so an FHS host yields "/usr/bin" and nothing else --
    the same string those fixtures used to hardcode.
    """
    dirs, missing = [], []
    for tool in tools:
        found = shutil.which(tool, path=search)
        if not found:
            missing.append(tool)
            continue
        d = os.path.dirname(os.path.realpath(found))
        # keep the symlink's own directory too: /run/current-system/sw/bin/curl resolves
        # into /nix/store, and a tool that re-execs a sibling by name needs both
        for candidate in (os.path.dirname(found), d):
            if candidate and candidate not in dirs:
                dirs.append(candidate)
    if missing:
        raise MissingTool(
            "this fixture needs " + ", ".join(missing)
            + (" and it is" if len(missing) == 1 else " and they are") + " on none of "
            + (search or os.environ.get("PATH", "")) + "\n"
            "Install them or put them on PATH; the test cannot stand in for them.")
    return os.pathsep.join(dirs)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("usage: search_path.py TOOL [TOOL...]   # prints a PATH holding each")
    try:
        print(path_for(*sys.argv[1:]))
    except MissingTool as e:
        sys.exit(str(e))
