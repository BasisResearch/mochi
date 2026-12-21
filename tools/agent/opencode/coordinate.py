#!/usr/bin/env python3
"""Launch an isolated OpenCode worker with Mochi notifications. Preserve model and permissions."""
import json, os, pathlib, sys


def enable(env, mochi):
    if env.get("MOCHI_COORDINATE") == "0":
        return env
    plugin = pathlib.Path(__file__).resolve().with_name("mochi.js")
    config = json.loads(env.get("OPENCODE_CONFIG_CONTENT") or "{}")
    plugins = config.setdefault("plugin", [])
    if plugin.as_uri() not in plugins:
        plugins.append(plugin.as_uri())
    return dict(env, OPENCODE_CONFIG_CONTENT=json.dumps(config), MOCHI_COORDINATE="1",
                MOCHI_CMD="../bin", MOCHI_COORD_BIN=mochi,
                MOCHI_HOOK=str(plugin.parent.parent / "mochi_hook.py"))


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit("usage: coordinate.py /path/to/mochi OPENCODE_ARGS...")
    os.execvpe("opencode", ["opencode", *sys.argv[2:]], enable(os.environ, sys.argv[1]))
