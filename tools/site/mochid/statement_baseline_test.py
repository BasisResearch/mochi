#!/usr/bin/env python3
"""Run the real box checker with small IO fixtures: a red verdict stays red."""
import json
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def executable(path, text):
    path.write_text(text)
    path.chmod(0o755)


def main():
    script = Path(__file__).resolve().with_name("mochi-statement-check")
    with tempfile.TemporaryDirectory(prefix="mochi-statement-baseline-") as tmp:
        root = Path(tmp).resolve()
        bindir = root / "bin"
        bindir.mkdir()
        store = root / "store/.mochi"
        store.mkdir(parents=True)
        (store / "log").write_text("stable log\n")
        state = root / "state"
        state.mkdir()
        (state / "last.nodes").write_text("1781")
        (state / "last.nodes.decls").write_text("decls1781")
        (state / "last.at").write_text("1781\n")
        # Same five invariants as1789, with the atomic green receipt replacing
        # the three independently mutable legacy baseline files.
        (state / "green.json").write_text(json.dumps(dict(
            schema=2, at=1781, heads=[1781], context=None, nodes="last.nodes",
            nodes_sha256=hashlib.sha256(b"1781").hexdigest(),
            decls_sha256=hashlib.sha256(b"decls1781").hexdigest())))
        (bindir / "mochi-project-env").write_text(f'''
project() {{ NAME=mochi; PORT=7890; STORE='{store.parent}'; BIN='{bindir}'; }}
is_private() {{ return 1; }}
headws() {{
 mkdir -p "$1/ws/$2/spec/Mochi"
 mkdir -p "$1/ws/$2/.mochi"
 echo "$CASE_AT" > "$1/ws/$2/.mochi/at"
 echo 'leanprover/lean4:v4.34.1' > "$1/ws/$2/spec/lean-toolchain"
 touch "$1/ws/$2/spec/Mochi.lean"
}}
''')
        executable(bindir / "mochi", r'''#!/usr/bin/env python3
import json, os, pathlib, sys
at = int(os.environ['CASE_AT'])
if sys.argv[1] == 'log':
    print(json.dumps({'changes': [dict(id=1781, deps=[], landed=True)] +
        ([dict(id=at, deps=[1781], landed=True)] if at != 1781 else [])}))
elif sys.argv[1:3] == ['workspace', 'new']:
    n = sys.argv[3]; root = pathlib.Path('ws') / n
    (root / '.mochi').mkdir(parents=True)
    b = sys.argv[sys.argv.index('--base') + 1]
    marker = 'view ' + str(at) if b == 'head' else b
    base = {'view': [at]} if b == 'head' else int(b)
    (root / '.mochi/base').write_text(marker)
    (root / 'spec/Mochi').mkdir(parents=True)
    (root / 'spec/lean-toolchain').write_text('leanprover/lean4:v4.34.1')
    (root / 'spec/Mochi.lean').touch()
    print(json.dumps(dict(base=base, conflicted=[])))
''')
        toolchain = root / "lean/leanprover--lean4---v4.34.1/bin"
        toolchain.mkdir(parents=True)
        executable(toolchain / "lake", '#!/bin/sh\nexit "${BUILD_RC:-0}"\n')
        executable(bindir / "leanfacts", '''#!/bin/sh
case "$1" in
 tree-nodes)
   echo "$CASE_AT" > "$4"; echo "decls$CASE_AT" > "$4.decls" ;;
 tree-check)
   printf '%s\n' "$(cat "$2")" >> "$TRACE"
   ok=false; [ "$CASE_RC" != 0 ] || ok=true
   printf '{"ok": %s, "statements_changed": [], "spec_defs_changed": []}\n' "$ok"
   [ "$CASE_RC" != 4 ] || echo 'different toolchains' >&2
   exit "$CASE_RC" ;;
 *) exit 99 ;;
esac
''')
        # The real script sets PATH to toolchain:/usr/bin:/bin on the box.
        # Supply the laptop's ordinary Unix tools through this test toolchain.
        for name in ("rsync", "find", "sed", "sort", "date", "cat", "mv", "stat", "rm", "python3"):
            target = shutil.which(name)
            if target:
                (toolchain / name).symlink_to(target)
        env = dict(os.environ, MOCHI_BIN_DIR=str(bindir), MOCHI_STATEMENTS_DIR=str(state),
                   MOCHI_WWW=str(root / "www"), MOCHI_BUILD_CACHE=str(root / "cache"),
                   MOCHI_LEAN=str(root / "lean"), TRACE=str(root / "trace"))
        for at, rc, build in [(1784, 3, 0), (1784, 3, 0), (1784, 4, 0),
                              (1784, 0, 1), (1786, 0, 0)]:
            result = subprocess.run(["sh", str(script)],
                                    env=dict(env, CASE_AT=str(at), CASE_RC=str(rc), BUILD_RC=str(build)),
                                    capture_output=True, text=True)
            assert result.returncode == (0 if at == 1786 else 1), result.stderr
            expected = "1786" if at == 1786 else "1781"
            green = json.loads((state / "green.json").read_text())
            assert green["at"] == int(expected), (result.stderr, green)
            nodes = state / green["nodes"]
            assert nodes.read_text().strip() == expected
            assert Path(str(nodes) + ".decls").read_text().strip() == "decls" + expected
            assert hashlib.sha256(nodes.read_bytes()).hexdigest() == green["nodes_sha256"]
            assert hashlib.sha256(Path(str(nodes) + ".decls").read_bytes()).hexdigest() == green["decls_sha256"]
        records = json.loads((root / "www/statements/mochi.json").read_text())
        records = [r for r in records if not r.get("checking")]
        assert [r["from"] for r in records] == [1781] * 5, records
        assert [r["exit"] for r in records] == [3, 3, 4, 5, 0], records
        assert records[2]["ok"] is False and "incomparable" in records[2]
        assert records[0]["ok"] is False and records[-1]["ok"] is True
        assert (root / "trace").read_text().splitlines() == ["1781"] * 4
        print("PASS: 5 box-checker cases; repeated red, incomparable and failed build keep 1781; restored1786 alone advances")


if __name__ == "__main__":
    main()
