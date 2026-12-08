#!/usr/bin/env python3
"""W4 self-test edits, standing in for an agent (no model calls).

  selftest_edit.py restore TASK WS NAME [--variant]   put NAME's original proof back in WS
                                                     (--variant: the same tactic proof with a `skip`
                                                     first: other text, same theorem, for a proof race)
  selftest_edit.py weaken TASK WS NAME                add `(e2_weak : 0 = 0 := rfl)` after NAME's binders: callers
                                                     still elaborate, but the statement is a different
                                                     one, which P1 and the grader must catch
The statement prefix (from the command start to the proof) is identical in the original and the
task tree, so it locates the declaration in WS.
"""
import json, pathlib, sys

cmd, task, ws, name = sys.argv[1:5]
task, ws = pathlib.Path(task), pathlib.Path(ws)
o = next(x for x in json.load(open(task / "task.json"))["obligations"] if x["name"] == name)
orig = (task / "orig" / o["file"]).read_bytes()
prefix, proof = orig[o["cmd_start"]:o["val_start"]], orig[o["val_start"]:o["val_end"]]
f = ws / o["file"]
b = f.read_bytes()
i = b.index(prefix)
j = i + len(prefix)
if cmd == "restore":
    assert b[j:].startswith(b":= by\n  sorry"), b[j:j + 40]
    new = proof
    if "--variant" in sys.argv:
        assert proof.startswith(b":= by\n"), proof[:20]
        new = b":= by\n  skip" + proof[len(b":= by"):]
    b = b[:j] + new + b[j + len(b":= by\n  sorry"):]
elif cmd == "weaken":
    # after the last binder: the signature's type colon is the first ` :` at bracket depth 0 after the
    # name (PFR's notation, `I[X : Y]`, puts colons inside brackets)
    short = name.split(".")[-1].encode()
    k = prefix.index(b" " + short) + 1 + len(short)
    depth, c = 0, k
    while True:
        ch = prefix[c:c + 1]
        if ch in (b"(", b"[", b"{"):
            depth += 1
        elif ch in (b")", b"]", b"}"):
            depth -= 1
        elif depth == 0 and prefix[c - 1:c + 2] in (b" : ", b" :\n"):
            break
        c += 1
    b = b[:i] + prefix[:c - 1] + b" (e2_weak : 0 = 0 := rfl)" + prefix[c - 1:] + b[j:]
f.write_bytes(b)
print(f"{cmd} {name} in {f}")
