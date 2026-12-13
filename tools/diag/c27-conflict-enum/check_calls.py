#!/usr/bin/env python3
"""Check the linked refresh entry points and the single enumeration site."""
import re
import subprocess
import sys

binary, = sys.argv[1:]
prefix = "lp_mochi_Mochi_Impl_Agent_"


def body(name):
    text = subprocess.check_output(
        ["objdump", "-d", "--disassemble=" + prefix + name, binary], text=True
    )
    if "<" + prefix + name + ">:" not in text:
        raise SystemExit("missing linked function: " + name)
    return text


for name in ["refreshActsOnRK", "refreshMergeOnRKL"]:
    text = body(name)
    assert prefix + "refreshOnFIKShared>" in text, name
    assert not re.search(r"refreshOnF[HI]K(?:Reads|M|V)>", text), name
    print(name + ": shared entry point")

# The existing RK -> RKL substitution leaves the unused RK body out of the
# linked binary. Verify the actual merge branch selected by the entry point.
assert prefix + "refreshMergeOnRKL>" in body("refreshActsOnRK")

for name in ["refreshOnFHKShared", "refreshOnFIKShared"]:
    assert prefix + "headConflictPaths>" in body(name), name
    print(name + ": shared conflict report")

text = body("headConflictPaths")
calls = re.findall(r"(?:call|jmp)\s+[^\n]*<lp_mochi_Mochi_Forge_Repo_files>", text)
assert len(calls) == 1, len(calls)
assert "Mochi_Forge_Repo_files>" not in body("conflictsHFiles")
print("headConflictPaths: exactly one Repo.files call; conflictsHFiles: zero")
