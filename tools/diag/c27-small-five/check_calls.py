#!/usr/bin/env python3
"""Require the shipping snapshot to use direct array comparison and an old control."""
import subprocess
import sys


def body(binary, symbol):
    text = subprocess.check_output(['objdump', '-d', '--disassemble='+symbol, binary], text=True)
    assert '<'+symbol+'>:' in text, symbol
    return text


def main():
    daemon, profile = sys.argv[1:]
    prefix = 'lp_mochi_Mochi_Impl_Agent_SnapshotMemo_'
    wanted = prefix+'lineOpsTA___redArg'
    new = body(daemon, wanted)
    boxed = prefix+'snapshotT___lam__0___boxed'
    caller = prefix+'snapshotT___lam__0'
    assert caller+'>' in body(daemon, boxed), (boxed, caller)
    assert wanted+'>' in body(daemon, caller), (caller, wanted)
    assert 'BuiltRootsStream_same>' in new or 'BuiltRootsStream_go>' in new
    assert 'eqLinesB>' not in new
    reference = body(profile, 'lp_mochi_Reference_snapshotLines___redArg')
    assert 'eqLinesB>' in reference and 'BuiltRootsStream' not in reference
    print('shipping snapshot cached-array comparator and independent old body PASS')


if __name__ == '__main__':
    main()
