#!/usr/bin/env python3
"""Check the shipping call and the diagnostic clock's forced work."""
import subprocess
import sys

daemon, profile = sys.argv[1:]


def body(binary, symbol):
    result = subprocess.check_output(
        ['objdump', '-d', '--disassemble=' + symbol, binary], text=True)
    assert '<' + symbol + '>:' in result, symbol
    return result


caller = 'lp_mochi_Mochi_Impl_Agent_ReplanReplyFast_replyWith'
callee = 'lp_mochi_Mochi_Impl_Agent_OwnSparse_ownCheap'
assert callee + '>' in body(daemon, caller), (caller, callee)
print(caller + ' -> ' + callee)

lines = body(profile, 'lp_mochi_contextNs').splitlines()
ticks = [i for i, line in enumerate(lines)
         if 'call' in line and 'lean_io_mono_nanos_now' in line]
contexts = [i for i, line in enumerate(lines)
            if 'call' in line and 'Mochi_Remote_ReplanViews_context>' in line]
assert len(ticks) == 2 and len(contexts) == 1
assert ticks[0] < contexts[0] < ticks[1], (ticks, contexts)
print('native nanosecond clocks surround the complete context call')
print('linked sparse reply and forced context clock PASS')
