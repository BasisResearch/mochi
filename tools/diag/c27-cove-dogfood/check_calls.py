#!/usr/bin/env python3
"""Check that the compiled shipping callers select the proved optimization."""
import argparse
import json
from pathlib import Path
import re

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('workspace', type=Path)
a = p.parse_args()
ir = a.workspace / 'spec/.lake/build/ir'
refresh = (ir / 'Mochi/Hot/RefreshOpen.c').read_text()
shared = (ir / 'Mochi/Impl/Agent/RecreatedShared.c').read_text()
main = (ir / 'Main.c').read_text()
tail = (ir / 'Mochi/Shell/AppendCheckB.c').read_text()
calls = lambda text, name: len(re.findall(r'=\s*' + re.escape(name) + r'\(', text))
entry = shared.index('LEAN_EXPORT lean_object* lp_mochi_Mochi_Impl_Agent_recreatedShared(',
                     shared.index('LEAN_EXPORT lean_object* lp_mochi_Mochi_Impl_Agent_recreatedShared(') + 1)
checks = {
    'refresh_calls_shared': calls(refresh, 'lp_mochi_Mochi_Impl_Agent_recreatedShared') == 1,
    'refresh_does_not_call_original': calls(refresh, 'lp_mochi_Mochi_Impl_Agent_recreated') == 0,
    'shared_has_two_enumerations': calls(shared, 'lp_mochi_Mochi_Impl_Agent_liveKeys') == 2,
    'shared_enumerations_outside_loop': calls(shared[:entry], 'lp_mochi_Mochi_Impl_Agent_liveKeys') == 0,
    'full_pull_calls_array_guard': calls(main, 'lp_mochi_Mochi_Shell_appendedIsB') == 1,
    'array_guard_calls_mapped_equality': calls(tail, 'mochi_mmap_eq') == 1,
    'array_guard_does_not_copy_tail': calls(tail, 'mochi_mmap_slice') == 0,
}
print(json.dumps(checks, indent=2))
assert all(checks.values()), 'compiled optimization routing failed'
