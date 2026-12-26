#!/usr/bin/env python3
"""Every heavy background unit on the box yields to agents and is bounded in memory.

WHY. The box runs several jobs that cost minutes of CPU and tens of gigabytes beside the
live daemon, and an agent waiting on a landing is competing with them for the same cores.
Measured on 2026-12-25: `mochi-mirror@mochi` (the forge rebuild, which runs after EVERY
landing) took 8 min 31 s of CPU and 13.2 GB at normal priority with no CPU or IO weight,
and `mochi-github-sync@mochi` 4 min 34 s and 13.1 GB with no priority and no memory bound
of any kind -- while a landing in the same hour spent 242 s in its planning child with four
requests contending for three slots. The units that were written with the problem in mind
(statements Nice=10, build-cache Nice=15, suite Nice=19) all yield; the two most expensive
did not, and nothing said so.

What this pins, per unit and not as a blanket rule: a nice level, a CPU and IO weight, a
memory ceiling, and an OOM preference so the kernel takes the job rather than a daemon.
`mochid` itself is deliberately NOT in this list: it is the thing everything else yields to.
"""
import re
import sys
from pathlib import Path

D = Path(__file__).resolve().parent
FAILED = 0

# unit -> (needs a memory ceiling?)  Every one of these is a background job that an agent
# is never waiting on. The nice level only has to be positive; which value is the author's.
HEAVY = {
    'mochi-mirror@.service': True,
    'mochi-github-sync@.service': True,
    'mochi-build-cache@.service': True,
    'mochi-statements@.service': True,
    'mochi-suite@.service': True,
    # vibux runs Mochi as user services from ~/mochi-host, so its suite gate is its own
    # unit (install-host-gates.sh). The invariant is the same whoever the manager is.
    # The statement gate there is the lead's mochi-host-statements@mochi.service, which is
    # not in this tree, so this cannot see it -- see SPEED-vibux-gates.
    'mochi-host-suite.service': True,
}


def check(what, got, want):
    global FAILED
    if got == want:
        print(f'  ok   {what}')
    else:
        print(f'  FAIL {what}: got {got!r}, want {want!r}')
        FAILED += 1


def setting(text, key):
    m = re.findall(rf'^{key}=(.*)$', text, re.M)
    return m[-1].strip() if m else None


def main():
    for unit, needs_memory in sorted(HEAVY.items()):
        path = D / unit
        if not path.is_file():
            check(f'{unit} exists', 'missing', 'present')
            continue
        text = path.read_text()
        nice = setting(text, 'Nice')
        check(f'{unit} yields CPU by nice level',
              nice is not None and int(nice) > 0, True)
        for key in ('CPUWeight', 'IOWeight'):
            v = setting(text, key)
            # The default is 100. Anything below it yields; absent does not.
            check(f'{unit} sets {key} below the default',
                  v is not None and int(v) < 100, True)
        if needs_memory:
            check(f'{unit} has a memory ceiling',
                  setting(text, 'MemoryMax') is not None, True)
            check(f'{unit} is the kernel\'s first choice under pressure, not a daemon',
                  (lambda v: v is not None and int(v) > 0)(setting(text, 'OOMScoreAdjust')), True)
    # The daemon is what the others yield TO: it must not be nice'd or weighted down.
    mochid = (D / 'mochid.service').read_text()
    check('mochid itself is not nice\'d', setting(mochid, 'Nice'), None)
    # A gate that cannot find `lake` produces no verdict at all, and a deploy that needs a
    # verdict then refuses for ever. vibux keeps no /opt/mochi-lean and its user manager's
    # PATH has no elan, so these two must carry one -- the box's system units inherit a
    # usable PATH and do not.
    for unit in ('mochi-host-suite.service',):
        text = (D / unit).read_text()
        paths = [v for v in re.findall(r'^Environment=PATH=(.*)$', text, re.M)]
        check(f'{unit} puts a lake on PATH',
              bool(paths) and '.elan/bin' in paths[-1], True)
        check(f'{unit} names the host bin directory',
              any('MOCHI_BIN_DIR=' in l for l in text.splitlines()), True)
    print('unit_priority_test: ' + ('ok' if not FAILED else 'FAILED'))
    return 1 if FAILED else 0


if __name__ == '__main__':
    sys.exit(main())
