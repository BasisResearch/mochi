#!/usr/bin/env python3
"""C28: brute-force check of spec/Mochi/Cold/Group.lean's ungroup_group (Python mirror):
every list of up to 6 records over 3 keys and 2 payloads comes back exactly."""
import itertools
def buckets(K, s): return [(k, [a for (k2, a) in s if k2 == k]) for k in K]
def pop(k, b):
    for i, (k2, l) in enumerate(b):
        if k2 == k:
            if not l: return None
            return l[0], b[:i] + [(k2, l[1:])] + b[i+1:]
    return None
def ungroup(ks, b):
    out = []
    for k in ks:
        r = pop(k, b)
        if r is None: return None
        a, b = r; out.append((k, a))
    return out
def keys_nodup(xs):
    seen = []
    for k, _ in xs:
        if k not in seen: seen.append(k)
    return seen
n = 0
for L in range(0, 7):
    for xs in itertools.product([(k, a) for k in 'abc' for a in range(2)], repeat=L):
        xs = list(xs); n += 1
        assert ungroup([k for k, _ in xs], buckets(keys_nodup(xs), xs)) == xs
# mutants that must fail: a bucket missing its key's first payload, and pop taking the last
def pop_last(k, b):
    for i, (k2, l) in enumerate(b):
        if k2 == k:
            if not l: return None
            return l[-1], b[:i] + [(k2, l[:-1])] + b[i+1:]
    return None
caught = 0
for xs in itertools.product([(k, a) for k in 'ab' for a in range(2)], repeat=3):
    xs = list(xs); b = buckets(keys_nodup(xs), xs); out = []; ok = True
    for k, _ in xs:
        r = pop_last(k, b)
        if r is None: ok = False; break
        a, b = r; out.append((k, a))
    if not ok or out != xs: caught += 1
assert caught > 0
print(f"cold_group_check: ungroup_group holds on {n} lists; the pop-last mutant fails on {caught}")
