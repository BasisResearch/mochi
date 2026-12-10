#!/usr/bin/env python3
"""C15d: brute force of the typed per-task merge of coord/tasks.json (docs/proof-plan-fields.md).

The board is a JSON list of task objects written as json.dumps(d, indent=1,
ensure_ascii=False) + '\\n'. The typed reading (spec/Mochi/Fields/Board.lean):

* read: the file is split into tasks and each task into (field name, raw value
  text) by the board's layout, and kept only if printing it back gives the same
  bytes (so the merge never changes how a value is written);
* the fields: key (id) is the task's presence and key (id, field) its value's raw
  text; merged per key against the base (main's change where only main changed
  it, the workspace's where only the workspace did; both, differently: a
  conflict), which is Fields.hist3 / docOf_hist3;
* the orders (tasks, and each task's fields): mergeSeq of main's and the
  workspace's orders of the surviving names, keeping both as sublists, main's
  first at a shared place; None when the two orders disagree.

Checked here, over random boards and random concurrent edits by two agents:
1. read/print round trip on every board json.dumps writes, and read refuses
   other layouts (compact, indent=2);
2. the merge against an oracle that works on parsed JSON (per-key three-way,
   order: both sides' orders are sublists, nothing else appears);
3. completeness: edits to different tasks (field edits, detail appends, new
   tasks anywhere, deleted tasks, new fields) always merge clean, unless a side
   moved a task or a field (counted as `moved`: the merge then declines and the
   landing stays conflicted, as today);
4. same field to different values is a conflict on that key and only that key;
5. a task deleted on one side and given a value on the other never merges silently;
6. C15d-D1 (B): two appends to the same string field merge as base + main's addition +
   the workspace's (checked on the decoded strings, so escapes split correctly); any
   other edit of one field on both sides is a conflict.
Mutants (--mutant no-base|ignore-ws-order|mine-wins|no-appends|ws-first-append) must fail. (Workspace-first
at a shared place is as valid as main-first: the order is a choice, not checked.)

With --lean, every merge is also run through the Lean implementation
(tools/board_merge_run.lean, from spec/) and the two verdicts and texts must agree.

Usage: python3 tools/board_merge_check.py SEED N [--mutant M | --lean]
"""
import json, random, sys

def dumps(d):
    return json.dumps(d, indent=1, ensure_ascii=False) + '\n'

# ---- the typed reading (mirrors Board.lean) ----

def scan_str(r):
    """The rest of a JSON string after its opening quote: (up to and including the closing quote, rest)."""
    i = 0
    while i < len(r):
        if r[i] == '"': return r[:i+1], r[i+1:]
        i += 2 if r[i] == '\\' else 1
    return None

def one_line(v):
    if v.endswith(','): v = v[:-1]
    if v.startswith('"'):
        sc = scan_str(v[1:]); return sc is not None and sc[1] == ''
    return v in ('true', 'false', 'null', '[]', '{}') or (v != '' and all(c.isdigit() or c in '-.eE+' for c in v))

def raw_board(s):
    if s == '[]\n': return []
    ls = s.split('\n')
    if ls[0] != '[' or ls[-1] != '' or len(ls) < 2 or ls[-2] != ']': return None
    tasks, cur, opn = [], None, False
    for ln in ls[1:-2]:
        if cur is None:
            if ln != ' {': return None
            cur, opn = [], False
        elif not opn:
            if ln in (' }', ' },'): tasks.append(cur); cur = None; continue
            if not ln.startswith('  "'): return None
            sc = scan_str(ln[3:])
            if sc is None or not sc[1].startswith(': '): return None
            name, val = '"' + sc[0], sc[1][2:]
            if val.endswith('[') or val.endswith('{'): opn = True
            elif not one_line(val): return None
            cur.append([name, val])
        else:
            if not cur: return None
            if ln in ('  ]', '  ],', '  }', '  },'): cur[-1][1] += '\n' + ln; opn = False
            elif ln.startswith('   '): cur[-1][1] += '\n' + ln
            else: return None
    if cur is not None: return None
    out = []
    for t in tasks:
        fs = []
        for k, (name, val) in enumerate(t):
            if k < len(t) - 1:
                if not val.endswith(','): return None
                val = val[:-1]
            fs.append((name, val))
        ids = [v for n, v in fs if n == '"id"']
        if len(ids) != 1: return None
        out.append((ids[0], fs))
    return out

def read_board(s):
    """[(id_raw, [(name_raw, val_raw)])] or None (mirrors Board.readBoard)."""
    b = raw_board(s)
    if b is None or print_board(b) != s: return None
    if len({i for i, _ in b}) != len(b): return None
    if any(len({n for n, _ in fs}) != len(fs) for _, fs in b): return None
    return b

def print_board(b):
    if not b: return '[]\n'
    def task(fs):
        return ' {\n' + ',\n'.join(f'  {n}: {v}' for n, v in fs) + '\n }'
    return '[\n' + ',\n'.join(task(fs) for _, fs in b) + '\n]\n'

def doc_of(b):
    d = {}
    for i, fs in b:
        d[(i,)] = ''
        for n, v in fs: d[(i, n)] = v
    return d

def merge_seq(h, n, first='main'):
    """Both orders as sublists; main's first at a shared place. None if they disagree."""
    out = []
    while h or n:
        if not h: out += n; break
        if not n: out += h; break
        x, y = h[0], n[0]
        if x == y: out.append(x); h = h[1:]; n = n[1:]
        elif first == 'main' and x not in n: out.append(x); h = h[1:]
        elif y not in h: out.append(y); n = n[1:]
        elif first != 'main' and x not in n: out.append(x); h = h[1:]
        else: return None
    return out

def append_m(b, h, n):
    """C15d-D1 (B): both sides only appended to the base string: base + main's + workspace's."""
    if b is None or h is None or n is None: return None
    if not all(len(x) >= 2 and x[0] == '"' and x[-1] == '"' for x in (b, h, n)): return None
    B, Hh, Nn = b[:-1], h[:-1], n[:-1]
    if not (Hh.startswith(B) and Nn.startswith(B) and Hh != B and Nn != B): return None
    return Hh + Nn[len(B):] + '"'

def merge3(B, H, N, mutant=None):
    """('ok', text) | ('conflict', keys) | ('decline', why)."""
    b, h, n = read_board(B), read_board(H), read_board(N)
    if b is None or h is None or n is None: return ('decline', 'unparsed')
    db, dh, dn = doc_of(b), doc_of(h), doc_of(n)
    if mutant == 'no-base': db = dh
    keys = set(db) | set(dh) | set(dn)
    both = lambda k: dh.get(k) != db.get(k) and dn.get(k) != db.get(k) and dh.get(k) != dn.get(k)
    app = (lambda k: None) if mutant == 'no-appends' else (lambda k: append_m(db.get(k), dh.get(k), dn.get(k)))
    conf = sorted(k for k in keys if both(k) and app(k) is None)
    if conf and mutant != 'mine-wins': return ('conflict', conf)
    dm = {}
    for k in keys:
        v = dh.get(k) if dh.get(k) != db.get(k) and not (mutant == 'mine-wins' and k in conf) else dn.get(k)
        if both(k) and app(k) is not None:
            v = app(k)
            if mutant == 'ws-first-append': v = db[k][:-1] + dn[k][len(db[k])-1:-1] + dh[k][len(db[k])-1:]
        if v is not None: dm[k] = v
    alive = [k[0] for k in dm if len(k) == 1]
    first = 'main'
    if mutant == 'ignore-ws-order':
        merge_seq_ = lambda a, c, _f: a + [y for y in c if y not in a]
    else:
        merge_seq_ = merge_seq
    ids = merge_seq_([i for i, _ in h if i in alive], [i for i, _ in n if i in alive], first)
    if ids is None: return ('decline', 'task order')
    hf, nf = dict(h), dict(n)
    out = []
    for i in ids:
        names = [k[1] for k in dm if len(k) == 2 and k[0] == i]
        fo = merge_seq_([x for x, _ in hf.get(i, []) if x in names], [x for x, _ in nf.get(i, []) if x in names], first)
        if fo is None: return ('decline', 'field order')
        if sorted(fo) != sorted(names): return ('decline', 'fields of a missing task')
        out.append((i, [(x, dm[(i, x)]) for x in fo]))
    if len(out) != len(alive) or any(len(k) == 2 and k[0] not in ids for k in dm):
        return ('decline', 'fields of a deleted task')
    t = print_board(out)
    if read_board(t) != out: return ('decline', 'print')
    return ('ok', t)

# ---- the oracle, on parsed JSON ----

def is_sub(a, b):
    it = iter(b); return all(x in it for x in a)

def oracle_ok(B, H, N, text):
    b, h, n, m = (json.loads(x) for x in (B, H, N, text))
    ix = lambda d: {t['id']: t for t in d}
    bi, hi, ni, mi = ix(b), ix(h), ix(n), ix(m)
    for i in set(bi) | set(hi) | set(ni):
        def pick(f):
            vb = bi.get(i, {}).get(f, KeyError) if i in bi else KeyError
            vh = hi.get(i, {}).get(f, KeyError) if i in hi else KeyError
            vn = ni.get(i, {}).get(f, KeyError) if i in ni else KeyError
            if (isinstance(vb, str) and isinstance(vh, str) and isinstance(vn, str) and vh != vb and vn != vb
                    and vh != vn and vh.startswith(vb) and vn.startswith(vb)):
                return vb + vh[len(vb):] + vn[len(vb):]
            return vh if vh != vb else vn
        pres = (i in hi) if ((i in hi) != (i in bi)) else (i in ni)
        if pres != (i in mi): return f'presence of {i}'
        if not pres: continue
        for f in set(bi.get(i, {})) | set(hi.get(i, {})) | set(ni.get(i, {})):
            want = pick(f)
            got = mi[i].get(f, KeyError)
            if want != got: return f'{i}.{f}'
    mo = [t['id'] for t in m]
    if not is_sub([t['id'] for t in h if t['id'] in mi], mo): return 'main order'
    if not is_sub([t['id'] for t in n if t['id'] in mi], mo): return 'workspace order'
    for t in m:
        i = t['id']
        for side in (hi, ni):
            if i in side and not is_sub([f for f in side[i] if f in t], list(t)): return f'field order {i}'
    return None

def moved(b, s):
    """Some task, or some field of a task, kept by `s` changed place relative to the others kept."""
    si = {t['id']: t for t in s}
    bo = [t['id'] for t in b if t['id'] in si]
    so = [t['id'] for t in s if t['id'] in {x['id'] for x in b}]
    if bo != so: return True
    for t in b:
        if t['id'] in si:
            u = si[t['id']]
            if [f for f in t if f in u] != [f for f in u if f in t]: return True
    return False

# ---- random boards and edits ----

WORDS = ['merge', 'heads', 'lean', 'café', 'naïve', 'x"y', 'a\\b', 'line\nbreak', 'tab\t', '→', 'ok']

def rstr(r):
    return ' '.join(r.choice(WORDS) for _ in range(r.randint(1, 4)))

def rval(r, f):
    if f == 'crit': return r.random() < 0.5
    if f == 'dep': return [rstr(r) for _ in range(r.randint(0, 3))]
    if f == 'stages': return [{'name': rstr(r), 'state': r.choice(['done', 'todo'])} for _ in range(r.randint(0, 2))]
    if f == 'accepted_at' and r.random() < 0.3: return None
    return rstr(r)

FIELDS = ['group', 'id', 'title', 'owner', 'state', 'blocked_on', 'dep', 'stages', 'crit', 'detail', 'evidence', 'accepted_at']

def rtask(r, i):
    fs = [f for f in FIELDS if f == 'id' or r.random() < 0.6]
    r.shuffle(fs)
    return {f: (i if f == 'id' else rval(r, f)) for f in fs}

def rboard(r, nid):
    return [rtask(r, f'T{nid()}') for _ in range(r.randint(0, 6))]

def edit(r, d, nid, mine=None):
    """One agent's edits; `mine`: the task ids it may touch (None: any)."""
    d = json.loads(json.dumps(d))
    for _ in range(r.randint(1, 4)):
        ts = [t for t in d if mine is None or t['id'] in mine]
        op = r.random()
        if op < 0.3 and ts:
            t = r.choice(ts); f = r.choice([f for f in FIELDS if f != 'id'])
            t[f] = rval(r, f)
        elif op < 0.45 and ts:
            t = r.choice(ts)
            if 'detail' in t and isinstance(t['detail'], str): t['detail'] += ' | ' + rstr(r)
            else: t['detail'] = rstr(r)
        elif op < 0.65:
            t = rtask(r, f'T{nid()}')
            if mine is not None: mine.add(t['id'])
            d.insert(r.randint(0, len(d)), t)
        elif op < 0.75 and ts:
            t = r.choice(ts); d.remove(t)
        elif op < 0.85 and ts:
            t = r.choice(ts); fs = [f for f in t if f != 'id']
            if fs: del t[r.choice(fs)]
    return d

def lean_merge(B, H, N):
    import os, subprocess, tempfile
    with tempfile.TemporaryDirectory() as t:
        ps = [os.path.join(t, x) for x in ('b', 'h', 'n', 'o')]
        for p_, x in zip(ps, (B, H, N)): open(p_, 'w').write(x)
        here = os.path.dirname(os.path.abspath(__file__))
        r = subprocess.run(['lake', 'env', 'lean', '--run', os.path.join(here, 'board_merge_run.lean')] + ps,
                           cwd=os.path.join(here, '..', 'spec'), capture_output=True, text=True)
        v = r.stdout.split()[0] if r.stdout else 'error'
        v = {'merged': 'ok', 'declined': 'decline'}.get(v, v)
        return (v, open(ps[3]).read() if v == 'ok' else None)

def main():
    seed, n = int(sys.argv[1]), int(sys.argv[2])
    mutant = sys.argv[4] if len(sys.argv) > 4 and sys.argv[3] == '--mutant' else None
    lean = len(sys.argv) > 3 and sys.argv[3] == '--lean'
    r = random.Random(seed)
    c = [0]
    def nid():
        c[0] += 1; return c[0]
    stats = dict(ok=0, conflict=0, decline=0, disjoint=0, moved=0, same_field=0, appends=0, delete_edit=0)
    fails = 0
    def fail(msg):
        nonlocal fails
        fails += 1
        if fails <= 5: print('FAIL', msg)
    # 1. round trip and layout refusal
    for _ in range(n // 10 + 1):
        d = rboard(r, nid)
        s = dumps(d)
        bd = read_board(s)
        if bd is None or print_board(bd) != s: fail(f'round trip {s!r}')
        if d and read_board(json.dumps(d, indent=2, ensure_ascii=False) + '\n') is not None: fail('indent=2 read')
        if d and read_board(json.dumps(d) + '\n') is not None: fail('compact read')
    for _ in range(n):
        base = rboard(r, nid)
        kind = r.random()
        if kind < 0.5:
            # 3. different tasks: split the ids between the agents
            ids = [t['id'] for t in base]
            r.shuffle(ids)
            k = r.randint(0, len(ids))
            ma, mb = set(ids[:k]), set(ids[k:])
            h, w = edit(r, base, nid, ma), edit(r, base, nid, mb)
        else:
            h, w = edit(r, base, nid), edit(r, base, nid)
        B, H, N = dumps(base), dumps(h), dumps(w)
        res = merge3(B, H, N, mutant)
        stats[res[0]] += 1
        if lean:
            lv = lean_merge(B, H, N)
            if lv[0] != res[0] or (res[0] == 'ok' and lv[1] != res[1]): fail(f'lean disagrees: {lv[0]} vs {res[0]}')
        if kind < 0.5:
            stats['disjoint'] += 1
            if moved(base, h) or moved(base, w): stats['moved'] += 1
            elif res[0] != 'ok': fail(f'disjoint edits did not merge: {res}')
        if res[0] == 'ok':
            why = oracle_ok(B, H, N, res[1])
            if why: fail(f'merge wrong at {why}')
        # 4. same field to different values: exactly the differing keys conflict
        bi = {t['id']: t for t in base}
        hi = {t['id']: t for t in h}; ni = {t['id']: t for t in w}
        isapp = lambda vb, vh, vn: (isinstance(vb, str) and isinstance(vh, str) and isinstance(vn, str)
                                    and vh.startswith(vb) and vn.startswith(vb))
        both = [(i, f) for i in bi if i in hi and i in ni
                for f in set(hi[i]) & set(ni[i]) & set(bi[i])
                if hi[i][f] != bi[i][f] and ni[i][f] != bi[i][f] and hi[i][f] != ni[i][f]]
        real = [(i, f) for i, f in both if not isapp(bi[i][f], hi[i][f], ni[i][f])]
        if real:
            stats['same_field'] += 1
            if res[0] != 'conflict': fail(f'same field not a conflict: {real} -> {res[0]}')
        if both and not real:
            stats['appends'] += 1
        appk = {(json.dumps(i, ensure_ascii=False), json.dumps(f, ensure_ascii=False)) for i, f in both if (i, f) not in real}
        if res[0] == 'conflict' and appk & {tuple(k) for k in res[1]}:
            fail(f'two appends conflicted: {appk} -> {res}')
        # 5. deleted on one side, edited on the other
        sets = lambda side, i: any(f not in bi[i] or side[i][f] != bi[i][f] for f in side[i])
        de = [i for i in bi if (i not in hi and i in ni and sets(ni, i)) or (i not in ni and i in hi and sets(hi, i))]
        if de:
            stats['delete_edit'] += 1
            if res[0] == 'ok': fail(f'delete/edit merged silently: {de}')
    print(f'board_merge_check seed {seed}: {n} merges {stats}; {fails} failures' + (f' (mutant {mutant})' if mutant else ''))
    sys.exit(1 if fails else 0)

main()
