"""Brute force for C25 P3, option (A) of C25-D3 (docs/proof-plan-c25.md).

Agents add whole declarations to one Lean file, and some also prove (edit) an
existing declaration. Agents start from main's view at random times and land
one after another. A landing whose new declarations go at a place (between
two adjacent declarations of its view) where main has gained declarations it
has not seen is *rebased* when every change that added them made only
whole-declaration additions ("pure"): its past gains those changes, and its
snapshot is its text with main's blocks spliced in, its own blocks after
them, taken against the larger view. Otherwise it lands as today.

Checks, on histories where every landing that met an unseen block was rebased:
  clean: main's graggle is clean after every landing;
  order: main is the serial result: at each place, blocks in landing order,
         every proof edit applied, nothing else changed;
  rebased snapshots delete nothing but the lines the agent itself replaced;
  every rebased landing meets the hypotheses of `Rebased` in
  spec/Mochi/Decl/Order.lean (`rebased_ok`), so the Lean theorem covers it.
Mutants (each must fail somewhere): 'nosplice' (past grows, main's blocks are
not spliced in), 'before' (own block spliced before main's), 'off' (no
rebase: conflicts).

Usage: python3 tools/decl_order_check.py [seed] [histories]
"""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import lines_bruteforce as L
from lines_bruteforce import Op, START, END


def run_history(rng, mode, script):
    ops, nl = [], [0]
    def newline():
        nl[0] += 1; return 'L%d' % nl[0]
    decl_of = {}
    # base: 2-5 declarations of 1-3 lines
    base_text, did = [], 0
    for _ in range(script['n_base']):
        for _ in range(script['sizes'].pop()):
            x = newline(); decl_of[x] = did; base_text.append(x)
        did += 1
    def snapshot(view_ids, text, own_past=()):
        view = [o for o in ops if o.id in view_ids]
        V = list(L.graggle(view))
        past = set(view_ids) | set(own_past)
        mine = []
        dels = [x for x in V if x not in text]
        for x in dels:
            o = Op(len(ops), ('del', x), set(past)); ops.append(o); past.add(o.id); mine.append(o)
        kept = [x for x in V if x in text]
        prev = START
        for k, x in enumerate(text):
            if x in kept:
                prev = x; continue
            nxt = next((y for y in text[k + 1:] if y in kept), END)
            o = Op(len(ops), ('ins', x, prev, nxt), set(past)); ops.append(o); past.add(o.id); mine.append(o)
            prev = x
        return mine, dels
    base, _ = snapshot(set(), base_text)
    changes = [dict(ops={o.id for o in base}, past=set(), pure=True, landed=True)]
    main = [0]
    expected = list(base_text)
    agents = []
    events = script['events']
    stats = dict(rebased=0, overlap_unrebased=0, landings=0, same_decl=0)
    def view_ids_of(cs):
        s = set()
        for c in cs: s |= changes[c]['ops']
        return s
    def closure(cs):
        out, st = set(), list(cs)
        while st:
            c = st.pop()
            if c not in out:
                out.add(c); st.extend(changes[c]['past'])
        return out
    for ev in events:
        if L.graggle([o for o in ops if o.id in view_ids_of(closure(main))]) is None:
            return ('skipped' if stats['overlap_unrebased'] else 'conflict'), stats
        if ev[0] == 'start':
            past = closure(main)
            doc = list(L.graggle([o for o in ops if o.id in view_ids_of(past)]))
            # places: boundaries between declarations of this view
            bounds = [(START if k == 0 else doc[k - 1], doc[k] if k < len(doc) else END)
                      for k in range(len(doc) + 1)
                      if k in (0, len(doc)) or decl_of[doc[k - 1]] != decl_of[doc[k]]]
            nplaces = 1 if ev[1] < 0.7 else 2
            places = []
            for _ in range(nplaces):
                pl = bounds[int(ev[2] * len(bounds)) % len(bounds)]
                ev = (ev[0], ev[1], (ev[2] * 7.31) % 1, ev[3], ev[4])
                if pl not in [p for p, _ in places]:
                    blk = []
                    did += 1
                    for _ in range(1 + int(ev[3] * 3) % 3):
                        x = newline(); decl_of[x] = did; blk.append(x)
                    places.append((pl, blk))
            prove = None
            if ev[4] < 0.35:
                # a proof edits a body line: not a declaration's first or last line
                old = [x for k, x in enumerate(doc) if decl_of[x] < script['n_base'] and 0 < k < len(doc) - 1
                       and decl_of[doc[k - 1]] == decl_of[x] == decl_of[doc[k + 1]]]
                if old:
                    x = old[int(ev[4] * 1000) % len(old)]
                    y = newline(); decl_of[y] = decl_of[x]; prove = (x, y)
            agents.append(dict(past=past, places=places, prove=prove))
        else:
            if ev[1] >= len(agents) or agents[ev[1]].get('done'):
                continue
            ag = agents[ev[1]]; ag['done'] = True
            stats['landings'] += 1
            cur = list(L.graggle([o for o in ops if o.id in view_ids_of(closure(main))]))
            unseen = [c for c in main if c not in ag['past']]
            unseen_lines = set().union(*[{o.raw[1] for o in ops if o.id in changes[c]['ops'] and o.raw[0] == 'ins'}
                                         for c in unseen]) if unseen else set()
            def between(doc, u, v):
                i = 0 if u == START else doc.index(u) + 1
                j = len(doc) if v == END else doc.index(v)
                return doc[i:j]
            if any((u != START and u not in cur) or (v != END and v not in cur) for (u, v), _ in ag['places']):
                return 'place_gone', stats   # a line the agent anchored on is gone from main
            overlap = [c for c in unseen if any(
                {o.raw[1] for o in ops if o.id in changes[c]['ops'] and o.raw[0] == 'ins'} &
                set(between(cur, u, v)) for (u, v), _ in ag['places'])]
            rebase = bool(overlap) and mode != 'off' and all(changes[c]['pure'] for c in overlap)
            if overlap and not all(changes[c]['pure'] for c in overlap):
                stats['overlap_unrebased'] += 1   # not a P3 case: it conflicts as today
            # two agents that did not see each other proving the same declaration: a real conflict
            if ag['prove'] and any(changes[c].get('proved') == decl_of[ag['prove'][0]] for c in unseen):
                stats['overlap_unrebased'] += 1; stats['same_decl'] += 1
            past = closure(ag['past'] | set(overlap)) if rebase else ag['past']
            vw = L.graggle([o for o in ops if o.id in view_ids_of(past)])
            if vw is None:
                return 'unclean_view', stats
            text = list(vw)
            if mode == 'nosplice' and rebase:
                text = list(L.graggle([o for o in ops if o.id in view_ids_of(ag['past'])]))
            for (u, v), blk in ag['places']:
                if mode == 'before' and rebase:
                    i = 0 if u == START else text.index(u) + 1
                else:
                    i = len(text) if v == END else text.index(v)
                text[i:i] = blk
            if ag['prove']:
                x, y = ag['prove']
                if x in text:
                    text[text.index(x)] = y
            mine, dels = snapshot(view_ids_of(past), text)
            if rebase:
                stats['rebased'] += 1
                allowed = {ag['prove'][0]} if ag['prove'] else set()
                if set(dels) - allowed and mode == 'A':
                    return 'bad_delete', stats
            if rebase and mode == 'A' and not stats['overlap_unrebased']:
                M = ops[:len(ops) - len(mine)]
                dM = L.graggle(M)
                serial = list(expected)
                for (u, v), blk in ag['places']:
                    i = len(serial) if v == END else serial.index(v)
                    serial[i:i] = blk
                if ag['prove'] and ag['prove'][0] in serial:
                    x, y = ag['prove']; serial[serial.index(x)] = y
                if dM is None or not rebased_ok(M, list(dM), mine, serial):
                    return 'rebased_hyp', stats
                stats['hyp_checked'] = stats.get('hyp_checked', 0) + 1
            changes.append(dict(ops={o.id for o in mine}, past=past, pure=ag['prove'] is None, landed=True,
                                proved=decl_of[ag['prove'][0]] if ag['prove'] else None))
            main.append(len(changes) - 1)
            # the serial result
            for (u, v), blk in ag['places']:
                i = len(expected) if v == END else expected.index(v)
                expected[i:i] = blk
            if ag['prove'] and ag['prove'][0] in expected:
                x, y = ag['prove']; expected[expected.index(x)] = y
            got = L.graggle(ops)
            if stats['overlap_unrebased']:
                continue
            if got is None:
                return 'conflict', stats
            if list(got) != expected:
                return 'order', stats
    return 'ok', stats


def rebased_ok(M, dM, mine, d2):
    """The hypotheses of `Rebased` (spec/Mochi/Decl/Order.lean) for main `M`
    with document `dM`, snapshot `mine` (deletes, then inserts) and serial
    result `d2`."""
    Ds = [o for o in mine if o.raw[0] == 'del']
    Is = [o for o in mine if o.raw[0] == 'ins']
    if mine != Ds + Is or len(set(d2)) != len(d2):
        return False
    N = {o.raw[1] for o in Is}
    X = {o.raw[1] for o in Ds}
    if [y for y in d2 if y not in N] != [y for y in dM if y not in X]:          # keep
        return False
    for q in Ds:                                                                # dels
        x = q.raw[1]
        if x not in dM:
            return False
        if any(p.raw[0] == 'ins' and p.raw[3] == x and p.id not in q.past for p in M):
            return False
    for o in Is:                                                                # ins
        c, u, v = o.raw[1], o.raw[2], o.raw[3]
        if c not in d2:
            return False
        k = d2.index(c)
        if (START if k == 0 else d2[k - 1]) != u:                               # After
            return False
        nxt = next((y for y in d2[k + 1:] if y not in N), END)                  # NextOld
        if nxt != v:
            return False
    return True


def script_of(rng):
    n_base = rng.randrange(2, 6)
    ev = []
    for _ in range(rng.randrange(3, 9)):
        if rng.random() < 0.5:
            ev.append(('start', rng.random(), rng.random(), rng.random(), rng.random()))
        else:
            ev.append(('land', rng.randrange(5)))
    ev += [('land', k) for k in range(6)]
    return dict(n_base=n_base, sizes=[rng.randrange(1, 5) for _ in range(n_base)], events=ev)


def main(seed, n):
    rng = random.Random(seed)
    tot = {}
    for _ in range(n):
        sc = script_of(rng)
        for mode in ('A', 'nosplice', 'before', 'off'):
            s2 = dict(sc, sizes=list(sc['sizes']), events=list(sc['events']))
            r, st = run_history(random.Random(0), mode, s2)
            tot[(mode, r)] = tot.get((mode, r), 0) + 1
            if mode == 'A':
                for k, v in st.items():
                    tot[k] = tot.get(k, 0) + v
    print('seed', seed, {str(k): v for k, v in sorted(tot.items(), key=str)})
    return tot


if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 5000
    t = main(seed, n)
    bad = sum(v for (k, v) in t.items() if isinstance(k, tuple) and k[0] == 'A' and k[1] not in ('ok', 'skipped'))
    sys.exit(1 if bad else 0)
