"""Brute-force the Cove link's statements (spec/Mochi/Link/Spec.lean) on random schedules.

The model here mirrors the Lean definitions name for name: `Stream` (Tx, Rx,
wire; Proto steps send/sendGap/sendAck/deliver; Net steps drop/dup; writes),
the round-robin `schedule` and `Credit`, the typed-send `Agent`. A random
schedule interleaves every kind of step, the adversary's included. After each
step the checker asserts the statements that hold at every reachable state;
at the end of a run (and at random points) it runs the progress statements by
completing the run with progress steps only.

Statements checked: reliable_exact, delivered_agrees, reliable_no_gap,
ack_sound, buffer_bounded, out_monotone, progress (section 1); rr_wait,
credit_bounded (section 2); submitted_sound, failed_sound, accepted_nodup,
no_vanish (section 3). handle_twice (section 4) is proved in Lean.

Usage: link_check.py [VARIANT] [runs] [steps]
VARIANTS: good (must pass), and broken designs the checker must reject:
  no-dedup       receiver re-delivers the overlap of a retransmitted frame
  jump-ahead     receiver takes a frame past `next`, skipping the hole
  ack-on-receipt receiver acks the end of the newest frame it saw, delivered or not
  silent-gap     receiver skips to a gap's offset without telling the application
  rr-stuck       round-robin pointer stays on the session it served
  no-hook-block  the submit hook lets through a message that already failed
  volatile-table the adapter's table is not durable: a Send retried after a
                 restart is typed again
  no-timeout     the adapter never gives up on a message typed into the harness
  all            run good and every broken variant; exit 1 unless good passes
                 and every broken one is rejected
"""
import random, sys

VARIANT = 'good'

class Bad(Exception):
    pass

def need(c, msg):
    if not c:
        raise Bad(msg)

# ---------------------------------------------------------------- 1. stream

def init(mode, cap):
    return {'mode': mode, 'cap': cap,
            'tx': {'written': [], 'lo': 0, 'acked': 0, 'lost': []},
            'rx': {'next': 0, 'out': []},
            'wire': []}

def copy(s):
    return {'mode': s['mode'], 'cap': s['cap'],
            'tx': {**s['tx'], 'written': list(s['tx']['written']), 'lost': list(s['tx']['lost'])},
            'rx': {'next': s['rx']['next'], 'out': list(s['rx']['out'])},
            'wire': list(s['wire'])}

def hi(s): return len(s['tx']['written'])

def tx_write(s, a):  # Tx.write; None = blocked
    t = s['tx']
    if hi(s) - t['lo'] < s['cap']:
        t['written'].append(a); return True
    if s['mode'] == 'reliable':
        return False
    t['lost'].append(t['lo']); t['lo'] += 1; t['written'].append(a); return True

def rx_data(s, off, bs):  # Rx.recvData
    r = s['rx']; n = r['next']
    if VARIANT == 'no-dedup':
        if off <= n < off + len(bs):
            r['out'] += [('d', b) for b in bs]; r['next'] = off + len(bs)
        return
    if VARIANT == 'jump-ahead' and off > n and bs:
        r['out'] += [('d', b) for b in bs]; r['next'] = off + len(bs); return
    if off <= n < off + len(bs):
        r['out'] += [('d', b) for b in bs[n - off:]]; r['next'] = off + len(bs)

def rx_gap(s, l):  # Rx.recvGap
    r = s['rx']
    if r['next'] < l:
        if VARIANT != 'silent-gap':
            r['out'].append(('g', l - r['next']))
        else:
            r['out'] += []  # skipped, unannounced
        r['next'] = l

def tx_ack(s, n):  # Tx.recvAck
    t = s['tx']
    if n <= hi(s):
        t['acked'] = max(t['acked'], n); t['lo'] = max(t['lo'], n)

def recv(s, f):
    if f[0] == 'data': rx_data(s, f[1], f[2])
    elif f[0] == 'ack': tx_ack(s, f[1])
    else: rx_gap(s, f[1])

def ack_value(s):
    if VARIANT == 'ack-on-receipt':
        return s['rx'].get('seen', s['rx']['next'])
    return s['rx']['next']

def deliver(s, i):
    f = s['wire'].pop(i)
    if f[0] == 'data' and VARIANT == 'ack-on-receipt':
        s['rx']['seen'] = max(s['rx'].get('seen', 0), f[1] + len(f[2]))
    recv(s, f)

def expand(out):
    v = []
    for e in out:
        if e[0] == 'd': v.append(('some', e[1]))
        else: v += [('none',)] * e[1]
    return v

def check_stream(s, prev_out):
    t, r = s['tx'], s['rx']; w = t['written']
    # reliable_exact
    if s['mode'] == 'reliable':
        need(r['out'] == [('d', b) for b in w[:r['next']]], 'reliable_exact')
        # reliable_no_gap
        need(t['lost'] == [] and all(e[0] == 'd' for e in r['out']), 'reliable_no_gap')
    # delivered_agrees
    v = expand(r['out'])
    need(len(v) == r['next'], 'delivered_agrees: length')
    for i, x in enumerate(v):
        need(i < len(w), 'delivered_agrees: past written')
        if x[0] == 'some': need(x[1] == w[i], 'delivered_agrees: wrong byte')
        else: need(i in t['lost'], 'delivered_agrees: gap over a byte not dropped')
    # ack_sound
    need(t['lo'] <= hi(s) and t['acked'] <= r['next'] <= hi(s), 'ack_sound')
    if s['mode'] == 'reliable': need(t['lo'] <= t['acked'], 'ack_sound: lo <= acked')
    # buffer_bounded
    need(hi(s) - t['lo'] <= s['cap'], 'buffer_bounded')
    # out_monotone
    need(r['out'][:len(prev_out)] == prev_out, 'out_monotone')

def complete(s):
    """progress: protocol steps only, from s, to everything delivered and freed."""
    s = copy(s); w0 = list(s['tx']['written'])
    for _ in range(4):
        prev = list(s['rx']['out'])
        if s['rx']['next'] < s['tx']['lo']:
            s['wire'].append(('gap', s['tx']['lo'])); deliver(s, len(s['wire']) - 1)
        n, lo = s['rx']['next'], s['tx']['lo']
        if lo <= n < hi(s):
            s['wire'].append(('data', n, s['tx']['written'][n:hi(s)])); deliver(s, len(s['wire']) - 1)
        s['wire'].append(('ack', ack_value(s))); deliver(s, len(s['wire']) - 1)
        check_stream(s, prev)
    need(s['tx']['written'] == w0, 'progress: written changed')
    need(s['rx']['next'] == hi(s) and s['tx']['lo'] == hi(s), 'progress: not caught up')

def run_stream(rng, steps):
    mode = rng.choice(['reliable', 'lossy']); cap = rng.randint(1, 5)
    s = init(mode, cap); sym = 0
    for k in range(steps):
        prev = list(s['rx']['out'])
        c = rng.random(); W = s['wire']
        if c < 0.25:
            sym += 1; tx_write(s, sym % 7)          # small alphabet: repeats catch duplication
        elif c < 0.45:
            lo, h = s['tx']['lo'], hi(s)
            if lo < h:
                off = rng.randint(lo, h - 1); ln = rng.randint(0, h - off)
                W.append(('data', off, s['tx']['written'][off:off + ln]))
        elif c < 0.5:
            W.append(('gap', s['tx']['lo']))
        elif c < 0.6:
            W.append(('ack', ack_value(s)))
        elif c < 0.85:
            if W: deliver(s, rng.randrange(len(W)))
        elif c < 0.93:
            if W: W.pop(rng.randrange(len(W)))          # Net.drop (and reconnects: drop all)
            if rng.random() < 0.1: W.clear()
        else:
            if W: W.append(W[rng.randrange(len(W))])    # Net.dup
        check_stream(s, prev)
        if rng.random() < 0.05: complete(s)
    complete(s)

# ---------------------------------------------------------------- 2. mux

def pick(n, rr, ready):
    for k in range(n):
        j = (rr + k) % n
        if ready(j): return j
    return None

def schedule(n, rr, rs):
    out = []
    for r in rs:
        j = pick(n, rr, r)
        out.append(j)
        if j is not None:
            rr = j if VARIANT == 'rr-stuck' else j + 1
    return out

def run_mux(rng):
    n = rng.randint(1, 6); i = rng.randrange(n); rr = rng.randrange(2 * n)
    L = rng.randint(n, 2 * n + 2)
    rs = []
    for _ in range(L):
        bits = {j: (j == i or rng.random() < 0.7) for j in range(n)}
        rs.append(lambda j, b=bits: b.get(j, False))
    need(i in schedule(n, rr, rs)[:n], 'rr_wait')
    # credit_bounded
    win = rng.randint(0, 4); sent = acked = 0
    for _ in range(30):
        if rng.random() < 0.6:
            if sent - acked < win: sent += 1
        else:
            acked = max(acked, rng.randint(0, sent))
        need(sent - acked <= win, 'credit_bounded')

# ---------------------------------------------------------------- 3. send

def lookup(m, i): return m.get(i)

def agent_init():
    return {'client': {}, 'chan': [], 'adapter': {}, 'box': [], 'accepted': [], 'blocked': []}

def acopy(s):
    return {'client': dict(s['client']), 'chan': list(s['chan']), 'adapter': dict(s['adapter']),
            'box': list(s['box']), 'accepted': list(s['accepted']), 'blocked': list(s['blocked'])}

def a_deliver(s, k):
    i = s['chan'].pop(k)
    if lookup(s['adapter'], i) is None or VARIANT == 'volatile-table':
        s['adapter'][i] = 'injected'   # volatile-table: a restarted adapter forgot it
        s['box'].append(i)

def a_submit(s, k):
    i = s['box'].pop(k)
    if lookup(s['adapter'], i) == 'injected' or (VARIANT == 'no-hook-block' and lookup(s['adapter'], i) == 'failed'):
        if lookup(s['adapter'], i) == 'injected': s['adapter'][i] = 'submitted'
        s['accepted'].append(i)
    else:
        s['blocked'].append(i)

def a_timeout_ok(): return VARIANT != 'no-timeout'

def check_agent(s, failed_ever):
    for i, st in s['client'].items():
        if st == 'submitted': need(i in s['accepted'], 'submitted_sound')
    for i in failed_ever:
        need(i not in s['accepted'], 'failed_sound')
    need(len(s['accepted']) == len(set(s['accepted'])), 'accepted_nodup')

def a_complete(s, i):
    """no_vanish: benign steps only (retry, deliver, timeout, report)."""
    s = acopy(s)
    for _ in range(3):
        st = lookup(s['client'], i)
        if st in ('submitted', 'failed'): return
        if lookup(s['adapter'], i) is None:
            if i not in s['chan']: s['chan'].append(i)          # retry (client is queued)
            a_deliver(s, s['chan'].index(i))
        if lookup(s['adapter'], i) == 'injected' and a_timeout_ok():
            s['adapter'][i] = 'failed'
        if lookup(s['adapter'], i) is not None:
            s['client'][i] = s['adapter'][i]                    # report
    need(lookup(s['client'], i) in ('submitted', 'failed'), 'no_vanish')

def run_agent(rng, steps):
    s = agent_init(); nid = 0; failed_ever = set()
    for _ in range(steps):
        c = rng.random()
        if c < 0.15:
            nid += 1; s['client'][nid] = 'queued'; s['chan'].append(nid)
        elif c < 0.25:
            q = [i for i, st in s['client'].items() if st == 'queued']
            if q: s['chan'].append(rng.choice(q))
        elif c < 0.45:
            if s['chan']: a_deliver(s, rng.randrange(len(s['chan'])))
        elif c < 0.52:
            if s['chan']: s['chan'].pop(rng.randrange(len(s['chan'])))
        elif c < 0.67:
            if s['box']: a_submit(s, rng.randrange(len(s['box'])))
        elif c < 0.72:
            if s['box']: s['box'].pop(rng.randrange(len(s['box'])))   # the harness loses it
        elif c < 0.82:
            inj = [i for i, st in s['adapter'].items() if st == 'injected']
            if inj and a_timeout_ok(): s['adapter'][rng.choice(inj)] = 'failed'
        else:
            if s['adapter']:
                i = rng.choice(list(s['adapter'])); s['client'][i] = s['adapter'][i]
        failed_ever |= {i for i, st in s['adapter'].items() if st == 'failed'}
        check_agent(s, failed_ever)
    for i in list(s['client']): a_complete(s, i)

# ---------------------------------------------------------------- driver

def run(variant, runs, steps, seed=0):
    global VARIANT
    VARIANT = variant
    rng = random.Random(seed)
    try:
        for _ in range(runs):
            run_stream(rng, steps)
            run_mux(rng)
            run_agent(rng, steps)
    except Bad as e:
        return str(e)
    return None

def main():
    a = sys.argv[1:]
    variant = a[0] if a else 'good'
    runs = int(a[1]) if len(a) > 1 else 2000
    steps = int(a[2]) if len(a) > 2 else 60
    if variant != 'all':
        err = run(variant, runs, steps)
        print(f'{variant}: ' + ('ok' if err is None else 'VIOLATED ' + err))
        sys.exit(0 if err is None else 1)
    ok = True
    for v in ['good', 'no-dedup', 'jump-ahead', 'ack-on-receipt', 'silent-gap', 'rr-stuck',
              'no-hook-block', 'volatile-table', 'no-timeout']:
        err = run(v, runs, steps)
        expect_ok = v == 'good'
        good = (err is None) == expect_ok
        ok &= good
        print(f'{v:18} ' + ('ok' if err is None else 'rejected: ' + err) + ('' if good else '   <-- UNEXPECTED'))
    sys.exit(0 if ok else 1)

if __name__ == '__main__':
    main()
