#!/usr/bin/env python3
"""Compare complete pull replies across chunk, mapping and appended-tail boundaries."""
from pathlib import Path
import argparse, hashlib, http.client, json, os, shutil, signal, socket, subprocess, time


def nat(n):
    out = bytearray()
    while n >= 128:
        out.append((n & 127) | 128)
        n >>= 7
    out.append(n)
    return bytes(out)


def enc(data):
    return nat(len(data)) + data


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bin', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    bins, out = args.bin.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_NUM_THREADS='6', MOCHI_TEST_EXPORT='0')
    for key in ('MOCHI_REMOTE', 'MOCHI_TOKEN', 'MOCHI_AUTO_UPGRADE', 'MOCHI_UPGRADED',
                'MOCHID_FOOTPRINT', 'MOCHI_LEANFACTS'):
        env.pop(key, None)

    def cli(cwd, command, url=None):
        argv = [str(bins / 'mochi'), *command]
        if url:
            argv += ['--remote', url]
        result = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, timeout=180)
        if result.returncode:
            raise RuntimeError(f'{command}: {result.returncode}: {result.stderr.decode(errors="replace")}')
        return result.stdout

    seed, source = out / 'seed', out / 'source'
    seed.mkdir(); source.mkdir()
    (source / 'large.bin').write_bytes(b'0123456789abcdef' * (3 * 1048576 // 16) + b'\n')
    cli(seed, ['init'])
    cli(seed, ['snapshot', '--agent', 'pull-ranges', '--intent', 'mapped prefix', str(source)])
    prefix_objects = (seed / '.mochi/objects').read_bytes()
    prefix_log = (seed / '.mochi/log').read_bytes()
    results = {}
    for mode in ('loaded', 'footprint'):
        folder = out / mode; folder.mkdir()
        store, client = folder / 'store', folder / 'client'
        shutil.copytree(seed, store); client.mkdir()
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0)); port = sock.getsockname()[1]
        url = f'http://127.0.0.1:{port}'
        rows = []
        with (folder / 'daemon.log').open('w') as log:
            proc = subprocess.Popen([str(bins / 'mochid'), 'serve', '--hot', '--plan-pool', '1',
                                     '--port', str(port), '--footprint' if mode == 'footprint' else '--no-mapped'],
                                    cwd=store, env=env, stdout=log, stderr=log, start_new_session=True)
            try:
                deadline = time.monotonic() + 120
                while 'ready on' not in (folder / 'daemon.log').read_text():
                    if proc.poll() is not None or time.monotonic() >= deadline:
                        raise RuntimeError(f'{mode}: daemon not ready')
                    time.sleep(.05)

                def pull(label, n, old_log=b'', bad_hash=False, valid=True):
                    objects = (store / '.mochi/objects').read_bytes()
                    records = (store / '.mochi/log').read_bytes()
                    h = hashlib.sha256(b'wrong' if bad_hash else objects[:n]).digest()
                    body = bytes([3, 1]) + nat(n) + enc(h) + enc(old_log)
                    conn = http.client.HTTPConnection('127.0.0.1', port, timeout=180)
                    try:
                        conn.request('POST', '/api/v1/read', body)
                        response = conn.getresponse(); data = response.read()
                        headers = response.getheaders()
                        assert response.status == 200
                        assert int(response.getheader('Content-Length')) == len(data)
                        if valid:
                            assert data == bytes([3, 1]) + enc(objects[n:]) + enc(records[len(old_log):]), label
                        else:
                            assert data[:2] == bytes([3, 2]), label
                        rows.append(dict(label=label, status=response.status, reason=response.reason,
                                         headers=headers, bytes=len(data), sha256=digest(data)))
                    finally:
                        conn.close()

                pull('full-prefix-many-chunks', 0)
                pull('inside-first-prefix-chunk', 1)
                pull('exact-prefix-end', len(prefix_objects), prefix_log)
                pull('beyond-end-refused', len(prefix_objects) + 1, valid=False)
                pull('non-prefix-log-refused', 0, prefix_log + b'\x00', valid=False)
                cli(client, ['workspace', 'new', 'tail', '--base', 'head'], url)
                (client / 'ws/tail/tail.bin').write_bytes(b'fedcba9876543210' * (2 * 1048576 // 16) + b'\n')
                cli(client, ['land', '--agent', 'pull-ranges', '--intent', 'appended tail', 'tail'], url)
                objects = (store / '.mochi/objects').read_bytes()
                records = (store / '.mochi/log').read_bytes()
                assert len(objects) > len(prefix_objects) + 1048576
                pull('full-prefix-and-tail', 0)
                pull('cross-mapping-tail-boundary', len(prefix_objects) - 1, prefix_log)
                pull('tail-from-zero', len(prefix_objects), prefix_log)
                pull('inside-tail', len(prefix_objects) + 7, prefix_log)
                pull('empty-at-current-end', len(objects), records)
                pull('bad-hash-refused', 0, bad_hash=True, valid=False)
                results[mode] = dict(replies=rows, objects=digest(objects), log=digest(records))
            finally:
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGTERM)
                    try:
                        proc.wait(timeout=10)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL); proc.wait()
    mismatches = []
    checks = 0
    for left, right in zip(results['loaded']['replies'], results['footprint']['replies']):
        assert left['label'] == right['label']
        for label, keys in [('body', ('bytes', 'sha256')), ('http', ('status', 'reason', 'headers'))]:
            checks += 1
            if any(left[key] != right[key] for key in keys):
                mismatches.append(left['label'] + '/' + label)
    for key in ('objects', 'log'):
        checks += 1
        if results['loaded'][key] != results['footprint'][key]:
            mismatches.append('store/' + key)
    assert checks == 24
    report = dict(checks=checks, mismatches=len(mismatches), differences=mismatches, modes=results)
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(f'pull ranges: checks 24 mismatches {len(mismatches)}', flush=True)
    return bool(mismatches)


if __name__ == '__main__':
    raise SystemExit(main())
