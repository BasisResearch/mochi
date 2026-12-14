"""Trace headIs from raw object headers and landing records of a valid store.

Diagnostic only: the daemon's canonical boot scan validates frames and objects.
This reads their id/dependency headers, without trusting an auxiliary index.
"""
import argparse
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('store', type=Path)
args = parser.parse_args()
directory = args.store / '.mochi'
objects = (directory / 'objects').read_bytes()
log = (directory / 'log').read_bytes()


def nat(data, pos):
    value = shift = 0
    while True:
        byte = data[pos]
        pos += 1
        value |= (byte & 127) << shift
        if byte < 128:
            return value, pos
        shift += 7
        assert shift < 128, 'diagnostic integer bound'


def frames(data):
    pos = 0
    while pos < len(data):
        length, start = nat(data, pos)
        end = start + length
        assert end + 8 <= len(data), 'truncated frame'
        yield memoryview(data)[start:end]
        pos = end + 8
    assert pos == len(data)


object_frames = list(frames(objects))
by_hash = {hashlib.sha256(data).digest(): data for data in object_frames}
changes, main, losses, tail = {}, [], [], []
head = None
for record in frames(log):
    if record[0] == 0:
        length, pos = nat(record, 1)
        digest = bytes(record[pos:pos + length])
        assert pos + length == len(record) and digest in by_hash
        obj = by_hash[digest]
        cid, pos = nat(obj, 0)
        count, pos = nat(obj, pos)
        assert count < 100000, 'diagnostic dependency-count bound'
        deps = []
        for _ in range(count):
            dep, pos = nat(obj, pos)
            deps.append(dep)
        changes[cid] = deps
    else:
        assert record[0] == 1, 'unknown record'
        cid, pos = nat(record, 1)
        assert pos == len(record)
        deps, previous = changes[cid], head
        if len(deps) == 1 and head is not None:
            head = cid if deps[0] == head else None
        elif not deps and head is None and not main:
            head = cid
        else:
            head = None
        if previous is not None and head is None:
            losses.append({'landing': cid, 'deps': deps, 'previous_headIs': previous,
                           'main_before': len(main)})
        main.append(cid)
        tail = (tail + [{'landing': cid, 'deps': deps, 'headIs': head}])[-5:]
print(json.dumps({'object_frames': len(object_frames), 'landings': len(main),
                  'first_loss': losses[:1], 'tail': tail, 'headIs': head,
                  'sha256': {'objects': hashlib.sha256(objects).hexdigest(),
                             'log': hashlib.sha256(log).hexdigest()}}, indent=2))
