#!/usr/bin/env python3
"""Prepare immutable store prefixes or verify reconstructed snapshot payloads.

These are diagnostic decoders. The native daemon separately validates the
input store, frame checksums and request. No production directory is written.
"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


class Reader:
    def __init__(self, data):
        self.data, self.position = data, 0

    def nat(self):
        result = shift = 0
        while True:
            byte = self.data[self.position]
            self.position += 1
            result |= (byte & 127) << shift
            if byte < 128:
                return result
            shift += 7

    def text(self):
        return ''.join(chr(self.nat()) for _ in range(self.nat()))

    def frame(self):
        size = self.nat()
        start = self.position
        self.position += size + 8
        if self.position > len(self.data):
            raise ValueError('incomplete frame')
        return self.data[start:start+size]

    def object(self):
        change = self.nat()
        deps = [self.nat() for _ in range(self.nat())]
        reads = [[self.text() for _ in range(self.nat())] for _ in range(self.nat())]
        agent, intent = self.text(), self.text()
        return change, deps, reads, agent, intent, self.data[self.position:]


def prefix(source, output, change):
    if output.exists() or output == source or source in output.parents:
        raise ValueError('prefix output must be a new directory outside the seed')
    log = (source / '.mochi/log').read_bytes()
    reader = Reader(log)
    while reader.position < len(log):
        record = Reader(reader.frame())
        if record.nat() == 1 and record.nat() == change:
            (output / '.mochi').mkdir(parents=True)
            subprocess.run(['cp', '--reflink=auto', str(source / '.mochi/objects'),
                            str(output / '.mochi/objects')], check=True)
            frozen = log[:reader.position]
            (output / '.mochi/log').write_bytes(frozen)
            print(json.dumps({'through': change, 'log_bytes': len(frozen),
                              'log_sha256': hashlib.sha256(frozen).hexdigest()}))
            return
    raise ValueError('requested landing not found')


def verify(original, seed, after):
    expected = Reader(original.read_bytes()).object()
    offset = (seed / '.mochi/objects').stat().st_size
    with (after / '.mochi/objects').open('rb') as stream:
        stream.seek(offset)
        candidate = Reader(Reader(stream.read()).frame()).object()
    checks = {'id_deps_ordered_reads_agent_equal': expected[:4] == candidate[:4],
              'edits_and_texts_bytes_equal': expected[5] == candidate[5]}
    print(json.dumps({'change': candidate[0], 'reads': len(candidate[2]), **checks}))
    if not all(checks.values()):
        raise ValueError('reconstructed candidate differs from original snapshot')
    print('mismatches 0 (only the deliberately retagged intent is excluded)')


def json_land(source, output):
    """Request a machine-readable receipt for ReplanCheck.capture's A.bin.

    Parse the v3 command prefix, replace only its false JSON flag, and retain
    the complete InputB verbatim. The native daemon validates the result.
    """
    if output.exists():
        raise ValueError('request output must be a new file')
    data = source.read_bytes()
    reader = Reader(data)
    if [reader.nat(), reader.nat(), reader.nat()] != [3, 0, 2]:
        raise ValueError('expected a v3 agent land request')
    workspace = reader.text()
    option = reader.nat()
    if option == 1:
        reader.text()
    elif option != 0:
        raise ValueError('invalid optional agent')
    reader.text()  # intent
    reads = [[reader.text() for _ in range(reader.nat())]
             for _ in range(reader.nat())]
    offset = reader.position
    if reader.nat() != 0 or reader.position != offset + 1:
        raise ValueError('expected a false JSON flag')
    result = data[:offset] + b'\x01' + data[offset+1:]
    if sum(a != b for a, b in zip(data, result)) != 1:
        raise ValueError('expected exactly one changed byte')
    output.write_bytes(result)
    print(json.dumps({'workspace': workspace, 'explicit_reads': len(reads),
                      'bytes': len(result), 'changed_json_flag_only': True,
                      'sha256': hashlib.sha256(result).hexdigest()}))


if __name__ == '__main__':
    match sys.argv[1:]:
        case ['prefix', source, output, change]:
            prefix(Path(source).resolve(), Path(output).resolve(), int(change))
        case ['verify', original, seed, after]:
            verify(Path(original), Path(seed), Path(after))
        case ['json-land', source, output]:
            json_land(Path(source), Path(output))
        case _:
            raise SystemExit('fixture.py prefix SOURCE NEW_PREFIX CHANGE | '
                             'verify ORIGINAL.cobj SEED REPLAY_OUTPUT | '
                             'json-land REQUEST NEW_REQUEST')
