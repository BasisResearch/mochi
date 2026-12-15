#!/usr/bin/env python3
"""Test observations of records hidden by the human log renderer.

Formats: Impl.Log.frame/Record.codec, Fast.Store.cobjC, Impl.Encode.metaC.
Verify every frame checksum before inspecting its payload.
"""
from pathlib import Path
import sys


class Reader:
    def __init__(self, data):
        self.data, self.pos = data, 0

    def nat(self):
        value, shift = 0, 0
        while True:
            if self.pos >= len(self.data):
                raise ValueError('truncated natural')
            byte = self.data[self.pos]
            self.pos += 1
            value |= (byte & 127) << shift
            if byte < 128:
                return value
            shift += 7

    def sequence(self, get):
        return [get() for _ in range(self.nat())]

    def string(self):
        return ''.join(self.sequence(lambda: chr(self.nat())))


def frames(path):
    r = Reader(Path(path).read_bytes())
    while r.pos < len(r.data):
        size = r.nat()
        end = r.pos + size
        if end + 8 > len(r.data):
            raise ValueError('truncated frame')
        payload = r.data[r.pos:end]
        checksum = 14695981039346656037
        for byte in payload:
            checksum = ((checksum ^ byte) * 1099511628211) & ((1 << 64) - 1)
        if checksum != int.from_bytes(r.data[end:end + 8], 'little'):
            raise ValueError('frame checksum mismatch')
        r.pos = end + 8
        yield payload


def main(args):
    if args[0] == 'count':
        landed = []
        for payload in frames(args[1]):
            if not payload or payload[0] not in (0, 1):
                raise ValueError('invalid record tag')
            if payload[0] == 1:
                r = Reader(payload[1:])
                landed.append(r.nat())
                assert r.pos == len(r.data), 'trailing landing record bytes'
        assert len(landed) == int(args[2]), f'{len(landed)} landings, expected {args[2]}'
        assert len(set(landed)) == len(landed), 'duplicate landing ids'
    elif args[0] == 'merge':
        found = []
        for payload in frames(args[1]):
            r = Reader(payload)
            if r.nat() != int(args[2]):
                continue
            deps = r.sequence(r.nat)
            reads = r.sequence(lambda: r.sequence(r.string))
            agent, intent = r.string(), r.string()
            edits, texts = r.nat(), r.nat()
            found.append((deps, reads, agent, intent, edits, texts))
            assert r.pos == len(r.data), 'merge has trailing bytes'
        assert found == [([int(x) for x in args[3].split(',')], [], 'lead', 'merge heads', 0, 0)], found
    else:
        raise ValueError('expected count or merge')


if __name__ == '__main__':
    main(sys.argv[1:])
