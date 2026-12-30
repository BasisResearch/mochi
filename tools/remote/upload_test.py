"""One request decoder for raw and MZ1 frames with both legacy startup flags."""
from contextlib import contextmanager
import http.client
import os
import re
import signal
import socket
import subprocess
from pathlib import Path
import struct
import sys
import tempfile
import zlib

from mapped_writer_test import Fixture, wait_for


@contextmanager
def serve(f, flag):
    # C31-R-one-serve routes BOTH legacy options to serveFoot. The older
    # Fixture.serve assumes --no-mapped still selects a loaded daemon.
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    f.url = f"http://127.0.0.1:{port}"
    f.logs.append(f.root / "daemon.log")
    f.env["MOCHI_TOKEN"] = os.urandom(16).hex()
    token = f.root / "token"
    token.write_text(f.env["MOCHI_TOKEN"])
    with f.logs[-1].open("wb") as log:
        proc = subprocess.Popen([f.server, "serve", flag, "--port", str(port),
                                 "--token-file", token, "--plan-pool", "1"],
                                cwd=f.store, env=f.env, stdout=log, stderr=log,
                                start_new_session=True)
        try:
            wait_for(lambda: "ready on" in f.log(), 15, "daemon")
            assert "(footprint;" in f.log(), (flag, f.log())
            yield
            assert proc.poll() is None
        finally:
            if proc.poll() is None:
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait(timeout=5)


def request(f, body=None, auth=True):
    conn = http.client.HTTPConnection(f.url.split("//")[1], timeout=10)
    try:
        if body is None:
            conn.request("GET", "/api/project")
        else:
            headers = {"Authorization": "Bearer " + f.env["MOCHI_TOKEN"]} if auth else {}
            conn.request("POST", "/api/v1?mochi-auto=1", body, headers)
        r = conn.getresponse()
        return r.status, r.getheader("Mochi-Upload"), r.read()
    finally:
        conn.close()


def exercise(f, flag):
    with serve(f, flag):
        code, feature, pid = request(f)
        assert code == 200 and feature == "mz1" and pid.strip()
        before = f.disk()

        # Equivalent protocol refusals establish that the same decoder saw
        # the same bytes. Extra input, even a second stream, is an error.
        raw = b"\x04" + bytes(100000)
        z = zlib.compress(raw)

        def frame(size, stream):
            return b"\x00MZ\x01" + struct.pack("<I", size) + stream

        assert request(f, frame(0xffffffff, z), auth=False)[0] == 401
        assert request(f, raw) == request(f, frame(len(raw), z))
        for bad in [b"\x00MZ\x01", frame(len(raw), z[:-1]), frame(len(raw), z + z),
                    frame(len(raw), z[:-1] + bytes([z[-1] ^ 1])),
                    frame(len(raw)-1, z), frame(len(raw)+1, z)]:
            assert request(f, bad)[0] == 400
        assert request(f, frame(0xffffffff, z))[0] == 413
        assert before == f.disk()

        f.new("writer")
        f.land("writer", "updated\n")
        f.new("reader")
        assert (f.ws("reader") / "head.txt").read_text() == "updated\n"
        assert (f.ws("reader") / "rows.txt").read_bytes() == (f.ws("writer") / "rows.txt").read_bytes()
        assert f.log().count("upload: wire_bytes=") >= 2, f.log()[-800:]

        # Status still needs the real tree. Only an admitted removal may
        # issue the small mutation request, even with large local metadata.
        marker = len(f.log())
        reader = f.ws("reader")
        original = (reader / "head.txt").read_bytes()
        (reader / "head.txt").write_bytes(b"unlanded\n")
        f.run("workspace", "rm", "reader", failure="unlanded")
        assert (reader / "head.txt").read_bytes() == b"unlanded\n"
        assert "pre /api/v1 " not in f.log()[marker:]
        (reader / "head.txt").write_bytes(original)
        (reader / ".mochi/reads").write_bytes(os.urandom(65536))
        before = f.disk()
        marker = len(f.log())
        f.run("workspace", "rm", "reader")
        log = f.log()[marker:]
        sizes = re.findall(r"pre /api/v1(?:\?\S*)? body bytes=(\d+)", log)
        assert len(sizes) == 1 and int(sizes[0]) < 128, (sizes, log[-800:])
        assert not reader.exists() and before == f.disk()
        events = (f.store / ".mochi/events.jsonl").read_text().splitlines()
        assert sum('"event":"workspace_rm"' in e and '"workspace":"reader"' in e
                   for e in events) == 1

        # Explicit discard does not need the file walk or the import graph.
        # A directory in place of that optional file detects even an attempted read.
        f.new("scratch")
        (f.ws("scratch") / ".mochi/imports").mkdir()
        f.run("workspace", "rm", "scratch", "--discard-unlanded")
        assert not f.ws("scratch").exists()


if __name__ == "__main__":
    for flag in ("--footprint", "--no-mapped"):
        with tempfile.TemporaryDirectory() as tmp:
            exercise(Fixture(Path(tmp), Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()), flag)
