"""Full-history client regressions against an independent bounded HTTP peer.

C27_MOCHI selects the binary. No production requests or VCS commands. The peer
uses the existing protocol: an empty-log pull returns its full log. Fixtures
are valid compact changes with no edits, allowing a >64 KiB log cheaply.
"""

from contextlib import contextmanager
from hashlib import sha256
from http.server import BaseHTTPRequestHandler, HTTPServer
import os
from pathlib import Path
import subprocess
from threading import Thread

import pytest


def nat(value: int) -> bytes:
    out = bytearray()
    while value >= 128:
        out.append(value % 128 + 128)
        value //= 128
    out.append(value)
    return bytes(out)


def blob(value: bytes) -> bytes:
    return nat(len(value)) + value


def frame(value: bytes) -> bytes:
    checksum = 0xCBF29CE484222325
    for byte in value:
        checksum = ((checksum ^ byte) * 0x100000001B3) % (1 << 64)
    return blob(value) + checksum.to_bytes(8, "little")


def change(cid: int, label: bytes = b"test") -> bytes:
    # id, deps, reads, (agent,intent), edits, texts: cobjC.
    return nat(cid) + b"\0\0" + blob(label) + blob(b"pull") + b"\0\0"


def store(count: int) -> tuple[bytes, bytes]:
    objects, log = bytearray(), bytearray()
    for cid in range(1, count + 1):
        obj = change(cid)
        objects.extend(frame(obj))
        log.extend(frame(b"\0" + blob(sha256(obj).digest())))
        log.extend(frame(b"\1" + nat(cid)))
    return bytes(objects), bytes(log)


def response(objects: bytes, log: bytes) -> bytes:
    return b"\3\1" + blob(objects) + blob(log)


def number(data: bytes, pos: int) -> tuple[int, int]:
    value, shift = 0, 0
    while True:
        byte = data[pos]
        pos += 1
        value += (byte % 128) << shift
        if byte < 128:
            return value, pos
        shift += 7


@contextmanager
def peer(objects: bytes, log: bytes, override=None, mutate=None):
    requests: list[bytes] = []

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            size = int(self.headers["Content-Length"])
            if size > 65536:
                self.send_error(413)
                return
            body = self.rfile.read(size)
            requests.append(body)
            assert self.path == "/api/v1/read"
            assert body[:2] == b"\3\1"
            length, pos = number(body, 2)
            nhash, pos = number(body, pos)
            hashed = body[pos : pos + nhash]
            pos += nhash
            nlog, pos = number(body, pos)
            assert nlog == 0 and pos == len(body)
            if override is not None:
                reply = override
            elif length <= len(objects) and sha256(objects[:length]).digest() == hashed:
                reply = response(objects[length:], log)
            else:
                reply = b"\3\2" + blob(
                    b"the local store has changes the remote does not "
                    b"(it is not a prefix of the remote's); clone again\n"
                )
            if mutate is not None:
                mutate()
            self.send_response(200)
            self.send_header("Content-Type", "application/octet-stream")
            self.send_header("Content-Length", str(len(reply)))
            self.end_headers()
            self.wfile.write(reply)

    server = HTTPServer(("127.0.0.1", 0), Handler)
    thread = Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{server.server_port}", requests
    finally:
        server.shutdown()
        thread.join()
        server.server_close()


@pytest.fixture
def mochi() -> Path:
    value = os.environ.get("C27_MOCHI")
    if value is None:
        pytest.skip("set C27_MOCHI to the built client")
    return Path(value).resolve(strict=True)


def run(mochi: Path, cwd: Path, *args: str) -> subprocess.CompletedProcess:
    env = os.environ | {
        "MOCHI_TOKEN": "local-only",
        "MOCHI_NO_MIRROR": "1",
        "MOCHI_AUTO_UPGRADE": "0",
    }
    return subprocess.run(
        [str(mochi), *args], cwd=cwd, env=env, capture_output=True, timeout=30
    )


def put(root: Path, objects: bytes, log: bytes) -> None:
    (root / ".mochi").mkdir(parents=True, exist_ok=True)
    (root / ".mochi/objects").write_bytes(objects)
    (root / ".mochi/log").write_bytes(log)


def get(root: Path) -> tuple[bytes, bytes]:
    return tuple((root / ".mochi" / name).read_bytes() for name in ("objects", "log"))


def test_large_log_clone_noop_and_delta(mochi: Path, tmp_path: Path) -> None:
    old, new = store(1500), store(1501)
    assert len(old[1]) > 65536  # The original pull body fails this same peer's cap.
    with peer(*old) as (url, requests):
        result = run(mochi, tmp_path, "clone", url, "client")
        assert result.returncode == 0, result.stderr
        assert get(tmp_path / "client") == old
        result = run(mochi, tmp_path / "client", "pull", url)
        assert result.returncode == 0 and b"already up to date" in result.stdout
        assert len(requests) == 2 and max(map(len, requests)) < 64
    with peer(*new) as (url, requests):
        result = run(mochi, tmp_path / "client", "pull", url)
        assert result.returncode == 0 and b"pulled 2 records" in result.stdout
        assert get(tmp_path / "client") == new
        assert len(requests[0]) < 64


@pytest.mark.parametrize("divergence", ("objects", "log", "short-log"))
def test_divergent_prefix_is_refused_without_writes(
    mochi: Path, tmp_path: Path, divergence: str
) -> None:
    original = store(2)
    put(tmp_path, *original)
    objects, log = original
    if divergence == "objects":
        objects = frame(change(1, b"else")) + objects
    elif divergence == "log":
        log = frame(b"\1" + nat(999)) + log
    else:
        log = b""
    with peer(objects, log) as (url, _):
        result = run(mochi, tmp_path, "pull", url)
    assert result.returncode == 1 and b"not a prefix" in result.stderr
    assert get(tmp_path) == original
    assert not (tmp_path / ".mochi/dirty").exists()


@pytest.mark.parametrize(
    ("objects", "log", "message"),
    (
        (b"\x80", b"", b"torn frames"),
        (
            frame(b"bad"),
            frame(b"\0" + blob(sha256(b"bad").digest())),
            b"undecodable object",
        ),
        (b"", frame(b"\1" + nat(999)), b"cannot land change 999"),
        (b"", frame(b"\0" + blob(bytes(32))), b"undecodable object"),
        (b"", frame(b"\xff"), b"undecodable record"),
    ),
)
def test_malicious_store_is_rejected_before_commit_and_clone_cleans_up(
    mochi: Path, tmp_path: Path, objects: bytes, log: bytes, message: bytes
) -> None:
    with peer(b"", b"", override=response(objects, log)) as (url, _):
        result = run(mochi, tmp_path, "clone", url, "failed")
    assert result.returncode == 1 and message in result.stderr, result.stderr
    assert not (tmp_path / "failed").exists()


def test_duplicate_change_and_failed_clone_preserve_existing_directory(
    mochi: Path, tmp_path: Path
) -> None:
    objects, log = store(1)
    duplicate = change(1, b"duplicate")
    objects += frame(duplicate)
    log += frame(b"\0" + blob(sha256(duplicate).digest()))
    (tmp_path / "keep").write_text("existing content\n")
    with peer(objects, log) as (url, _):
        result = run(mochi, tmp_path, "clone", url, ".")
    assert result.returncode == 1 and b"duplicate change 1" in result.stderr
    assert (tmp_path / "keep").read_text() == "existing content\n"
    assert not (tmp_path / ".mochi").exists()


@pytest.mark.parametrize("damage", ("torn", "noncanonical"))
def test_torn_dirty_recovery_and_unchanged_store_guard(
    mochi: Path, tmp_path: Path, damage: str
) -> None:
    old, new = store(1), store(2)
    if damage == "torn":
        put(tmp_path, old[0] + b"\x80", old[1] + b"\x80")
    else:
        noncanonical = bytes((old[0][0] + 128, 0)) + old[0][1:]
        put(tmp_path, noncanonical, old[1])
    (tmp_path / ".mochi/dirty").touch()
    with peer(*new) as (url, _):
        result = run(mochi, tmp_path, "pull", url)
    assert result.returncode == 0, result.stderr
    assert get(tmp_path) == new
    assert not (tmp_path / ".mochi/dirty").exists()
    replacement = store(3)
    with peer(*new, mutate=lambda: put(tmp_path, *replacement)) as (url, _):
        result = run(mochi, tmp_path, "pull", url)
    assert result.returncode == 1 and b"local store changed" in result.stderr
    assert get(tmp_path) == replacement


@pytest.mark.parametrize(
    ("wire", "message"),
    ((b"\3\0\0", b"unexpected reply"), (b"\2", b"protocol"), (b"\4", b"upgrade")),
)
def test_unexpected_reply_and_upgrade(
    mochi: Path, tmp_path: Path, wire: bytes, message: bytes
) -> None:
    with peer(b"", b"", override=wire) as (url, _):
        result = run(mochi, tmp_path, "clone", url, "failed")
    assert result.returncode == 1 and message in result.stderr, result.stderr
    assert not (tmp_path / "failed").exists()
