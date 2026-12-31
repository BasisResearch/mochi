"""Check content and mode changes together on the mapped daemon."""
from pathlib import Path
import sys
import tempfile

from mapped_writer_test import Fixture
from upload_test import serve


def exercise(f):
    with serve(f):
        f.new("writer")
        script = f.ws("writer") / "run"
        script.write_text("#!/bin/sh\nexit 0\n")
        script.chmod(0o755)
        for name, reader, executable in [("writer", "second", True), ("second", "last", False)]:
            script = f.ws(name) / "run"
            if not executable:
                script.chmod(0o644)
            out = f.run("land", "--agent", name, "--intent", "update mode", name, timeout=30)
            assert out.count(" landed") == 1, out    # one change holds both
            f.new(reader)
            check = f.ws(reader) / "run"
            assert check.read_bytes() == script.read_bytes()
            assert bool(check.stat().st_mode & 0o111) == executable


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Fixture(Path(tmp), Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), rows=1))
