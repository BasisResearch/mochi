"""Produce a Dango release artifact. No install, service activation or release."""

from pathlib import Path
import stat
import sys
from zipfile import ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
if len(sys.argv) != 3:
    raise SystemExit("usage: package.py OUTPUT ABSOLUTE_TARGET_PYTHON")
out = Path(sys.argv[1])
python = sys.argv[2]
if not Path(python).is_absolute() or any(c.isspace() for c in python):
    raise ValueError("expected an absolute Python interpreter path without whitespace")
modules = ["capacity", "driver", "fleet", "lake_session", "store", "transfer", "worker"]
payload = {name + ".py": (root / (name + ".py")).read_bytes() for name in modules}
payload["Session.lean"] = (root / "Session.lean").read_bytes()
with out.open("xb") as f:
    f.write(f"#!{python}\n".encode())
    with ZipFile(f, "w") as z:
        z.writestr(ZipInfo("__main__.py"), "import worker\nworker.main()\n")
        for name, data in payload.items():
            z.writestr(ZipInfo(name), data)
out.chmod(out.stat().st_mode | stat.S_IXUSR)
