"""A stand-in for `tools/linux/mochi-reads`, for tests and benchmarks off Linux.

With this directory on PYTHONPATH, a Python process appends its own opens of files under
$REVALIDATE_SIM_ROOT to $REVALIDATE_SIM_LOG in the capture's format. It sees Python's
opens only, not those of other programs, so it is not evidence for real checks.
"""
import os
import sys


def install(log, root):
    out = os.open(log, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o600)

    def hook(event, args):
        if event != "open" or not isinstance(args[0], (str, bytes, os.PathLike)):
            return
        path = os.path.realpath(os.fsdecode(args[0]))
        # The audit event comes before the open; the kernel logs only opens that succeed.
        if path.startswith(root + "/") and os.path.isfile(path):
            os.write(out, os.fsencode(f"{os.getpid()} o f {path}\n"))

    sys.addaudithook(hook)


if "REVALIDATE_SIM_LOG" in os.environ:
    install(os.environ["REVALIDATE_SIM_LOG"], os.environ["REVALIDATE_SIM_ROOT"])
