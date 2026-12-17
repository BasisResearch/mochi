#!/usr/bin/env python3
"""Compatibility entry point for the mandatory joined-tree merge checker."""
import subprocess
import sys
sys.dont_write_bytecode = True
from checked_merge import main

if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        print(f"checked merge: {error}", file=sys.stderr)
        sys.exit(4)
