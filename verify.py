#!/usr/bin/env python3
"""Run both finite verification suites in separate isolated interpreters."""
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    for filename, summary in (
        ("verify_weyl.py", "Weyl coefficients, unwrapped phases, ball jumps, loops and model spectra"),
        ("verify_remainder.py", "Packet and return jets, cyclic averages, interpolation and rate bounds"),
    ):
        command = [sys.executable, "-I", "-B", "-W", "error", "-O", str(root / filename)]
        result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, cwd=str(root))
        if result.returncode:
            print(result.stdout, file=sys.stderr, end="")
            return result.returncode
        print("PASS  " + summary, flush=True)
    print("Both finite suites passed. The analytic theorems are outside their scope.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
