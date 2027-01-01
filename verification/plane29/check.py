"""Check the manifest, replay both methods and compare their arithmetic."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FILES = ("check.py", "horizontal.py", "horizontal.json", "rational.py", "rational.json")


def replay(method):
    generated = subprocess.check_output(
        [sys.executable, "-I", "-B", str(HERE / (method + ".py"))])
    if generated != (HERE / (method + ".json")).read_bytes():
        raise SystemExit(f"{method} certificate mismatch")
    return json.loads(generated)


def main():
    sums = "".join(f"{hashlib.sha256((HERE / name).read_bytes()).hexdigest()}  {name}\n"
                   for name in FILES)
    if sums.encode("ascii") != (HERE / "SHA256SUMS").read_bytes():
        raise SystemExit("SHA-256 manifest mismatch")
    local = replay("horizontal")
    global_rows = replay("rational")
    for h, g, sign in zip(local, global_rows, (5, -5), strict=True):
        for key in ("c", "pure", "kernel", "A", "B", "fixed", "discriminant"):
            if h[key] != g[key]:
                raise SystemExit(f"Different {key} at c={sign}")
        if g["c"] != sign or g["directions"] != 30 or h["nonzero"] != 840:
            raise SystemExit(f"Incomplete verification at c={sign}")
        print(f"c={sign}  determinant={g['determinant']}  "
              f"fixed={g['fixed']}  discriminant={g['discriminant']}")


if __name__ == "__main__":
    main()
