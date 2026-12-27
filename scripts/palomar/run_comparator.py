#!/usr/bin/env python3
r"""Run `lake comparator` on comparator.json the way the Palomar registry does: with the
independent kernels bundled with the Lean toolchain (NanoDa and con-ron) besides Lean's own.

    python3 scripts/palomar/run_comparator.py            Linux, with bubblewrap installed
    python3 scripts/palomar/run_comparator.py --no-sandbox    without the sandbox: a local
                                                         check only, not a trustworthy run

`lake comparator` needs Lean v4.35.0-rc2 or later and, for its sandbox, Linux with
`bwrap`; on Windows use the GitHub workflow.  Exit code 0 = accepted.
"""
import json, os, pathlib, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]

def main(argv):
    cfg = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=ROOT, capture_output=True,
                            text=True, check=True).stdout.strip()
    exe = ".exe" if os.name == "nt" else ""
    cfg.pop("enable_nanoda", None)
    cfg["external_kernels"] = {"nanoda": [os.path.join(prefix, "bin", "nanoda_bin" + exe)],
                               "con-ron": [os.path.join(prefix, "bin", "con-ron" + exe)]}
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as f:
        json.dump(cfg, f, indent=2); tmp = f.name
    cmd = ["lake", "comparator", "--config", tmp]
    if "--no-sandbox" in argv: cmd.append("--inadvisably-no-sandbox")
    try:
        return subprocess.call(cmd, cwd=ROOT)
    finally:
        os.unlink(tmp)

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
