#!/usr/bin/env python3
r"""Full regression of the library: build, sorry scan, axiom audit. Pure Python and lake.

    python scripts\build_all.py          (from the package root or any folder; the path is resolved)
    python scripts\build_all.py --from IASCongruences    (skip the modules listed before that one)

Builds the library ONE MODULE AT A TIME, in the order of the root module's import list
(`lake build InfiniteAtomizedSemilattices.<Name>` per module), so at most one `lean` process
runs at any moment - the low-RAM regime - without relying on any lake command-line option.
Then builds the default target (the aggregated root), runs scripts\scan_sorries.py over the
library and `lake env lean` on scripts\AxiomAudit.lean, whose output is checked: no `sorryAx`,
no axiom other than propext, Classical.choice and Quot.sound, and the final sweep reports OK.
Everything is echoed live and copied to build.log / audit.log.
Close every Lean tab in VS Code first (each open file is a worker holding ~1-2 GB).
Exit code 0 = GREEN, 1 = something failed (the log says what).
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB_NAME = "InfiniteAtomizedSemilattices"
LIB = ROOT / LIB_NAME
SCRIPTS = ROOT / "scripts"
ROOT_MODULE = ROOT / f"{LIB_NAME}.lean"
IMPORT_RE = re.compile(rf"^\s*(?:public\s+)?import\s+{LIB_NAME}\.(\w+)\s*$")


def modules_in_root_order():
    """Module names in the order they are imported by the root module."""
    names = []
    for line in ROOT_MODULE.read_text(encoding="utf-8").splitlines():
        m = IMPORT_RE.match(line)
        if m:
            names.append(m.group(1))
    # safety net: any library file the root forgot is appended (and reported)
    on_disk = sorted(p.stem for p in LIB.glob("*.lean"))
    missing = [n for n in on_disk if n not in names]
    if missing:
        print(f"WARNING: not imported by the root module (built anyway): {', '.join(missing)}")
        names += missing
    return names


def run_logged(cmd, log):
    """Run cmd in ROOT, echo its output live and append it to the open log file. Returns exit code."""
    log.write(f"\n== {' '.join(cmd)} ==\n")
    print(f"== {' '.join(cmd)} ==", flush=True)
    proc = subprocess.Popen(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, encoding="utf-8", errors="replace")
    for line in proc.stdout:
        print(line, end="", flush=True)
        log.write(line)
    rc = proc.wait()
    log.flush()
    return rc


def main(argv):
    start = None
    if "--from" in argv:
        start = argv[argv.index("--from") + 1]
    mods = modules_in_root_order()
    if start:
        if start not in mods:
            print(f"--from {start}: no such module"); return 1
        mods = mods[mods.index(start):]

    with open(ROOT / "build.log", "w", encoding="utf-8") as log:
        for k, name in enumerate(mods, 1):
            print(f"\n[{k}/{len(mods)}] {name}", flush=True)
            if run_logged(["lake", "build", f"{LIB_NAME}.{name}"], log) != 0:
                print(f"BUILD FAILED at {name} - see build.log")
                return 1
        print("\n[root] default target", flush=True)
        if run_logged(["lake", "build"], log) != 0:
            print("BUILD FAILED at the root module - see build.log")
            return 1

    print("\n== sorry / admit scan ==", flush=True)
    if subprocess.call([sys.executable, str(SCRIPTS / "scan_sorries.py"), LIB_NAME], cwd=ROOT) != 0:
        print("LIVE sorry/admit found")
        return 1

    audit = SCRIPTS / "AxiomAudit.lean"
    if audit.exists():
        with open(ROOT / "audit.log", "w", encoding="utf-8") as log:
            # the path is given relative to the package root, so that the log is the same
            # on every machine and does not record where the package was unpacked
            if run_logged(["lake", "env", "lean", audit.relative_to(ROOT).as_posix()], log) != 0:
                print("AUDIT FAILED - see audit.log")
                return 1
        text = (ROOT / "audit.log").read_text(encoding="utf-8", errors="replace")
        if "sorryAx" in text:
            print("sorryAx in audit.log")
            return 1
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text)
        for body in lists:
            axioms = {a.strip() for a in body.replace("\n", " ").split(",") if a.strip()}
            if not axioms <= allowed:
                print(f"AUDIT FAILED - unexpected axioms: {sorted(axioms - allowed)}")
                return 1
        if not re.search(r"^Sweep: .*\. OK\s*$", text, flags=re.M):
            print("AUDIT FAILED - the sweep over the constants of the library did not report OK")
            return 1
        audited = len(lists) + len(re.findall(r"does not depend on any axioms", text))
        print(f"\nAudit: {audited} declarations, no axiom other than propext, Classical.choice, "
              "Quot.sound")
        print("\nGREEN: build + sorry scan + axiom audit")
    else:
        print("(no scripts/AxiomAudit.lean yet - audit skipped)")
        print("\nGREEN: build + sorry scan")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
