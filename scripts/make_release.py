#!/usr/bin/env python3
r"""Build the archive of a release: IASLean-<version>.zip, in the package root. For the
maintainer.

    python scripts\make_release.py              run the checks, then write the zip
    python scripts\make_release.py --dry-run    run the checks only
    python scripts\make_release.py --force      write the zip even if a check fails

The archive holds the files listed in PUBLIC below and nothing else, whatever else the working
folder contains, under one top folder IASLean-<version>\. Before writing it, the program
checks that the tree is one that can be published:

  1. the root module imports every file of the library folder, and nothing else;
  2. the release data are complete and stamped (scripts\stamp_release.py --check);
  3. scripts\AxiomAudit.lean lists every declaration (scripts\gen_axiom_audit.py --check);
  4. the documents agree with the sources (scripts\statements\build.py --check);
  5. the library has no `sorry` (scripts\scan_sorries.py);
  6. build.log and audit.log are newer than every source they are about, build.log has a
     successful build of every module and of the root, and audit.log has exactly the
     declarations of AxiomAudit.lean, no axiom other than propext, Classical.choice and
     Quot.sound, and the sweep reporting OK;
  7. every file of the list exists, the file in paper\ is the arXiv source recorded in
     release_info.json (same SHA-256), and no file to be published contains the path of a
     folder of this machine;
  8. the files for the Palomar registry meet its source rules, and formalization.yaml has no
     value left to fill in (scripts\palomar\precheck.py): the commit of a release is the
     one that gets registered.

A failed check 6 means: run scripts\build_all.cmd again. Messages are ASCII on purpose.
Python 3.7 or later.
"""
import hashlib
import json
import pathlib
import re
import subprocess
import sys
import zipfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB_NAME = "InfiniteAtomizedSemilattices"
LIB = ROOT / LIB_NAME
ROOT_MODULE = ROOT / (LIB_NAME + ".lean")
SCRIPTS = ROOT / "scripts"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
STATEMENTS = ["0-guide.md", "1-definitions.md", "2-section2.md", "3-section3.md",
              "4-section4.md", "5-examples.md", "6-birkhoff-frink.md"]

PUBLIC = [
    ".gitattributes",
    ".gitignore",
    ".github/workflows/ci.yml",
    ".github/workflows/palomar-preflight.yml",
    "CITATION.cff",
    "Challenge.lean",
    "IASLean-statements.pdf",
    "LICENSE",
    "README.md",
    "Solution.lean",
    LIB_NAME + ".lean",
    "audit.log",
    "build.log",
    "comparator.json",
    "docs/NOTES.md",
    "formalization.yaml",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "palomar_spec.json",
    "paper/InfiniteSemilattices2026.pdf",
    "paper/InfiniteSemilattices2026.tex",
    "paper/README.md",
    "scripts/AxiomAudit.lean",
    "scripts/build_all.cmd",
    "scripts/build_all.py",
    "scripts/gen_axiom_audit.py",
    "scripts/leansrc.py",
    "scripts/make_release.py",
    "scripts/palomar/closure_template.lean.txt",
    "scripts/palomar/gen_challenge.py",
    "scripts/palomar/precheck.py",
    "scripts/palomar/run_comparator.py",
    "scripts/release_info.json",
    "scripts/scan_sorries.py",
    "scripts/stamp_release.py",
    "scripts/statements/build.py",
    "scripts/statements/make_pdf.py",
    "statementsMap.md",
] + ["docs/statements/" + n for n in STATEMENTS] \
  + ["scripts/statements/specs/" + n for n in STATEMENTS]
# the modules of the library are added from the import list of the root module

LOCAL_PATH = re.compile(r"[A-Za-z]:\\\\?Users\\|/home/[A-Za-z0-9_.-]+/|/Users/[A-Za-z0-9_.-]+/")
TEXT_SUFFIXES = {".lean", ".md", ".py", ".cmd", ".log", ".toml", ".json", ".cff", ".yml",
                 ".yaml", ".txt", ".tex", ""}


def imported_modules():
    names = []
    for line in ROOT_MODULE.read_text(encoding="utf-8").splitlines():
        m = re.match(r"\s*(?:public\s+)?import\s+" + LIB_NAME + r"\.(\w+)\s*$", line)
        if m:
            names.append(m.group(1))
    return names


def run(script, *args):
    """Run one of the scripts; return (exit code, its output)."""
    p = subprocess.run([sys.executable, str(SCRIPTS / script)] + list(args), cwd=str(ROOT),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.returncode, p.stdout.decode("utf-8", errors="replace").strip()


def ascii_only(s):
    return s.encode("ascii", errors="replace").decode("ascii")


def tail(output, n=6):
    lines = [ascii_only(x) for x in output.splitlines() if x.strip()]
    return ["      " + x for x in lines[-n:]]


def check_imports():
    mods = imported_modules()
    on_disk = sorted(p.stem for p in LIB.glob("*.lean"))
    problems = []
    for n in on_disk:
        if n not in mods:
            problems.append("not imported by the root module: %s.lean" % n)
    for n in mods:
        if n not in on_disk:
            problems.append("imported by the root module but not in the folder: " + n)
    extra = sorted(p.name for p in LIB.iterdir() if p.suffix != ".lean")
    if extra:
        problems.append("files in the library folder that are not Lean modules: "
                        + ", ".join(extra))
    return problems


def check_script(script, *args):
    rc, out = run(script, *args)
    return [] if rc == 0 else ["%s %s failed:" % (script, " ".join(args))] + tail(out)


def check_logs():
    problems = []
    build_log = ROOT / "build.log"
    audit_log = ROOT / "audit.log"
    audit_lean = SCRIPTS / "AxiomAudit.lean"
    for p in (build_log, audit_log):
        if not p.exists():
            return ["%s is missing: run scripts\\build_all.cmd" % p.name]
    sources = list(LIB.glob("*.lean")) + [ROOT_MODULE, ROOT / "lakefile.toml",
                                           ROOT / "lake-manifest.json", ROOT / "lean-toolchain"]
    newest = max(sources, key=lambda p: p.stat().st_mtime)
    if build_log.stat().st_mtime < newest.stat().st_mtime:
        problems.append("build.log is older than %s: run scripts\\build_all.cmd"
                        % newest.relative_to(ROOT).as_posix())
    newest_audit = max(sources + [audit_lean], key=lambda p: p.stat().st_mtime)
    if audit_log.stat().st_mtime < newest_audit.stat().st_mtime:
        problems.append("audit.log is older than %s: run scripts\\build_all.cmd"
                        % newest_audit.relative_to(ROOT).as_posix())

    text = build_log.read_text(encoding="utf-8", errors="replace")
    sections = {}
    for m in re.finditer(r"^== lake build ?(\S*) ==\n(.*?)(?=^== |\Z)", text, flags=re.M | re.S):
        sections[m.group(1)] = m.group(2)
    not_built = [n for n in imported_modules()
                 if "Build completed successfully" not in sections.get(LIB_NAME + "." + n, "")]
    if not_built:
        problems.append("build.log has no successful build of: " + ", ".join(not_built))
    if "Build completed successfully" not in sections.get("", ""):
        problems.append("build.log has no successful build of the root module")

    text = audit_log.read_text(encoding="utf-8", errors="replace")
    if "sorryAx" in text:
        problems.append("audit.log mentions sorryAx")
    audited = {}
    # a name may itself end in a prime, as in 'Atomizes.nu_isLUB'' depends on axioms: [...]
    for m in re.finditer(r"(?m)^'(.+?)' depends on axioms:\s*\[([^\]]*)\]", text):
        audited[m.group(1)] = {a.strip() for a in m.group(2).replace("\n", " ").split(",")
                               if a.strip()}
    for m in re.finditer(r"(?m)^'(.+?)' does not depend on any axioms", text):
        audited[m.group(1)] = set()
    bad = sorted(n for n, axioms in audited.items() if not axioms <= ALLOWED_AXIOMS)
    if bad:
        problems.append("audit.log: axioms other than the three allowed in %d declarations, "
                        "the first: %s" % (len(bad), ascii_only(bad[0])))
    listed = set(re.findall(r"(?m)^#print axioms (\S+)\s*$",
                            audit_lean.read_text(encoding="utf-8")))
    if listed != set(audited):
        only_lean = sorted(listed - set(audited))
        only_log = sorted(set(audited) - listed)
        problems.append("audit.log and AxiomAudit.lean do not have the same declarations "
                        "(%d only in the file, %d only in the log%s): run scripts\\build_all.cmd"
                        % (len(only_lean), len(only_log),
                           ", e.g. " + ascii_only((only_lean + only_log)[0])))
    if not re.search(r"(?m)^Sweep: .*\. OK\s*$", text):
        problems.append("audit.log: the sweep over the constants of the library is not OK")
    return problems, len(audited)


def public_files():
    return PUBLIC + ["%s/%s.lean" % (LIB_NAME, n) for n in imported_modules()]


def check_files(files, info):
    problems = []
    paper = ROOT / "paper" / "InfiniteSemilattices2026.tex"
    if paper.is_file() and sha256(paper) != info.get("paper_sha256"):
        problems.append("paper/InfiniteSemilattices2026.tex is not the file recorded in "
                        "release_info.json (paper_sha256): it must be the arXiv source, "
                        "byte for byte")
    paper_pdf = ROOT / "paper" / "InfiniteSemilattices2026.pdf"
    if paper_pdf.is_file() and sha256(paper_pdf) != info.get("paper_pdf_sha256"):
        problems.append("paper/InfiniteSemilattices2026.pdf is not the file recorded in "
                        "release_info.json (paper_pdf_sha256): it must be the PDF that arXiv "
                        "serves for this version of the paper")
    notice = ROOT / "paper" / "README.md"
    if notice.is_file():
        text = notice.read_text(encoding="utf-8")
        for key in ("paper_sha256", "paper_pdf_sha256"):
            if not info.get(key) or info[key] not in text:
                problems.append("paper/README.md does not give the checksum recorded in "
                                "release_info.json (%s)" % key)
    for rel in files:
        p = ROOT / rel
        if not p.is_file():
            problems.append("missing: " + rel)
            continue
        if p.suffix in TEXT_SUFFIXES:
            m = LOCAL_PATH.search(p.read_text(encoding="utf-8", errors="replace"))
            if m:
                problems.append("%s contains a path of this machine (%s...)"
                                % (rel, ascii_only(m.group(0))))
    return problems


def warnings():
    out = []
    pdf = ROOT / "IASLean-statements.pdf"
    mds = [ROOT / "docs" / "statements" / n for n in STATEMENTS]
    if pdf.exists() and all(p.exists() for p in mds):
        if pdf.stat().st_mtime < max(p.stat().st_mtime for p in mds):
            out.append("the PDF is older than the documents it is made from "
                       "(scripts\\statements\\make_pdf.py)")
    here = {p.name for p in (ROOT / "docs" / "statements").iterdir()}
    if "IASLean-statements.pdf" in here:
        out.append("docs\\statements\\IASLean-statements.pdf is an old copy: the PDF is now "
                   "at the root of the package; delete the old copy")
        here.discard("IASLean-statements.pdf")
    extra = sorted(here - set(STATEMENTS))
    if extra:
        out.append("docs\\statements has files that are not published: " + ", ".join(extra))
    return out


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main(argv):
    force = "--force" in argv
    dry = "--dry-run" in argv
    info = json.loads((SCRIPTS / "release_info.json").read_text(encoding="utf-8"))
    name = "%s-%s" % (info["name"], info["version"])
    files = sorted(public_files())
    failed = 0
    audited = 0
    steps = [
        ("1. root module and library folder", check_imports),
        ("2. release data complete and stamped", lambda: check_script("stamp_release.py", "--check")),
        ("3. AxiomAudit.lean lists every declaration",
         lambda: check_script("gen_axiom_audit.py", "--check")),
        ("4. documents agree with the sources",
         lambda: check_script("statements/build.py", "--check")),
        ("5. no sorry in the library", lambda: check_script("scan_sorries.py", LIB_NAME)),
        ("6. build.log and audit.log", check_logs),
        ("7. files to publish", lambda: check_files(files, info)),
        ("8. files for the Palomar registry", lambda: check_script("palomar/precheck.py")),
    ]
    for title, fn in steps:
        result = fn()
        if isinstance(result, tuple):
            result, audited = result
        print("%-45s %s" % (title, "ok" if not result else "FAILED"))
        for line in result:
            print("   " + line if not line.startswith("      ") else line)
        failed += 1 if result else 0
    for w in warnings():
        print("note: " + w)
    if failed and not force:
        print("\n%d check(s) failed: nothing written." % failed)
        return 1
    if dry:
        print("\nchecks passed (dry run: nothing written)." if not failed
              else "\n%d check(s) failed (dry run)." % failed)
        return 1 if failed else 0

    out = ROOT / (name + ".zip")
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as z:
        for rel in files:
            if (ROOT / rel).is_file():
                z.write(ROOT / rel, "%s/%s" % (name, rel))
    print("\n%s: %d files, %.1f MB%s" % (out.name, len(files), out.stat().st_size / 1e6,
                                        "  (WITH %d FAILED CHECKS)" % failed if failed else ""))
    print("  %d declarations audited; %d modules" % (audited, len(imported_modules())))
    print("  SHA-256 of the zip:   " + sha256(out))
    print("  SHA-256 of the paper: " + sha256(ROOT / "paper" / "InfiniteSemilattices2026.tex"))
    print("  SHA-256 of its PDF:   " + sha256(ROOT / "paper" / "InfiniteSemilattices2026.pdf"))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
