#!/usr/bin/env python3
r"""Local pre-flight for a Palomar submission: the mechanical requirements of the Palomar
submission policy that can be checked without Lean and without Linux.

    python scripts\palomar\precheck.py                  before submitting: everything must hold
    python scripts\palomar\precheck.py --allow-draft    while formalization.yaml still carries its
                                                      `draft` line or a TODO: these are reported
                                                      and do not fail the check

It does not replace Palomar's own verification, and it does not run `lake comparator`
(Linux only: the GitHub workflow runs it).  The policy it follows is CONTRIBUTING.md of
github.com/PalomarRegistry/PalomarPolicy, read on 2026-12-25; MIN_TOOLCHAIN and EXCLUDED
copy toolchains.json of github.com/PalomarRegistry/PalomarSubmission of the same day and
must be looked up again before submitting.  Python 3.8 or later; PyYAML is used for
formalization.yaml when it is installed.
"""
import json, os, pathlib, re, sys

MIN_TOOLCHAIN = "v4.35.0-rc2"
EXCLUDED = {"v4.38.0-rc1"}
ROOT = pathlib.Path(__file__).resolve().parents[2]
ALLOW_DRAFT = "--allow-draft" in sys.argv
errors, warnings = [], []
def err(m): errors.append(m)
def warn(m): warnings.append(m)

def version_key(v):
    m = re.fullmatch(r"v(\d+)\.(\d+)\.(\d+)(?:-rc(\d+))?", v)
    if not m: return None
    a, b, c, rc = m.groups()
    return (int(a), int(b), int(c), int(rc) if rc else 10**6)

def has_module_header(text):
    """`module` is the first token after blanks and plain comments (as Palomar checks it)."""
    i = 0
    while i < len(text):
        if text[i] in " \r\n": i += 1
        elif text.startswith("--", i):
            e = text.find("\n", i + 2); i = len(text) if e < 0 else e + 1
        elif text.startswith("/-", i) and not text.startswith(("/--", "/-!"), i):
            i += 3; depth = 1
            while depth:
                m = re.compile(r"/-|-/").search(text, i)
                if m is None: return False
                depth += 1 if m.group() == "/-" else -1; i = m.end()
        else:
            return text.startswith("module", i) and not re.match(r"[A-Za-z0-9_'!?.]", text[i+6:i+7] or " ")
    return False

def lines_of(text): return text.count("\n") + int(bool(text) and not text.endswith("\n"))

# --- toolchain and Lake files
tc = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
m = re.fullmatch(r"leanprover/lean4:(v\S+)", tc)
if not m: err(f"lean-toolchain: `{tc}` is not of the form leanprover/lean4:<version>")
else:
    v = m.group(1); k = version_key(v)
    if k is None: err(f"lean-toolchain: {v} is not a release or release candidate")
    elif k < version_key(MIN_TOOLCHAIN): err(f"lean-toolchain: {v} is older than Palomar's minimum {MIN_TOOLCHAIN}")
    elif v in EXCLUDED: err(f"lean-toolchain: {v} is excluded by Palomar")
ml = ROOT / ".lake" / "packages" / "mathlib" / "lean-toolchain"
if ml.exists() and ml.read_text(encoding="utf-8").strip() != tc:
    err(f"lean-toolchain ({tc}) differs from Mathlib's ({ml.read_text(encoding='utf-8').strip()})")
lakefiles = [n for n in ("lakefile.toml", "lakefile.lean") if (ROOT / n).exists()]
if len(lakefiles) != 1: err(f"exactly one of lakefile.toml / lakefile.lean is required, found {lakefiles}")
man = ROOT / "lake-manifest.json"
if not man.exists(): err("lake-manifest.json is missing")
else:
    for p in json.loads(man.read_text(encoding="utf-8")).get("packages", []):
        if p.get("type") != "git": continue
        if not re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+?(\.git)?", p.get("url", "")):
            err(f"manifest: {p.get('name')}: url must be a plain https://github.com/owner/repository ({p.get('url')})")
        if not re.fullmatch(r"[0-9a-f]{40}", p.get("rev", "")):
            err(f"manifest: {p.get('name')}: rev must be a full 40-character commit SHA")

# --- every Lean source file
size = 0; nlean = 0
for d, dirs, files in os.walk(ROOT):
    dirs[:] = [x for x in dirs if x not in (".git", ".lake")]
    for f in files:
        p = pathlib.Path(d) / f; rel = p.relative_to(ROOT).as_posix()
        if p.is_symlink():
            if f.endswith(".lean"): err(f"{rel}: symbolic links to Lean files are rejected")
            continue
        size += p.stat().st_size
        if re.search(r"\.(olean|ilean|a|bc|dll|dylib|o|obj|so|trace)$", f): err(f"{rel}: compiled artefact in the repository")
        if f == ".gitmodules": err(".gitmodules: Git submodules are rejected")
        if f.endswith(".lean"):
            nlean += 1
            try: t = p.read_bytes().decode("utf-8")
            except UnicodeDecodeError: err(f"{rel}: not valid UTF-8"); continue
            if f != "lakefile.lean" and not has_module_header(t): err(f"{rel}: does not start with `module`")
            if lines_of(t) > 10000: err(f"{rel}: more than 10,000 lines")
if size > 500 * 2**20: err(f"repository is {size/2**20:.0f} MiB, above 500 MiB")

# --- licence
lic = [p.name for p in ROOT.iterdir() if p.is_file() and
       re.fullmatch(r"(licen[sc]e|copying|unlicense|ofl)(\.(md|markdown|txt))?", p.name, re.I)]
if len(lic) != 1: err(f"exactly one licence file is required at the root, found {lic}")

# --- comparator configuration, Challenge and Solution
cfgp = ROOT / "comparator.json"; cfg = {}
if not cfgp.exists(): err("comparator.json is missing")
else:
    cfg = json.loads(cfgp.read_text(encoding="utf-8"))
    req = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
    extra = set(cfg) - req - {"definition_names", "enable_nanoda"}
    if req - set(cfg): err(f"comparator.json: missing keys {sorted(req - set(cfg))}")
    if extra: err(f"comparator.json: keys not accepted {sorted(extra)}")
    if not cfg.get("theorem_names") or not all(isinstance(x, str) and x for x in cfg.get("theorem_names", [])):
        err("comparator.json: theorem_names must be a non-empty list of names")
    if not set(cfg.get("permitted_axioms", [])) <= {"propext", "Quot.sound", "Classical.choice"}:
        err("comparator.json: permitted_axioms may contain only propext, Quot.sound, Classical.choice")
    if cfg.get("challenge_module") == cfg.get("solution_module"): err("comparator.json: the two modules must differ")
    for key in ("challenge_module", "solution_module"):
        src = ROOT / (cfg.get(key, "?").replace(".", "/") + ".lean")
        if not src.exists(): err(f"{key}: {src.relative_to(ROOT)} not found")
    ch = ROOT / (cfg.get("challenge_module", "Challenge").replace(".", "/") + ".lean")
    if ch.exists():
        t = ch.read_text(encoding="utf-8"); n = lines_of(t); kb = len(t.encode("utf-8")) / 1024
        if n > 1000 or kb > 100: err(f"Challenge: {n} lines, {kb:.1f} KiB - the limits are 1,000 lines and 100 KiB")
        elif n > 300 or kb > 32: warn(f"Challenge: {n} lines, {kb:.1f} KiB - above 300 lines or 32 KiB Palomar attaches a warning (harder to audit)")
        bad = [x for x in re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", t, re.M)
               if not x.split(".")[0] in ("Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq")]
        if bad: err(f"Challenge imports project modules: {bad}")

# --- formalization.yaml
fy = ROOT / "formalization.yaml"
if not fy.exists(): err("formalization.yaml is missing")
else:
    raw = fy.read_text(encoding="utf-8")
    if len(raw.encode("utf-8")) > 256 * 1024: err("formalization.yaml is larger than 256 KiB")
    for tag in ("TODO", "TEMPLATE"):
        n = len(re.findall(tag, re.sub(r"(?m)^\s*#.*$", "", raw)))
        if n: (warn if ALLOW_DRAFT else err)(f"formalization.yaml: {n} value(s) still contain {tag}")
    try:
        import yaml
        y = yaml.safe_load(raw) or {}
        pr = y.get("project", {}) or {}
        def nonempty_list(x): return isinstance(x, list) and x and all(isinstance(i, str) and i.strip() for i in x)
        if not (isinstance(pr.get("name"), str) and 0 < len(pr["name"]) <= 300): err("project.name: required, at most 300 characters")
        if not (isinstance(pr.get("description"), str) and 0 < len(pr["description"]) <= 10000): err("project.description: required, at most 10,000 characters")
        if not nonempty_list(pr.get("authors")): err("project.authors: a non-empty list of names (people only)")
        if not nonempty_list(pr.get("responsible_maintainers")): err("project.responsible_maintainers: a non-empty list of names (people only)")
        if not pr.get("license"): err("project.license: required (the SPDX identifier of the licence file)")
        cl = y.get("classification", {}) or {}
        if not (isinstance(cl.get("arxiv"), list) and 1 <= len(cl["arxiv"]) <= 8): err("classification.arxiv: one to eight arXiv codes")
        if len(cl.get("msc2020") or []) > 8: err("classification.msc2020: at most eight codes")
        meth = (y.get("automation", {}) or {}).get("methods")
        if not (isinstance(meth, list) and meth and all(isinstance(i, dict) and i.get("method") for i in meth)):
            err("automation.methods: a non-empty list of entries, each with a method")
        if not (y.get("review", {}) or {}).get("status"): err("review.status: required")
        src = y.get("sources")
        rels = {"formalizes", "adapts", "independently-proves", "background", "other"}
        if not (isinstance(src, list) and src): err("sources: a non-empty list")
        else:
            for s in src:
                if not s.get("title"): err("sources: every source needs a title")
                if s.get("relationship") not in rels: err(f"sources: relationship `{s.get('relationship')}` is not one of {sorted(rels)}")
            orig = [s for s in src if s.get("type") == "original-proof"]
            subst = [s for s in src if s.get("relationship") in ("formalizes", "adapts", "independently-proves")]
            if orig and subst: err("sources: an original-proof entry cannot be combined with formalizes/adapts/independently-proves")
            if not orig and not subst: err("sources: at least one source must be formalizes, adapts or independently-proves")
    except ImportError:
        warn("PyYAML is not installed: the fields of formalization.yaml were not checked (pip install pyyaml)")

for w in warnings: print("warning:", w)
for e in errors: print("ERROR:  ", e)
print(f"\n{nlean} Lean files, toolchain {tc}, {len(cfg.get('theorem_names', []))} theorems in comparator.json: "
      + ("pre-flight OK" if not errors else f"{len(errors)} problem(s)"))
sys.exit(1 if errors else 0)
