#!/usr/bin/env python3
r"""Write Challenge.lean, Solution.lean and comparator.json for a Palomar submission of the
library, from a list of theorem names (palomar_spec.json at the package root).

    python scripts/palomar/gen_challenge.py            write the three files
    python scripts/palomar/gen_challenge.py --check    say whether the files on disk are current

How the Challenge is made.  `lake comparator` accepts a Solution when every theorem named in
comparator.json has the same statement in Challenge and Solution, and every constant that
those statements use, directly or through definitions, is the same declaration in both.  So
the Challenge has to contain, under the names they have in the library, the definitions the
selected statements depend on.  This script
  1. asks Lean for that dependency closure (closure_template.lean.txt, run on the built library);
  2. copies each declaration of the closure from the library sources, character for
     character and with its docstring, together with the `universe`, `variable`,
     `namespace` and `open` lines in force where it stands, so that Lean elaborates it in
     the Challenge exactly as in the library;
  3. copies each selected theorem with its docstring and statement, the proof replaced by
     `sorry`.
Nothing is retyped by hand: the statement a reader audits in the Challenge is the text of the
library.  The Solution imports the library, where the same names carry the proofs.

Needs the library built (`lake build`), Python 3.8 or later.
"""
import json, pathlib, re, subprocess, sys, tempfile, os

HERE = pathlib.Path(__file__).resolve().parent
LIB_NAME = "InfiniteAtomizedSemilattices"

def find_root():
    for p in [pathlib.Path.cwd()] + list(HERE.parents):
        if (p / "lakefile.toml").exists() and (p / LIB_NAME).is_dir(): return p
    raise SystemExit("run from the package root")

def root_modules(root):
    txt = (root / f"{LIB_NAME}.lean").read_text(encoding="utf-8")
    return re.findall(rf"^\s*(?:public\s+)?import\s+{LIB_NAME}\.(\w+)", txt, re.M)

def run_closure(root, targets):
    src = (HERE / "closure_template.lean.txt").read_text(encoding="utf-8")
    src = src.replace("IMPORTS", "\n".join(f"import all {LIB_NAME}.{m}" for m in root_modules(root)))
    src = src.replace("TARGETS", ", ".join("`" + t for t in targets))
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(src); tmp = f.name
    try:
        p = subprocess.run(["lake", "env", "lean", tmp], cwd=root, capture_output=True,
                           text=True, encoding="utf-8")
    finally:
        os.unlink(tmp)
    if p.returncode != 0: raise SystemExit("closure script failed:\n" + p.stdout + p.stderr)
    rows = []
    for l in p.stdout.splitlines():
        f = l.split("\t")
        if len(f) == 6: rows.append(dict(name=f[0], kind=f[1], mod=f[2].split(".")[-1],
                                         a=int(f[3]), b=int(f[4]), tag=f[5]))
    return rows

# ---------------------------------------------------------------------------- source blocks
CTX = re.compile(r"^(universe|variable|namespace|end|section|open|noncomputable section)\b")
HEAD = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|instance|inductive|class)\b")

def blocks_of(lines):
    """Split a file into blocks.  Each block: dict(kind, a, b) with 1-based inclusive lines.
    kind: 'ctx' (universe/variable/namespace/end/section/standalone open), 'decl'
    (a declaration with its docstring, attributes and `open … in` prefix), 'other'."""
    out = []; i = 0; n = len(lines)
    def cont(j):                 # continuation: indented, or blank followed by indented
        while j < n:
            t = lines[j]
            if t.startswith((" ", "\t")): j += 1; continue
            if t.strip() == "":
                k = j
                while k < n and lines[k].strip() == "": k += 1
                if k < n and lines[k].startswith((" ", "\t")): j = k; continue
            break
        return j
    while i < n:
        l = lines[i]
        if l.strip() == "": i += 1; continue
        if l.startswith("/-!") or (l.startswith("/-") and not l.startswith("/--")):
            j = i; depth = 0
            while j < n:
                depth += lines[j].count("/-") - lines[j].count("-/")
                j += 1
                if depth <= 0: break
            out.append(dict(kind="other", a=i+1, b=j)); i = j; continue
        if l.startswith("--"): out.append(dict(kind="other", a=i+1, b=i+1)); i += 1; continue
        # a declaration, possibly preceded by `open X in`, a docstring, attribute lines
        j = i
        while j < n and re.match(r"^(open\s.*\sin|set_option\s.*\sin)\s*$", lines[j]): j += 1
        if j < n and lines[j].startswith("/--"):
            while not lines[j].rstrip().endswith("-/"): j += 1
            j += 1
        while j < n and re.match(r"^@\[[^\]]*\]\s*$", lines[j]): j += 1
        if j < n and HEAD.match(lines[j]):
            e = cont(j + 1)
            while e > j + 1 and lines[e-1].strip() == "": e -= 1
            out.append(dict(kind="decl", a=i+1, b=e, head=j+1)); i = e; continue
        if CTX.match(l) and j == i:
            e = cont(i + 1)
            while e > i + 1 and lines[e-1].strip() == "": e -= 1
            out.append(dict(kind="ctx", a=i+1, b=e)); i = e; continue
        e = cont(i + 1); out.append(dict(kind="other", a=i+1, b=max(e, i+1))); i = max(e, i+1)
    return out

def statement_end(text):
    """Offset of the top-level `:=` of a declaration."""
    depth = 0; i = 0
    while i < len(text):
        if text.startswith("--", i):
            k = text.find("\n", i); i = len(text) if k < 0 else k; continue
        ch = text[i]
        if ch in "([{⟨": depth += 1
        elif ch in ")]}⟩": depth -= 1
        elif depth == 0 and text.startswith(":=", i): return i
        elif depth == 0 and re.match(r"\swhere\s*(\n|$)", text[i:i+8]): return i   # `theorem … where` + fields
        i += 1
    raise SystemExit("no := in\n" + text)

def prune(items):
    """Drop context lines that no kept declaration needs: empty namespace/section pairs,
    and universe/variable/open lines with no declaration after them in their scope."""
    changed = True
    while changed:
        changed = False
        # trailing context inside a scope
        for k in range(len(items) - 1, -1, -1):
            kind, txt = items[k]
            if kind != "ctx" or re.match(r"^(namespace|section|noncomputable section|end)\b", txt): continue
            nxt = items[k+1] if k + 1 < len(items) else ("eof", "")
            if nxt[0] == "eof" or (nxt[0] == "ctx" and nxt[1].startswith("end")):
                del items[k]; changed = True
        # empty pairs
        k = 0
        while k + 1 < len(items):
            a, b = items[k], items[k+1]
            if a[0] == "ctx" and b[0] == "ctx" and re.match(r"^(namespace|section)\b", a[1]) \
               and b[1].startswith("end"):
                del items[k:k+2]; changed = True; k = max(k-1, 0)
            else: k += 1
    return items

def project(root, mod, wanted, targets_here):
    """The part of one library file the Challenge needs."""
    lines = (root / LIB_NAME / f"{mod}.lean").read_text(encoding="utf-8").replace("\r\n", "\n").split("\n")
    items = []; used = set()
    for b in blocks_of(lines):
        text = "\n".join(lines[b["a"]-1:b["b"]])
        if b["kind"] == "ctx":
            if re.match(r"^@\[expose\]|^public section", text): continue
            items.append(("ctx", text)); continue
        if b["kind"] != "decl": continue
        hit = [w for w in wanted if b["a"] <= w["a"] <= b["b"] or b["a"] <= w["b"] <= b["b"]
               or (w["a"] <= b["head"] <= w["b"])]
        if not hit: continue
        used.update(w["name"] for w in hit)
        is_target = any(w["tag"] == "target" for w in hit)
        if is_target:
            head_off = sum(len(x) + 1 for x in lines[b["a"]-1:b["head"]-1])
            body = text[head_off:]
            text = text[:head_off] + body[:statement_end(body)].rstrip() + " := by\n  sorry"
        items.append(("target" if is_target else "decl", text))
    missing = [w["name"] for w in wanted if w["name"] not in used]
    if missing: raise SystemExit(f"{mod}: no source block found for {missing}")
    return prune(items)

def mathlib_imports(root, mods):
    imps = []
    for m in mods:
        for l in (root / LIB_NAME / f"{m}.lean").read_text(encoding="utf-8").splitlines():
            x = re.match(r"^\s*(?:public\s+)?import\s+(Mathlib\.\S+)", l)
            if x and x.group(1) not in imps: imps.append(x.group(1))
    return imps

HEADER = '''/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
module

{imports}

/-!
# {title}

{intro}

This file is generated by `scripts/palomar/gen_challenge.py` from the sources of the library
`InfiniteAtomizedSemilattices`: every definition below is the definition of the library,
copied with its documentation, and every theorem is a theorem of the library with its proof
replaced by `sorry`.  The proofs are in the library, which `Solution.lean` imports.
-/

@[expose] public section
'''

def wrap(text, width=98):
    """Wrap the paragraphs and the `* ` items of the introduction at `width` columns."""
    import textwrap
    out = []
    for line in text.split("\n"):
        if not line.strip(): out.append(""); continue
        hang = "  " if line.startswith("* ") else ""
        out.extend(textwrap.wrap(line, width=width, subsequent_indent=hang,
                                 break_long_words=False, break_on_hyphens=False))
    return "\n".join(out)

def build(root, spec_path=None):
    spec = json.loads((spec_path or root / "palomar_spec.json").read_text(encoding="utf-8"))
    targets = spec["theorems"]
    rows = run_closure(root, targets)
    by_mod = {}
    for r in rows: by_mod.setdefault(r["mod"], []).append(r)
    order = [m for m in root_modules(root) if m in by_mod]
    parts = []; stats = dict(defs=0, lemmas_with_proof=[], targets=0)
    for m in order:
        items = project(root, m, by_mod[m], targets)
        if not items: continue
        parts.append(f"/-! ### From `{LIB_NAME}/{m}.lean` -/\n\nsection\n\n" +
                     "\n\n".join(t for _, t in items) + "\n\nend")
        stats["targets"] += sum(1 for k, _ in items if k == "target")
        stats["defs"] += sum(1 for k, _ in items if k == "decl")
    structs = {r["name"] for r in rows if r["kind"] == "inductive"}
    stats["lemmas_with_proof"] = sorted(r["name"] for r in rows if r["tag"] == "dep" and r["kind"] == "theorem"
                                        and "._" not in r["name"] and r["name"].rsplit(".", 1)[0] not in structs)
    imports = "\n".join("public import " + i for i in mathlib_imports(root, ["IASBasic"]))
    challenge = HEADER.format(imports=imports, title=spec["title"], intro=wrap(spec["intro"].strip())) \
        + "\n" + "\n\n".join(parts) + "\n"
    solution = ('/-\nCopyright (c) 2026 Algebraic AI. All rights reserved.\n'
                'Released under Apache 2.0 license as described in the file LICENSE.\n'
                'Authors: Antonio Ricciardo\n-/\nmodule\n\n'
                f'public import {LIB_NAME}\n\n'
                '/-!\n# Solution\n\nThe theorems stated in `Challenge.lean` are theorems of the library, under the same\n'
                'names; importing the library provides them with their proofs.  `lake comparator` checks\n'
                'that each has the statement given in the Challenge, that the definitions the statements\n'
                'use are the same in both, and that the proofs use no axiom other than `propext`,\n'
                '`Quot.sound` and `Classical.choice`.\n-/\n')
    comparator = json.dumps({"challenge_module": "Challenge", "solution_module": "Solution",
                             "theorem_names": targets,
                             "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]},
                            indent=2, ensure_ascii=False) + "\n"
    return {"Challenge.lean": challenge, "Solution.lean": solution, "comparator.json": comparator}, stats, rows

def main(argv):
    root = find_root()
    spec_path = pathlib.Path(argv[argv.index("--spec") + 1]).resolve() if "--spec" in argv else None
    files, stats, rows = build(root, spec_path)
    if "--dry" in argv:               # sizes only, nothing written
        ch = files["Challenge.lean"]
        print(f"{len(json.loads((spec_path or root / 'palomar_spec.json').read_text(encoding='utf-8'))['theorems'])} theorems -> "
              f"Challenge of {ch.count(chr(10))} lines, {len(ch.encode('utf-8'))/1024:.1f} KiB; "
              f"{stats['defs']} declarations copied, {len(stats['lemmas_with_proof'])} of them lemmas with proofs")
        if "--out" in argv: pathlib.Path(argv[argv.index("--out") + 1]).write_text(ch, encoding="utf-8")
        return 0
    if "--check" in argv:
        bad = [n for n, t in files.items()
               if not (root / n).exists() or (root / n).read_text(encoding="utf-8").replace("\r\n", "\n") != t]
        print("Palomar files are current" if not bad else f"NOT current: {bad}"); return 1 if bad else 0
    for n, t in files.items():
        with open(root / n, "w", encoding="utf-8", newline="\n") as f: f.write(t)
    ch = files["Challenge.lean"]
    print(f"wrote Challenge.lean: {ch.count(chr(10))} lines, {len(ch.encode('utf-8'))/1024:.1f} KiB; "
          f"{stats['targets']} theorems stated, {stats['defs']} declarations copied; "
          f"{len(rows)} constants in the closure")
    if stats["lemmas_with_proof"]:
        print("library lemmas copied with their proofs (definitions use them):", ", ".join(stats["lemmas_with_proof"]))
    return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
