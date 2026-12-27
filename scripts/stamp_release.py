#!/usr/bin/env python3
r"""Write the data of a release into the files that show it. For the maintainer.

The data live in one place, scripts\release_info.json: name, version, date, the DOI of the
version and the DOI of all versions, repository, the arXiv version of the paper, the
copyright holder. This program copies them to

    README.md         the three blocks between <!-- ...:begin --> and <!-- ...:end -->
    CITATION.cff      written whole
    lakefile.toml     the line `version = "..."`
    every Lean file   the copyright block at the top (only once a copyright holder is set)

    python scripts\stamp_release.py                             stamp from release_info.json
    python scripts\stamp_release.py --holder "Name" --doi 10.5281/zenodo.1234567 --date today
                                                                set values, then stamp
    python scripts\stamp_release.py --check                     change nothing; say what is
                                                                missing or out of step

Other options: --repo URL, --arxiv-version v4, --version 4.0.0, --all-versions-doi DOI. An
empty value clears a field, as in --repo "". --doi is the DOI of this version, which Zenodo
reserves when the new version of the record is started; the DOI of all versions stays the
same from one release to the next. The copyright block changes the Lean files, so the
library has to be built again afterwards (scripts\build_all.cmd); the other changes do not
touch the library.
Python 3.7 or later.
"""
import datetime
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
INFO = ROOT / "scripts" / "release_info.json"
LIB_NAME = "InfiniteAtomizedSemilattices"
REQUIRED = ["version", "date_released", "doi", "copyright_holder", "paper_arxiv_version"]
OPTIONS = {"--holder": "copyright_holder", "--doi": "doi", "--date": "date_released",
           "--repo": "repository", "--arxiv-version": "paper_arxiv_version",
           "--version": "version", "--all-versions-doi": "doi_all_versions"}
PAPER_AUTHORS = [("Fernando", "Martin-Maroto"), ("Antonio", "Ricciardo"), ("David", "Méndez"),
                 ("Gonzalo", "G. de Polavieja")]
PAPER_TITLE = "Infinite Atomized Semilattices"


def read(path):
    with open(path, encoding="utf-8", newline="") as f:
        return f.read()


def write(path, text):
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(text)


def load():
    return json.loads(read(INFO))


def save(info):
    write(INFO, json.dumps(info, indent=2, ensure_ascii=False) + "\n")


def arxiv(info):
    return "arXiv:%s%s" % (info["paper_arxiv"], info["paper_arxiv_version"])


def author_names(info):
    return ["%s %s" % (a["given"], a["family"]) for a in info["authors"]]


# ---------------------------------------------------------------- README

def release_block(info):
    date = info["date_released"] or "release date not set"
    lines = ["**Version %s** (%s). It formalizes the text posted as" % (info["version"], date),
             "[%s](https://arxiv.org/abs/%s%s); the paper and its source are in `paper/`."
             % (arxiv(info), info["paper_arxiv"], info["paper_arxiv_version"])]
    if info["doi"]:
        lines.append("DOI of this version: [%s](https://doi.org/%s)." % (info["doi"], info["doi"]))
    else:
        lines.append("DOI of this version: not assigned yet.")
    if info.get("doi_all_versions"):
        lines.append("DOI of all versions, the one the paper cites: [%s](https://doi.org/%s)."
                     % (info["doi_all_versions"], info["doi_all_versions"]))
    if info["repository"]:
        lines.append("Repository: <%s>." % info["repository"])
    return "\n".join(lines)


def citation_block(info):
    year = (info["date_released"] or info["copyright_year"])[:4]
    doi_url = ("https://doi.org/" + info["doi"]) if info["doi"] else "DOI not assigned yet"
    initials = ", ".join("%s. %s" % (a["given"][0], a["family"]) for a in info["authors"])
    bib_authors = " and ".join("%s, %s" % (a["family"], a["given"]) for a in info["authors"])
    out = ["To cite this version of the library:",
           "",
           "> %s, *%s: a Lean 4 formalization of \"%s\"*, version %s, %s. %s"
           % (initials, info["name"], PAPER_TITLE, info["version"], year, doi_url),
           "",
           "```bibtex",
           "@software{%s," % info["name"],
           "  author  = {%s}," % bib_authors,
           "  title   = {{%s}: a {Lean} 4 formalization of ``{%s}''},"
           % (info["name"], PAPER_TITLE.replace(" ", "} {")),
           "  version = {%s}," % info["version"],
           "  year    = {%s}," % year]
    if info["doi"]:
        out += ["  doi     = {%s}," % info["doi"],
                "  url     = {https://doi.org/%s}" % info["doi"]]
    else:
        out[-1] = out[-1].rstrip(",")
    out += ["}",
            "```",
            ""]
    if info.get("doi_all_versions"):
        out += ["To cite the library without a version, use the DOI of all versions,",
                "<https://doi.org/%s>, which leads to the latest one." % info["doi_all_versions"],
                ""]
    out += ["The paper: F. Martin-Maroto, A. Ricciardo, D. Méndez, G. G. de Polavieja,",
            "*%s*, %s." % (PAPER_TITLE, arxiv(info))]
    return "\n".join(out)


def licence_block(info):
    first = ""
    if info["copyright_holder"]:
        first = "Copyright (c) %s %s. " % (info["copyright_year"], info["copyright_holder"])
    return (first + "The Lean sources, the scripts and the documents are licensed under the\n"
            "Apache License 2.0 (see `LICENSE`). The files in `paper/` are the paper, %s, and "
            "its\nsource: they belong to its authors, who distribute them under %s, and they are "
            "not\ncovered by the Apache licence (see `paper/README.md`)."
            % (arxiv(info), info["paper_licence"]))


def stamp_readme(text, info):
    for key, body in (("release-info", release_block(info)), ("citation", citation_block(info)),
                      ("licence", licence_block(info))):
        begin = "<!-- %s:begin -->" % key
        end = "<!-- %s:end -->" % key
        if text.count(begin) != 1 or text.count(end) != 1:
            raise SystemExit("README.md: the markers of the block '%s' are missing" % key)
        i = text.index(begin) + len(begin)
        j = text.index(end)
        text = text[:i] + "\n" + body + "\n" + text[j:]
    return text


# ---------------------------------------------------------------- CITATION.cff

def quoted(s):
    return '"%s"' % s.replace("\\", "\\\\").replace('"', '\\"')


def citation_cff(info):
    out = ["cff-version: 1.2.0",
           "message: " + quoted("If you use this formalization, please cite it as below."),
           "type: software",
           "title: " + quoted("%s: a Lean 4 formalization of \"%s\"" % (info["name"], PAPER_TITLE)),
           "version: " + quoted(info["version"])]
    if info["date_released"]:
        out.append("date-released: " + quoted(info["date_released"]))
    if info["doi"]:
        out.append("doi: " + quoted(info["doi"]))
    if info.get("doi_all_versions"):
        out += ["identifiers:",
                "  - type: doi",
                "    value: " + quoted(info["doi_all_versions"]),
                "    description: " + quoted("All versions of %s" % info["name"])]
    out.append("license: Apache-2.0")
    if info["repository"]:
        out.append("repository-code: " + quoted(info["repository"]))
    out.append("authors:")
    for a in info["authors"]:
        out.append("  - family-names: " + quoted(a["family"]))
        out.append("    given-names: " + quoted(a["given"]))
        if a.get("affiliation"):
            out.append("    affiliation: " + quoted(a["affiliation"]))
        if a.get("orcid"):
            out.append("    orcid: " + quoted("https://orcid.org/" + a["orcid"]))
    out += ["references:",
            "  - type: article",
            "    title: " + quoted(PAPER_TITLE),
            "    authors:"]
    for given, family in PAPER_AUTHORS:
        out.append("      - family-names: " + quoted(family))
        out.append("        given-names: " + quoted(given))
    out.append("    url: " + quoted("https://arxiv.org/abs/%s%s"
                                    % (info["paper_arxiv"], info["paper_arxiv_version"])))
    out.append("    notes: " + quoted("The text that this version of the library formalizes: "
                                      + arxiv(info)))
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------- lakefile and Lean files

def stamp_lakefile(text, info):
    new, n = re.subn(r'(?m)^version\s*=\s*"[^"]*"', 'version = "%s"' % info["version"], text)
    if n != 1:
        raise SystemExit('lakefile.toml: expected one line `version = "..."`')
    return new


def lean_files():
    return sorted((ROOT / LIB_NAME).glob("*.lean")) + [ROOT / (LIB_NAME + ".lean")]


def copyright_block(info):
    return ("/-\n"
            "Copyright (c) %s %s. All rights reserved.\n"
            "Released under Apache 2.0 license as described in the file LICENSE.\n"
            "Authors: %s\n"
            "-/\n" % (info["copyright_year"], info["copyright_holder"],
                      ", ".join(author_names(info))))


def stamp_lean(text, info):
    """The file with the copyright block of `info` at its top (none if no holder is set)."""
    eol = "\r\n" if "\r\n" in text else "\n"
    body = text
    m = re.match(r"/-\r?\nCopyright \(c\)[^\n]*\n(?:[^\n]*\n)*?-/\r?\n", text)
    if m:
        body = text[m.end():]
    if not info["copyright_holder"]:
        return body
    return copyright_block(info).replace("\n", eol) + body


# ---------------------------------------------------------------- main

def planned(info):
    """path -> the text the file should have."""
    out = {ROOT / "README.md": stamp_readme(read(ROOT / "README.md"), info),
           ROOT / "CITATION.cff": citation_cff(info),
           ROOT / "lakefile.toml": stamp_lakefile(read(ROOT / "lakefile.toml"), info)}
    for p in lean_files():
        out[p] = stamp_lean(read(p), info)
    return out


def missing_fields(info):
    return [k for k in REQUIRED if not info.get(k)]


def main(argv):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    info = load()
    check = "--check" in argv
    changed_info = False
    i = 0
    while i < len(argv):
        a = argv[i]
        if a in OPTIONS:
            if i + 1 >= len(argv):
                raise SystemExit("%s needs a value" % a)
            value = argv[i + 1].strip()
            if a == "--date" and value == "today":
                value = datetime.date.today().isoformat()
            if a == "--date" and value and not re.fullmatch(r"\d{4}-\d{2}-\d{2}", value):
                raise SystemExit("--date: write the date as 2026-12-31, or `today`")
            if a in ("--doi", "--all-versions-doi"):
                value = re.sub(r"^https?://(dx\.)?doi\.org/", "", value)
            if info.get(OPTIONS[a]) != value:
                info[OPTIONS[a]] = value
                changed_info = True
            i += 2
        elif a == "--check":
            i += 1
        else:
            raise SystemExit("unknown option %s (see the top of this file)" % a)
    if check and changed_info:
        raise SystemExit("--check changes nothing: give it alone")
    plan = planned(info)
    stale = [p for p, text in plan.items()
             if not p.exists() or read(p).replace("\r\n", "\n") != text.replace("\r\n", "\n")]
    missing = missing_fields(info)
    if check:
        for k in missing:
            print("release_info.json: \"%s\" is not set" % k)
        for p in stale:
            print("out of step with release_info.json: %s" % p.relative_to(ROOT).as_posix())
        if not missing and not stale:
            print("release data complete and stamped: %s %s, %s, DOI %s"
                  % (info["name"], info["version"], arxiv(info), info["doi"]))
        return 0 if not missing and not stale else 1
    if changed_info:
        save(info)
    lean_changed = 0
    for p in stale:
        write(p, plan[p])
        if p.suffix == ".lean":
            lean_changed += 1
        else:
            print("stamped %s" % p.relative_to(ROOT).as_posix())
    if lean_changed:
        print("stamped the copyright block of %d Lean files: run scripts\\build_all.cmd again"
              % lean_changed)
    if not stale:
        print("nothing to change")
    for k in missing:
        print("still to set: \"%s\"" % k)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
