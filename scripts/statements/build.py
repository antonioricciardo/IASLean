#!/usr/bin/env python3
r"""Build docs/statements/*.md, the comparison of the Lean statements with the text.

    python scripts\statements\build.py            write the documents
    python scripts\statements\build.py --check    write nothing; say whether the documents on
                                                  disk agree with the sources, and check the
                                                  names and item numbers quoted in the prose

Each document is built from the file of the same name in scripts\statements\specs\. A spec is
the document as a person wrote it (the quotation of the paper, the reading, the
correspondence), with three kinds of line that this program expands:

    @head <item> | <declarations>   the line under a title: the \label of the item in the
                                    text, the declarations, the files that contain them.
                                    <item> is "Prop 2.14", "Def 4.7", ..., or "-" for none
    @lean <declarations>            a block of Lean code with these declarations, copied from
                                    the sources; each is preceded by its full name and file
                                    and by the `variable` lines it depends on. A name may end
                                    in !sig (statement only), !full (whole declaration) or
                                    !data (a structure instance without the proofs)
    @kind exact|encoded|stronger    the kind of correspondence of the entry, when the text of
                                    the entry does not open its Correspondence with it

and the marker %%GLANCE%% in the guide, replaced by the table of all the items. Nothing else
is changed, so every Lean line in the documents is a line of the library.

--check also reads README.md, statementsMap.md, docs\NOTES.md and the documents themselves,
and reports every name in backticks that looks like a Lean name and is not in the library,
and every reference "Prop 4.15", "Defs 2.1 and 2.2", ... that is not an item of the text of
that kind. Python 3.7 or later; no other dependency.
"""
import glob
import os
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import leansrc  # noqa: E402

ROOT = leansrc.ROOT
SPECS = HERE / "specs"
OUT = ROOT / "docs" / "statements"
TEX = ROOT / "paper" / "InfiniteSemilattices2026.tex"

ENVIRONMENTS = {'theorem': 'Thm', 'proposition': 'Prop', 'lemma': 'Lem', 'corollary': 'Cor',
                'definition': 'Def', 'example': 'Ex', 'remark': 'Rem'}
LABEL_PREFIX = {'Def': 'definition:', 'Prop': 'proposition:', 'Thm': 'theorem:',
                'Lem': 'lemma:', 'Cor': 'corollary:', 'Rem': 'remark:', 'Ex': 'example:'}
# `variable` lines that every file opens with; the guide explains them once
STANDARD_VARIABLES = ['variable {C : Type u}', 'variable {M : Type v} [SemilatticeSup M]',
                      'variable {C : Type u} {M : Type v} [SemilatticeSup M]']
PART = {'1': 'Part 1', '2': 'Part 2', '3': 'Part 3', '4': 'Part 4', '5': 'Part 5',
        '6': 'Part 6'}


# ---------------------------------------------------------------- the items of the text

def tex_items(path):
    """The numbered items of the text, in order: dict(kind, num, labels). One counter per
    section, shared by all the theorem-like environments, as in the paper."""
    tex = open(path, encoding='utf-8').read()
    src = '\n'.join(re.sub(r'(?<!\\)%.*$', '', line) for line in tex.split('\n'))
    out = []
    section = 0
    count = 0
    pattern = re.compile(r'\\(section)\*?\{|\\begin\{(' + '|'.join(ENVIRONMENTS) + r')\}')
    for m in pattern.finditer(src):
        if m.group(1):
            if src[m.start():m.start() + 9] == '\\section*':
                continue
            section += 1
            count = 0
            continue
        env = m.group(2)
        count += 1
        end = src.find('\\end{%s}' % env, m.end())
        body = src[m.end():end]
        out.append(dict(kind=ENVIRONMENTS[env], num='%d.%d' % (section, count),
                        labels=re.findall(r'\\label\{([^}]*)\}', body)))
    return out


ITEMS = tex_items(TEX)
ITEM = {'%s %s' % (it['kind'], it['num']): it for it in ITEMS}


def label_of(item):
    it = ITEM[item]
    for lab in it['labels']:
        if lab.startswith(LABEL_PREFIX[it['kind']]):
            return '`%s`' % lab
    return 'no label in the text'


# ---------------------------------------------------------------- expanding a spec

def parse_token(tok):
    tok = tok.strip()
    for suffix, mode in (('!sig', 'sig'), ('!full', 'full'), ('!data', 'data')):
        if tok.endswith(suffix):
            return tok[:-len(suffix)], mode
    return tok, 'auto'


def binder_names(variable_line):
    names = []
    for m in re.finditer(r'[\(\{\[]([^:\)\}\]]+):', variable_line):
        names += m.group(1).split()
    return names


def lean_block(tokens):
    parts = []
    shown = []
    for tok in tokens:
        name, mode = parse_token(tok)
        d = leansrc.resolve(name)
        text = leansrc.lean(d, mode)
        head = []
        for v in leansrc.variables(d):
            if v.strip() in STANDARD_VARIABLES:
                continue
            used = any(re.search(r'(?<![\w.])' + re.escape(n) + r"(?![\w'])", text)
                       for n in binder_names(v))
            if used and v not in shown:
                head.append(v)
                shown.append(v)
        parts.append('\n'.join(head + ['-- %s · %s.lean' % (d['name'], d['mod']), text]))
    return '```lean\n' + '\n\n'.join(parts) + '\n```'


def head_line(item, tokens):
    ds = [leansrc.resolve(parse_token(t)[0]) for t in tokens]
    files = []
    for d in ds:
        f = d['mod'] + '.lean'
        if f not in files:
            files.append(f)
    bits = [label_of(item)] if item != '-' else []
    bits += [', '.join('`%s`' % d['name'] for d in ds), ', '.join(files)]
    return ' · '.join(bits)


def expand(path):
    """The text of a document and its entries: dict(title, item, decls, kind)."""
    out = []
    entries = []
    cur = None
    for line in open(path, encoding='utf-8').read().split('\n'):
        if line.startswith('## '):
            cur = dict(title=line[3:].strip(), item=None, decls=[], kind=None)
            entries.append(cur)
        if line.startswith('@head '):
            item, toks = line[6:].split('|', 1)
            item = item.strip()
            toks = [t for t in toks.split(',') if t.strip()]
            if item != '-' and item not in ITEM:
                raise SystemExit('%s: "%s" is not an item of the text' % (path.name, item))
            cur['item'] = item
            cur['decls'] = [leansrc.resolve(parse_token(t)[0])['name'] for t in toks]
            out.append(head_line(item, toks))
            continue
        if line.startswith('@lean '):
            out.append(lean_block([t for t in line[6:].split(',') if t.strip()]))
            continue
        if line.startswith('@kind '):
            cur['kind'] = line[6:].strip()
            continue
        if line.startswith('@'):
            raise SystemExit('%s: unknown directive: %s' % (path.name, line))
        m = re.match(r'\*\*Correspondence\.\*\*\s*\*{1,2}(Exact|Encoded|Stronger)', line)
        if m and cur is not None and cur['kind'] is None:
            cur['kind'] = m.group(1).lower()
        out.append(line)
    return '\n'.join(out), entries


def glance_table(all_entries):
    rows = ['| item | label | Lean declarations | where | correspondence |',
            '|---|---|---|---|---|']
    seen = {}
    for name in sorted(all_entries):
        for e in all_entries[name]:
            if e['item'] and e['item'] != '-':
                seen[e['item']] = (name, e)
    order = ['%s %s' % (it['kind'], it['num']) for it in ITEMS]
    missing = [i for i in order if i not in seen]
    for i in order:
        if i not in seen:
            continue
        name, e = seen[i]
        lab = label_of(i)
        lab = '—' if lab.startswith('no label') else lab
        rows.append('| %s | %s | %s | %s | %s |'
                    % (i, lab, ', '.join('`%s`' % d for d in e['decls']), PART[name[0]],
                       e['kind'] or ''))
    return '\n'.join(rows), missing


def build_all():
    """name -> text of every document, and the items of the text that have no entry."""
    specs = sorted(glob.glob(str(SPECS / '[0-9]-*.md')),
                   key=lambda p: (os.path.basename(p)[0] == '0', p))  # the guide last
    texts = {}
    all_entries = {}
    missing = []
    for p in specs:
        p = pathlib.Path(p)
        text, entries = expand(p)
        if '%%GLANCE%%' in text:
            table, missing = glance_table(all_entries)
            text = text.replace('%%GLANCE%%', table)
        all_entries[p.name] = entries
        texts[p.name] = text.rstrip('\n') + '\n'
    return texts, all_entries, missing


# ---------------------------------------------------------------- checking the prose

KIND_WORD = {}
for _kind, _words in {'Def': 'Definition Definitions Def Defs', 'Prop': 'Proposition '
                      'Propositions Prop Props', 'Thm': 'Theorem Theorems Thm Thms',
                      'Cor': 'Corollary Corollaries Cor Cors', 'Lem': 'Lemma Lemmas Lem Lems',
                      'Rem': 'Remark Remarks Rem Rems', 'Ex': 'Example Examples Ex Exs'}.items():
    for _w in _words.split():
        KIND_WORD[_w] = _kind
REFERENCE = re.compile(
    r'\b(' + '|'.join(sorted(KIND_WORD, key=len, reverse=True)) + r')\s+'
    r'((?:\d\.\d+)(?:(?:\s*\(\w+\))?(?:,\s*|\s+and\s+|–|\s*-\s*)\d\.\d+)*)')
LEAN_NAME = re.compile(r"[A-Za-z_\u0370-\u03ff][\w.'\u2080-\u2089\u0370-\u03ff]*")
FILE_SUFFIXES = ('.lean', '.md', '.py', '.cmd', '.tex', '.zip', '.pdf', '.log', '.toml',
                 '.json', '.cff', '.yml', '.yaml')


def looks_like_lean_name(tok):
    if not LEAN_NAME.fullmatch(tok) or tok.endswith(FILE_SUFFIXES):
        return False
    if tok.startswith('_') or tok.endswith('_') or '_X_Y' in tok:
        return False        # a prefix, a suffix or a pattern of names, such as `_theory`
    if re.fullmatch(r'[^\W\d_]{1,2}_[^\W_]{1,2}', tok):
        return False        # mathematics with a subscript, such as `A_i`
    return '_' in tok or '.' in tok or re.search(r'[a-z][A-Z]', tok) is not None


def check_prose(paths):
    """Problems found in the names and item references of the given documents."""
    source = '\n'.join(open(p, encoding='utf-8').read() for p in leansrc.LIB.glob('*.lean'))
    words = set(re.findall(r"[A-Za-z_\u0370-\u03ff\u2080-\u2089][\w.'\u2080-\u2089"
                           r"\u0370-\u03ff!?]*", source))
    parts = set()
    for w in words:
        parts.update(w.split('.'))
    have = {(it['kind'], it['num']) for it in ITEMS}
    kind_of = {it['num']: it['kind'] for it in ITEMS}
    problems = []
    for path in paths:
        text = open(path, encoding='utf-8').read()
        prose = re.sub(r'```.*?```', '', text, flags=re.S)
        seen = set()
        for tok in re.findall(r'`([^`\n]+)`', prose):
            tok = tok.strip()
            if tok in seen or not looks_like_lean_name(tok):
                continue
            seen.add(tok)
            try:
                leansrc.resolve(tok)
                continue
            except KeyError:
                pass
            # a field of a structure, or a name written with its variable (`P.nu`, `φ.Uc`)
            if tok in words or all(x in parts for x in tok.split('.')):
                continue
            problems.append('%s: `%s` is not a name of the library' % (path.name, tok))
        for m in REFERENCE.finditer(prose):
            kind = KIND_WORD[m.group(1)]
            for num in re.findall(r'\d\.\d+', m.group(2)):
                if (kind, num) not in have:
                    problems.append('%s: "%s %s" is not an item of the text (%s is %s)'
                                    % (path.name, m.group(1), num, num,
                                       kind_of.get(num, 'no item')))
    return problems


# ---------------------------------------------------------------- main

def main(argv):
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    check = '--check' in argv
    texts, all_entries, missing = build_all()
    ok = True
    if missing:
        ok = False
        print('items of the text without an entry: ' + ', '.join(missing))
    kinds = {}
    for name in sorted(texts):
        for e in all_entries[name]:
            if e['item'] and e['item'] != '-':
                if not e['kind']:
                    ok = False
                    print('%s: no kind of correspondence for "%s"' % (name, e['title']))
                kinds[e['kind']] = kinds.get(e['kind'], 0) + 1
    if check:
        for name in sorted(texts):
            path = OUT / name
            old = path.read_text(encoding='utf-8').replace('\r\n', '\n') if path.exists() else None
            if old != texts[name]:
                ok = False
                print('docs/statements/%s does not agree with the sources and its spec'
                      % name)
        docs = [OUT / name for name in sorted(texts)]
        for extra in (ROOT / 'README.md', ROOT / 'statementsMap.md', ROOT / 'docs' / 'NOTES.md'):
            if extra.exists():
                docs.append(extra)
        problems = check_prose(docs)
        for p in problems:
            print(p)
        ok = ok and not problems
        print('%d documents, %d items (%s): %s'
              % (len(texts), sum(kinds.values()),
                 ', '.join('%d %s' % (kinds[k], k) for k in sorted(kinds, key=str)),
                 'in step with the sources' if ok else 'NOT in step'))
        return 0 if ok else 1
    OUT.mkdir(parents=True, exist_ok=True)
    for name in sorted(texts):
        with open(OUT / name, 'w', encoding='utf-8', newline='') as f:
            f.write(texts[name])
        print('wrote docs/statements/%s (%d entries)' % (name, len(all_entries[name])))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
