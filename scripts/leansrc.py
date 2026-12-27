#!/usr/bin/env python3
"""The declarations of the library, read from the Lean sources.

Shared by scripts/gen_axiom_audit.py and scripts/statements/build.py. Nothing here runs Lean:
the files of InfiniteAtomizedSemilattices/ are read as text.

    collect()            every declaration: dict(mod, name, kind, line, private)
    resolve(token)       the declaration a name refers to: the full name, or a unique ending
                         of it at a dot ("prop_2_14_5" for "Atomizes.prop_2_14_5")
    lean(decl, mode)     the text of a declaration, copied from its file without docstring
                         and attributes. mode "auto": a theorem up to its top-level `:=`
                         (the statement), a definition or structure whole; "sig": statement
                         only; "full": whole; "data": a structure instance with the proofs
                         of its fields replaced by `…`
    variables(decl)      the `variable` lines in scope at a declaration

The parsing relies on the layout the library keeps: a declaration starts in column 0, its
continuation lines are indented, and `namespace X` / `end X` are on lines of their own.
Python 3.7 or later.
"""
import os
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIB_NAME = "InfiniteAtomizedSemilattices"
LIB = ROOT / LIB_NAME
ROOT_MODULE = ROOT / (LIB_NAME + ".lean")

DECL_HEAD = re.compile(
    r'^(?P<attr>(?:@\[[^\]]*\]\s*)*)'
    r'(?P<mods>(?:private\s+|protected\s+|noncomputable\s+|scoped\s+)*)'
    r'(?P<kind>theorem|lemma|def|abbrev|structure|instance|inductive|class)\s+'
    r'(?P<name>[^\s(:{\[]+)?')
DECL_LINE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?((?:private\s+|noncomputable\s+|protected\s+)*)"
    r"(theorem|lemma|def|abbrev|structure|instance|inductive|class)\b")


def modules_in_root_order():
    """Module names in the order of the imports of the root module."""
    names = []
    for line in ROOT_MODULE.read_text(encoding="utf-8").splitlines():
        m = re.match(r"\s*(?:public\s+)?import\s+" + LIB_NAME + r"\.(\w+)\s*$", line)
        if m:
            names.append(m.group(1))
    return names


def _strip_comments(line, depth):
    """The code part of a line and the new nesting depth of `/- -/` comments."""
    out = []
    i = 0
    while i < len(line):
        if depth > 0:
            j = line.find('-/', i)
            k = line.find('/-', i)
            if k != -1 and (j == -1 or k < j):
                depth += 1
                i = k + 2
                continue
            if j == -1:
                return ''.join(out), depth
            depth -= 1
            i = j + 2
            continue
        if line.startswith('--', i):
            return ''.join(out), depth
        if line.startswith('/-', i):
            depth += 1
            i += 2
            continue
        out.append(line[i])
        i += 1
    return ''.join(out), depth


def _declarations_of_file(path):
    """The declarations of one file, in order: dict(kind, name, line, private)."""
    lines = open(path, encoding='utf-8').read().split('\n')
    namespaces = []
    depth = 0
    out = []
    i = 0
    while i < len(lines):
        raw = lines[i]
        s = raw.strip()
        if depth == 0 and s.startswith('/--'):
            while not lines[i].rstrip().endswith('-/'):
                i += 1
            i += 1
            continue
        code, depth2 = _strip_comments(raw, depth)
        if depth > 0 or (code.strip() == '' and s.startswith(('/-', '--'))):
            depth = depth2
            i += 1
            continue
        depth = depth2
        m = re.match(r'^namespace\s+(\S+)', raw)
        if m:
            namespaces.append(m.group(1))
            i += 1
            continue
        m = re.match(r'^end\s+(\S+)\s*$', raw)
        if m and namespaces and namespaces[-1] == m.group(1):
            namespaces.pop()
            i += 1
            continue
        m = DECL_HEAD.match(raw)
        if m and m.group('name') and not raw.startswith((' ', '\t')):
            name = m.group('name')
            start = i
            j = i + 1
            while j < len(lines):
                t = lines[j]
                if t == '' or (not t.startswith((' ', '\t')) and not t.startswith('--')):
                    if t == '':
                        k = j + 1
                        while k < len(lines) and lines[k] == '':
                            k += 1
                        if (k < len(lines) and lines[k].startswith((' ', '\t'))
                                and not lines[k].lstrip().startswith('--')):
                            j = k
                            continue
                    break
                j += 1
            full = name if name.startswith('_root_.') else '.'.join(namespaces + [name])
            full = full.replace('_root_.', '')
            out.append(dict(kind=m.group('kind'), name=full, line=start + 1,
                            private=m.group('mods').strip().startswith('private')))
            i = j
            continue
        i += 1
    return out


_all = None
_index = None
_lines = {}


def collect():
    """Every declaration of the library, files in alphabetical order, each in file order."""
    global _all
    if _all is None:
        _all = []
        for f in sorted(os.listdir(LIB)):
            if not f.endswith('.lean'):
                continue
            for d in _declarations_of_file(LIB / f):
                d['mod'] = f[:-5]
                _all.append(d)
    return _all


def index():
    """name -> list of declarations with that full name."""
    global _index
    if _index is None:
        _index = {}
        for d in collect():
            _index.setdefault(d['name'], []).append(d)
    return _index


def resolve(token):
    """The declaration `token` names; KeyError if there is none, or more than one."""
    ix = index()
    cands = []
    if token in ix:
        cands = ix[token]
    else:
        for name, ds in ix.items():
            if name.endswith('.' + token):
                cands += ds
    if not cands:
        raise KeyError('no declaration ' + token)
    names = sorted({d['name'] for d in cands})
    if len(names) > 1:
        raise KeyError('ambiguous %s: %s' % (token, names))
    if len(cands) > 1:
        raise KeyError('declared twice ' + token)
    return cands[0]


def _file_lines(mod):
    if mod not in _lines:
        _lines[mod] = open(LIB / (mod + '.lean'), encoding='utf-8').read().split('\n')
    return _lines[mod]


_STOPS = ('/--', '/-!', 'end ', 'namespace ', 'section', 'variable', 'open ', 'universe',
          '@[', 'attribute', '-- ', '#')


def _end(L, i):
    """Index after the last line of the declaration that starts at L[i]."""
    j = i + 1
    while j < len(L):
        if L[j].startswith(_STOPS) or DECL_LINE.match(L[j]):
            break
        j += 1
    while j > i + 1 and L[j - 1].strip() == '':
        j -= 1
    return j


def _statement_end(text):
    """Position of the top-level `:=` (or of a top-level ` where`) in a declaration."""
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if text.startswith('--', i):
            k = text.find('\n', i)
            i = n if k < 0 else k
            continue
        if ch in '([{⟨':
            depth += 1
        elif ch in ')]}⟩':
            depth -= 1
        elif depth == 0 and text.startswith(':=', i):
            return i
        elif depth == 0 and re.match(r'\swhere\s*(\n|$)', text[i:i + 8]):
            return i
        i += 1
    return n


def _data(text):
    """A `where` structure instance with the proofs of its fields replaced by `…`."""
    L = text.split('\n')
    out = []
    i = 0
    while i < len(L):
        line = L[i]
        m = re.match(r"^(  )([A-Za-z_][\w\']*)([^:=]*?)\s*:=\s*(.*)$", line)
        if m and out and any(x.rstrip().endswith('where') for x in out[:i + 1]):
            j = i + 1
            while j < len(L) and (L[j].startswith('   ') or L[j].strip() == ''):
                j += 1
            rhs = m.group(4)
            if rhs.startswith('by') or j > i + 1 or rhs == '':
                out.append('  %s%s := …' % (m.group(2), m.group(3)))
            else:
                out.append(line)
            i = j
            continue
        out.append(line)
        i += 1
    return '\n'.join(out)


def lean(decl, mode='auto'):
    """The text of a declaration, verbatim from its file (see the module docstring)."""
    d = resolve(decl) if isinstance(decl, str) else decl
    L = _file_lines(d['mod'])
    i = d['line'] - 1
    assert DECL_LINE.match(L[i]), (d['name'], L[i])
    text = '\n'.join(L[i:_end(L, i)])
    text = re.sub(r'^@\[[^\]]*\]\s*', '', text)
    if mode == 'sig' or (mode == 'auto' and d['kind'] in ('theorem', 'lemma')):
        text = text[:_statement_end(text)].rstrip()
    elif mode == 'data':
        text = _data(text)
    return text


def variables(decl):
    """The `variable` lines in scope at a declaration, outermost first."""
    d = resolve(decl) if isinstance(decl, str) else decl
    L = _file_lines(d['mod'])
    stack = [[]]
    in_comment = False
    for line in L[:d['line'] - 1]:
        s = line.strip()
        if in_comment:
            if '-/' in line:
                in_comment = False
            continue
        if s.startswith('/-') and '-/' not in s:
            in_comment = True
            continue
        if re.match(r'(section|namespace)\b', line):
            stack.append([])
        elif re.match(r'end\b', line) and len(stack) > 1:
            stack.pop()
        elif line.startswith('variable'):
            stack[-1].append(line)
        elif (stack[-1] and line.startswith('    ')
              and L[L.index(line) - 1].startswith('variable')):
            stack[-1][-1] += '\n' + line
    return [v for frame in stack for v in frame]


if __name__ == '__main__':
    if hasattr(sys.stdout, 'reconfigure'):
        sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    if len(sys.argv) == 1:
        ds = collect()
        print('%d declarations in %d modules (%d private)'
              % (len(ds), len({d['mod'] for d in ds}), sum(1 for d in ds if d['private'])))
    for tok in sys.argv[1:]:
        try:
            d = resolve(tok)
            print('-- %s (%s) %s.lean:%d' % (d['name'], d['kind'], d['mod'], d['line']))
            for v in variables(d):
                print(v)
            print(lean(d))
            print()
        except KeyError as e:
            print('!!', e)
