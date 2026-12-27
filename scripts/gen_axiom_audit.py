#!/usr/bin/env python3
r"""Write scripts/AxiomAudit.lean from the sources of the library.

    python scripts\gen_axiom_audit.py            write the file
    python scripts\gen_axiom_audit.py --check    only say whether the file on disk is current

The audit has one `#print axioms` for every declaration of the library that can be named (all
but the private ones), module by module in the order of the root module, followed by a sweep
in Lean over every constant of the library. Run it again after adding, removing or renaming a
declaration; scripts\build_all.py then runs the audit and checks its output.
Python 3.7 or later.
"""
import sys

import leansrc

OUT = leansrc.ROOT / "scripts" / "AxiomAudit.lean"

HEADER = '''/-! # Axiom audit

Part 1 is one `#print axioms` for every declaration of the library, module by module in the
order of the root module, and in each module in the order of the file: {n} declarations in
{m} modules. The expected output line for each is

    '<name>' depends on axioms: [propext, Classical.choice, Quot.sound]

or a line with a subset of these three, or `'<name>' does not depend on any axioms`. What
must never appear is `sorryAx`, or any axiom other than these three. The {p} private lemmas of
the library cannot be named here; they are covered by Part 2.

Part 2 is a sweep over every constant declared in a module of the library, the private and
the automatically generated ones included: it collects the axioms of each (`collectAxioms`,
the function behind `#print axioms`), prints one summary line, and fails if any constant
depends on an axiom other than the three above.

Run from the package root once the library is built:
    lake env lean scripts/AxiomAudit.lean
`scripts/build_all.py` runs it last and checks the output.
-/

/-! ## Part 1: every declaration, by module -/
'''

SWEEP = '''
/-! ## Part 2: the sweep over every constant of the library -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut used : List Name := []
  let mut bad : List (Name × List Name) := []
  for n in env.constants.fold (fun acc n _ => n :: acc) ([] : List Name) do
    if let some idx := env.getModuleIdxFor? n then
      if (mods[idx.toNat]!).getRoot == `InfiniteAtomizedSemilattices then
        count := count + 1
        let axs ← collectAxioms n
        for a in axs do
          if !used.contains a then used := a :: used
        let extra := axs.toList.filter fun a => !allowed.contains a
        if !extra.isEmpty then bad := (n, extra) :: bad
  let usedSorted := (used.map toString).mergeSort
  if bad.isEmpty then
    IO.println s!"Sweep: {count} constants of the library; axioms used: {usedSorted}. OK"
  else
    throwError "Sweep FAILED: {bad}"
'''


def module_title(mod):
    """What the file says it is about: the sentence after the dash on its second line."""
    L = open(leansrc.LIB / (mod + '.lean'), encoding='utf-8').read().split('\n')
    start = 1
    # skip a copyright block, if the file opens with one
    if len(L) > 1 and L[1].startswith('Copyright'):
        k = 1
        while k < len(L) and L[k].strip() != '-/':
            k += 1
        start = k + 2
    s = L[start]
    k = start + 1
    while L[k].strip() and not s.rstrip().endswith('.') and k < start + 4:
        s += ' ' + L[k].strip()
        k += 1
    if '—' in s:
        s = s.split('—', 1)[1].strip()
    return s.rstrip('.')


def comment_line(mod):
    line = '-- %s: %s' % (mod, module_title(mod))
    if len(line) <= 100:
        return line
    lines = []
    cur = ''
    for w in line.split(' '):
        if len(cur) + len(w) + 1 > 100:
            lines.append(cur)
            cur = '--   ' + w
        else:
            cur = (cur + ' ' + w) if cur else w
    lines.append(cur)
    return '\n'.join(lines)


def text():
    ds = leansrc.collect()
    mods = leansrc.modules_in_root_order()
    by_mod = {}
    for d in ds:
        by_mod.setdefault(d['mod'], []).append(d)
    if set(by_mod) != set(mods):
        raise SystemExit('the root module and the library folder disagree: %s'
                         % sorted(set(by_mod) ^ set(mods)))
    public = sum(1 for d in ds if not d['private'])
    private = sum(1 for d in ds if d['private'])
    out = ['module\n\n']
    out += ['import all InfiniteAtomizedSemilattices.%s\n' % m for m in mods]
    out.append(HEADER.format(n=public, m=len(mods), p=private))
    for m in mods:
        out.append('\n' + comment_line(m) + '\n')
        for d in sorted(by_mod[m], key=lambda d: d['line']):
            if not d['private']:
                out.append('#print axioms %s\n' % d['name'])
    out.append(SWEEP)
    return ''.join(out), public, len(mods), private


def main(argv):
    new, public, nmods, private = text()
    if '--check' in argv:
        old = OUT.read_text(encoding='utf-8').replace('\r\n', '\n') if OUT.exists() else ''
        if old == new:
            print('AxiomAudit.lean is current: %d declarations, %d modules' % (public, nmods))
            return 0
        print('AxiomAudit.lean is NOT current: run python scripts/gen_axiom_audit.py')
        return 1
    with open(OUT, 'w', encoding='utf-8', newline='') as f:
        f.write(new)
    print('wrote scripts/AxiomAudit.lean: %d declarations, %d modules, %d private'
          % (public, nmods, private))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
