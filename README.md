# IASLean — a Lean 4 formalization of *Infinite Atomized Semilattices*

IASLean is a machine-checked formalization, in Lean 4 with Mathlib, of Sections 2, 3 and 4
of *Infinite Atomized Semilattices* (F. Martin-Maroto, A. Ricciardo, D. Méndez,
G. G. de Polavieja). The reference text is the one included as
`paper/InfiniteSemilattices2026.tex`: every number and every `\label` quoted in the sources
and in the documents is that file's. The paper to read is next to it,
`paper/InfiniteSemilattices2026.pdf`. IASLean is the successor of FASLean, the formalization
of the finite case (*Finite Atomized Semilattices*, arXiv:2102.08050).

<!-- release-info:begin -->
**Version 4.0.0** (2026-12-27). It formalizes the text posted as
[arXiv:2311.01389v4](https://arxiv.org/abs/2311.01389v4); the paper and its source are in `paper/`.
DOI of this version: [10.5281/zenodo.25688858](https://doi.org/10.5281/zenodo.25688858).
DOI of all versions, the one the paper cites: [10.5281/zenodo.25534448](https://doi.org/10.5281/zenodo.25534448).
Repository: <https://github.com/antonioricciardo/IASLean>.
<!-- release-info:end -->

> **Where to start.**
> [`IASLean-statements.pdf`](IASLean-statements.pdf) is the document to open first. For each
> of the 87 numbered items of §2–§4 it gives the statement of the text, the Lean statement,
> a reading of the Lean statement in words, and a note on how the two correspond. It can be
> checked against the paper, [`paper/InfiniteSemilattices2026.pdf`](paper/InfiniteSemilattices2026.pdf),
> without reading a proof.

**Status.** Each of the 87 numbered items of §2–§4 is stated in the library under its
number, in the form the text gives it, and proved:

- §2 (22 items): Definitions 2.1–2.10, 2.15, 2.16; Remarks 2.11, 2.12; Propositions 2.13,
  2.14, 2.17–2.21; Theorem 2.22.
- §3 (27 items): Definitions 3.1, 3.2, 3.5, 3.7, 3.8, 3.10, 3.12, 3.16, 3.17, 3.22, 3.23;
  Lemmas 3.18, 3.24, 3.25; Propositions 3.3, 3.6, 3.9, 3.11, 3.20; Theorems 3.13, 3.19,
  3.26; Corollaries 3.4, 3.14, 3.15, 3.21, 3.27.
- §4 (38 items): Definitions 4.2, 4.7, 4.14, 4.20, 4.30; Remark 4.32; Lemma 4.8;
  Propositions 4.1, 4.5, 4.9, 4.11, 4.12, 4.15, 4.18, 4.19, 4.21, 4.25, 4.26, 4.29,
  4.33–4.35, 4.37; Theorems 4.3, 4.6, 4.22, 4.31; Corollaries 4.10, 4.16, 4.17, 4.23, 4.27,
  4.28, 4.38; Examples 4.4, 4.13, 4.24, 4.36.

The library also states and proves the claims that the text makes outside its numbered
items and that the items rely on: the remarks on the ascending chain `c₀ < c₁ < ⋯ < c_∞` in
§2 and §3, the congruence `θ_R` and the homomorphism `h_R` before Theorem 3.26, and the
remarks after Propositions 4.5, 4.12 and 4.29 and after Corollaries 3.27 and 4.28. For
Remark 4.32 it proves the two theorems of Birkhoff and Frink that the remark cites, which
Mathlib does not have.

The library has 37 modules and contains no `sorry`. The axiom audit asks Lean for the axioms
of every declaration of the library and finds `propext`, `Classical.choice` and `Quot.sound`
only (`audit.log`). `docs/statements/` sets every Lean statement beside the statement of the
text, so that the two can be compared without reading a proof; that comparison was made
entry by entry by Antonio Ricciardo in December 2026. `docs/NOTES.md` summarizes where the
library and the text differ.

## Layout

```
InfiniteAtomizedSemilattices/       the library, one module per IAS*.lean file
InfiniteAtomizedSemilattices.lean   root module, importing every module of the library
paper/                              the paper (PDF) and its LaTeX source, the reference
                                    text (see paper/README.md)
IASLean-statements.pdf              the statements compared with the text, in one file
statementsMap.md                    which file holds each numbered item of the text
docs/statements/                    the same comparison, one document per part (see below)
docs/NOTES.md                       where the library and the text differ
scripts/                            build_all.py and build_all.cmd (full regression),
                                    AxiomAudit.lean, scan_sorries.py, and the programs
                                    that generate and check the documents (see Building)
build.log, audit.log                output of the last full regression
Challenge.lean, Solution.lean, comparator.json, formalization.yaml, palomar_spec.json
                                    the statement file, its solution and the metadata for
                                    the Palomar registry (see The Palomar registry)
lakefile.toml, lake-manifest.json, lean-toolchain   Lean 4 v4.37.1 and Mathlib, pinned
CITATION.cff, LICENSE
```

## How to read it

An item `X.Y` of the text is a declaration named `prop_X_Y`, `thm_X_Y`, `cor_X_Y`,
`lem_X_Y` or `rem_X_Y`, with `_k` for its k-th part. Its documentation opens with the number
and, when the text gives one, the `\label`, so a search for `label{proposition:spawned}`
finds Proposition 2.21. Definitions are Lean definitions or structures, documented the same
way. `statementsMap.md` lists the declarations of every item.

**Two settings.** A semilattice `M` over the constants `C` with terms `T` (Definition 2.6)
is `P : Presentation C M`, and "`A` atomizes `M`" (Definition 2.10) is `Atomizes P A`. Many
statements depend on `M` only through its terms and the atoms of an atomization; these also
have a *carrier-free* form, about a set of terms `T : TermSet C` and a set of atoms
`A : Set (Atom C)`, in which the theory of `M` is `posTh T A` and `Ω(M)` is `Omega T A`.
Proposition 2.21 connects the two: a set of atoms `A` spawns a semilattice `M_A`, which it
atomizes when the upper constant segments of its atoms cover `C`. When an item has both
forms, the carrier-free one has the suffix `_theory`.

**Section 2.** `IASBasic` (terms, `F_{C;T}(∅)`), `IASAtoms` and `IASDuples` (atoms, duples),
`IASTheories` (the carrier-free theories and `Ω`), `IASPresentation` (Definitions 2.6 and
2.10, the latter also with its six axioms spelled out), `IASAxiomLemmas` (Remark 2.12,
Propositions 2.13 and 2.14), `IASCompatibleAtoms` (Propositions 2.17–2.20),
`IASTermsMonotone` (the dependence on the set of terms), `IASInterpHom`
(interpretation-preserving homomorphisms and completions), `IASSpawned` (Proposition 2.21),
`IASSubdirect` (Theorem 2.22).

**Section 3.** `IASAtomJoin` (the join of atoms), `IASFreedom` (freer or as free,
discriminants), `IASFullCrossing` and `IASCrossingSets` (full crossing, of one duple and of
a set of duples, carrier-free), `IASSupCongruence` (congruences and quotients of
join-semilattices), `IASCongruences` (`θ_R` and `h_R`), `IASAlignment` (`T`-aligned
congruences, Lemmas 3.24 and 3.25, Theorem 3.26, Corollary 3.27).

**Section 4.** `IASPinningTerms`, `IASRedundancy`, `IASRemovability` and `IASPinned`
(pinning terms; redundant and weakly redundant atoms; Theorems 4.3 and 4.6),
`IASAtomCardinality` (finite and cofinite atoms), `IASCompletions` and
`IASFreestCompletion` (completions and the freest completion, Theorem 4.22),
`IASChainCondition` and `IASLimitAtoms` (ascending chains of terms, limit atoms,
Theorem 4.31), `IASClassification` (Propositions 4.12, 4.34, 4.35, 4.37, Corollary 4.38).

**Examples.** `IASExampleChain` and `IASExampleInfiniteChain` (the ascending chain of §2–§3
and Example 4.4), `IASExampleEveryRedundant` (Example 4.13), `IASExamplesCompletionChain`
(Examples 4.24 and 4.36).

**Remark 4.32.** `IASBirkhoffFrink` and `IASBirkhoffFrinkAtoms` state the remark: the
closed sets of constants, and the atoms read through them. `IASMathlibCompletelyIrreducible`
and `IASMathlibFinitaryClosure` import Mathlib only and prove the general theorems: in an
algebraic lattice every element is a meet of completely meet-irreducible elements, and the
closed sets of a closure operator of finite character form an algebraic lattice.
`IASBirkhoffFrinkLattice` applies them and obtains Theorem 4.31 a second time, as the remark
says.

### Documents

`docs/statements/` compares the Lean statements with the text. `0-guide.md` explains how an
entry is laid out and how to read a Lean statement, gives a dictionary between the notation
of the text and Lean's, collects the conventions of the encoding, and ends with a table of
the 87 items. Parts 1 to 5 have one entry per item: the statement of the text, the Lean
statement, its reading in words, and how the two correspond. Part 6 lists the general
lattice theory behind Remark 4.32. The Lean statements in these documents are copied from
the sources by a program (`scripts/statements/build.py`). `IASLean-statements.pdf`, at the
root, is the same text in one file. `statementsMap.md`, also at the root, is the short
version: item, file, declarations.

Where the formalization encodes a statement of the text differently, leaves out a
hypothesis that the proof in the text does not use, or proves a little more, the entry of
that item says so. `docs/NOTES.md` collects these differences, says what the library has
that the text has not and the other way round, and suggests an order in which to check the
correspondence.

## Building

With Lean 4 and Mathlib installed through `elan`:

```
lake exe cache get              # the compiled Mathlib
lake build                      # the whole library
python scripts/build_all.py     # module by module, then the sorry scan and the axiom audit
```

On Windows, `scripts\build_all.cmd` runs the last line. A single module is built with
`lake build InfiniteAtomizedSemilattices.IASSpawned`. `build_all.py` writes `build.log` and
`audit.log`; the latter has one line per audited declaration and ends with a sweep over
every constant of the library.

The documents are checked against the sources with plain Python, without Lean:

```
python scripts/gen_axiom_audit.py --check    # AxiomAudit.lean lists every declaration
python scripts/statements/build.py --check   # the Lean blocks of docs/statements/ are those
                                             # of the sources; names and numbers exist
```

Without `--check` the two programs write the files again. `scripts/statements/make_pdf.py`
makes the PDF (it needs the Python packages `markdown` and `playwright` and a Chromium-based
browser). `scripts/stamp_release.py` and `scripts/make_release.py` are for the maintainer:
they write the release data into the files and build the archive of a release.

## The Palomar registry

[Palomar](https://palomar-registry.org/) is a registry of Lean proofs. An entry consists of
a *Challenge*, a short file that imports only Mathlib and states the results, and a
*Solution* that proves them; `lake comparator` checks that the Solution proves the
statements of the Challenge, with the same definitions and no axiom other than `propext`,
`Quot.sound` and `Classical.choice`.

`Challenge.lean` states the principal results of the paper, listed at its top, with every
definition they depend on. It is written by a program, `scripts/palomar/gen_challenge.py`,
from the sources of the library: each definition is the definition of the library, copied
with its documentation, and each theorem is a theorem of the library with its proof replaced
by `sorry`. So the statements to audit there are those of `IASLean-statements.pdf`.
`Solution.lean` imports the library, where the same names carry the proofs.
`comparator.json` names the theorems compared, and `palomar_spec.json` is the list from
which the Challenge is generated. `formalization.yaml` is the metadata the registry asks
for: sources, authorship, how the formalization was produced and reviewed, and where it
differs in form from the text.

```
python scripts/palomar/precheck.py              # the registry's source rules, without Lean
python scripts/palomar/gen_challenge.py --check # the three files agree with the sources
python scripts/palomar/run_comparator.py        # lake comparator (Linux, with bubblewrap)
```

`lake comparator` runs its builds in a sandbox that exists on Linux only; the workflow in
`.github/workflows/ci.yml` runs it on every push. For the comparison to succeed, the
definitions have to be elaborated in the library exactly as in the Challenge, which is why
`IASBasic` imports every Mathlib module the library uses.
`.github/workflows/palomar-preflight.yml` also runs Palomar's own verification, at a fixed
commit of its verifier, as a preflight: it registers nothing.

### The registered statements in context

The results are those of the paper, a preprint on arXiv; nothing is claimed here beyond what
the paper states. Their subject is the representation of semilattices, within universal
algebra and lattice theory (MSC 06A12, 08B26, 08B20).

An atomization describes a semilattice generated by a set of constants through a set of
atoms, each determined by the set of constants above it, so that the order of the
semilattice can be computed with operations on sets. By Theorem 2.22 of the paper,
atomizations correspond to decompositions of the semilattice into subdirect products of
two-element semilattices whose factor maps preserve the joins named by the terms. The finite
case is Theorem 37 of *Finite Atomized Semilattices* (arXiv:2102.08050), where the theory
was introduced for Algebraic Machine Learning (arXiv:1803.05252). The paper extends it to
arbitrary semilattices, in which an element may be the join of infinitely many constants.
The registered statements are its principal results:

- **Theorem 3.13**: the full crossing of a duple, an operation on sets of atoms, gives the
  freest semilattice that satisfies one more inequality. By Theorem 3.26 of the paper, which
  is in the library but not among the registered statements, this is the quotient by a
  principal congruence; its counterpart in the lattice of congruences of a semilattice is
  the subject of *The pairwise distributive law of semilattice congruences* (Algebra
  Universalis 87, 2026).
- **Theorem 3.19**: every semilattice over a set of constants has an atomization.
- **Theorems 4.3 and 4.6, Corollary 4.10**: when an atom can be both removed from and added
  to an atomization, and which atoms belong to every atomization.
- **Theorem 4.22**: every semilattice has a freest completion, atomized by all the atoms
  compatible with the semilattice.
- **Theorem 4.31 and Proposition 4.33**: in a finitely generated semilattice every redundant
  atom is a union of non-redundant atoms, and the non-redundant atoms atomize the
  semilattice. Remark 4.32 of the paper shows that Theorem 4.31 also follows from the
  theorem of Birkhoff and Frink that every element of an algebraic lattice is a meet of
  completely meet-irreducible elements (Trans. Amer. Math. Soc. 64, 1948). The library
  proves the theorem by the argument of the paper, and proves the remark as well.

The statement registered for Definition 2.10 is not a result of the paper. It is the
equivalence between the form of the definition that the library uses and the six axioms as
the paper writes them, registered so that the definition can be audited.

FASLean, the formalization of the finite theory by the same author, has not been published,
and IASLean does not depend on it. `formalization.yaml` records how IASLean was produced,
with what use of a language model, and how it was reviewed.

## Citing

<!-- citation:begin -->
To cite this version of the library:

> A. Ricciardo, *IASLean: a Lean 4 formalization of "Infinite Atomized Semilattices"*, version 4.0.0, 2026. https://doi.org/10.5281/zenodo.25688858

```bibtex
@software{IASLean,
  author  = {Ricciardo, Antonio},
  title   = {{IASLean}: a {Lean} 4 formalization of ``{Infinite} {Atomized} {Semilattices}''},
  version = {4.0.0},
  year    = {2026},
  doi     = {10.5281/zenodo.25688858},
  url     = {https://doi.org/10.5281/zenodo.25688858}
}
```

To cite the library without a version, use the DOI of all versions,
<https://doi.org/10.5281/zenodo.25534448>, which leads to the latest one.

The paper: F. Martin-Maroto, A. Ricciardo, D. Méndez, G. G. de Polavieja,
*Infinite Atomized Semilattices*, arXiv:2311.01389v4.
<!-- citation:end -->

## Authors and licence

Formalization by Antonio Ricciardo (Algebraic AI) — mathematics, review and compilation —
with Claude (Anthropic) as Lean/Mathlib engineering assistant.

<!-- licence:begin -->
Copyright (c) 2026 Algebraic AI. The Lean sources, the scripts and the documents are licensed under the
Apache License 2.0 (see `LICENSE`). The files in `paper/` are the paper, arXiv:2311.01389v4, and its
source: they belong to its authors, who distribute them under CC BY-NC-SA 4.0, and they are not
covered by the Apache licence (see `paper/README.md`).
<!-- licence:end -->
