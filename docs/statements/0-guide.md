# *Infinite Atomized Semilattices* in Lean: the statements, compared with the text

The Lean library `InfiniteAtomizedSemilattices` formalizes Sections 2, 3 and 4 of *Infinite
Atomized Semilattices* (F. Martin-Maroto, A. Ricciardo, D. Méndez, G. G. de Polavieja). The
reference text is `paper/InfiniteSemilattices2026.tex`; every number and `\label` below is
that file's.

A proof assistant checks proofs. It certifies that each Lean statement follows from the
axioms of Lean; it cannot certify that the Lean statement says what the paper says. That
comparison has to be made by a person, and this document lays it out so that anyone can
make it. For every numbered definition, lemma, proposition, theorem, corollary, remark and
example of §2–§4 it gives the paper's statement, the Lean statement, a reading of the Lean
statement in words, and an account of how the two correspond.

**The Lean statements are copied by a program.** Every block of Lean code in Parts 1 to 6
is extracted from the sources of the library when the document is built, so it is the
statement that Lean has checked, character for character. The program is
`scripts/statements/build.py`; it builds these documents from the files in
`scripts/statements/specs/`, and with `--check` it confirms that the documents on disk agree
with the sources. What is written by hand, and what a reader should check, is the rest: the
quotation of the paper, the reading, and the correspondence.

**Kinds of correspondence.** Most statements are *exact*: the Lean statement reads back as
the paper's sentence. Some are *encoded*: the same content under a change of representation,
which the entry describes and §4 below collects. One is *stronger*, and two more are
stronger in one of their parts: the Lean statement has fewer hypotheses or a larger scope,
and implies the paper's. No Lean statement is weaker
than the statement of the paper it formalizes.

**Machine checks.** Three checks are run by `scripts/build_all.py` and complement this
document. The library compiles. It contains no `sorry`, that is, no proof is left open. And
`scripts/AxiomAudit.lean` asks Lean for the axioms behind every declaration of the library:
they are `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of classical
mathematics in Lean, and nothing else.

**Contents.** Part 1, the definitions of §2. Part 2, the results of §2. Part 3, Section 3.
Part 4, Section 4. Part 5, the examples. Part 6, the lattice theory behind Remark 4.32. The
table in §5 of this guide lists every item with its Lean declarations and the kind of
correspondence. `statementsMap.md`, at the root of the package, is the short version: item,
file, declarations. `docs/NOTES.md` summarizes where the library and the text differ.

Prepared with the formalization (Lean and Mathlib engineering: Claude, Anthropic) and compared
entry by entry with the text by Antonio Ricciardo, December 2026.

---

## 1. How an entry is laid out

Under the title, one line gives the `\label` of the item in the text (25 of the 87 items
have none), the names of its main Lean declarations, and the files that contain them. Then:

- **Paper.** The statement, quoted from the text in plain notation: `ν_M(t)`, `Uᶜ(φ)`,
  `φ :< U`, `▽` for the join of atoms, `⊙` for the join of the semilattice, `□_r M` for the
  full crossing.
- **Lean.** The declarations, copied from the sources. For a theorem this is the statement;
  the proof is not shown, since Lean has checked it. For a definition the body is shown,
  because the body is what the definition says; where the body contains proofs, they are
  replaced by `…`. Each declaration is preceded by a line `-- full name · file`, and by the
  `variable` lines of its file that it depends on.
- **Reading.** The Lean statement read back in words.
- **Correspondence.** *Exact*, *encoded* or *stronger*, as above, with what changed.
- **Instance.** For some definitions, an object that satisfies them.
- **Proof.** Whether the Lean proof is the paper's argument, and what it uses. The proofs
  of the library follow the paper's; where a step is carried out differently the entry says
  so.

A declaration named `prop_2_14_1` is Proposition 2.14 (1); `thm_`, `cor_`, `lem_`, `rem_`
likewise. A name ending in `_theory` is the carrier-free form of the item (§4.1). Other
names are definitions, auxiliary lemmas, or further forms of a result. A name written
`Presentation.prop_2_14_1` or `Atomizes.prop_2_14_2` is the same thing with its full path.

---

## 2. How to read a Lean statement

```lean
variable {P : Presentation C M} {A : Set (Atom C)}
theorem prop_2_14_5 (h : Atomizes P A) (a b : M) :
    a ≤ b ↔ P.La A a ⊆ P.La A b
```

This says: for all `a`, `b` in `M`, if `A` atomizes `M` (the hypothesis, named `h`), then
`a ≤ b` if and only if `L^a_M(a) ⊆ L^a_M(b)`. What stands in parentheses before the last
colon is a variable or a hypothesis; what follows the colon is the conclusion.

- `(x : X)` introduces a variable `x` of type `X`. When `X` is a statement, `x` is a
  hypothesis: `(h : Atomizes P A)` assumes that `A` atomizes `M`.
- `{x : X}` is the same, except that Lean works `x` out from the context. `[Nonempty C]` and
  `[SemilatticeSup M]` are standing assumptions on a type: `C` is non-empty, `M` is a
  join-semilattice.
- A `variable` line fixes variables for the statements that follow it in a file; the entries
  show the lines a statement depends on. Throughout, `C` is the type of constants and `M`,
  `N` are join-semilattices: the lines `variable {C : Type u}` and
  `variable {M : Type v} [SemilatticeSup M]` are not repeated.
- `C : Type u` reads "`C` is a type", that is, a set; `u`, `v`, `w` are universe levels,
  which let `C`, `M`, `N` be of unrelated sizes. They matter in one definition only (the
  freest completion, §4.11).
- `Set C` is the type of subsets of `C`. `x ∈ S`, `S ⊆ T`, `S ⊂ T` (strict), `S ∪ T`,
  `S ∩ T`, `S \ T`, `Sᶜ` (complement), `∅`, `Set.univ` (all of `C`), `{x | p x}`,
  `insert a S` (`S ∪ {a}`), `f '' S` (image of `S`), `Set.range f`, `⋃ i, S i`, `⋂₀ K`
  (intersection of the family `K`), `⋃₀ K` (its union), `S.Nonempty`, `S.Finite`,
  `S.Infinite`.
- `∀`, `∃`, `∃!` (exactly one), `∧` (and), `∨` (or), `¬` (not), `→` (implies), `↔` (if and
  only if). `∃ x ∈ S, p x` is "some `x` in `S` satisfies `p`".
- `P.nu t` is the function `nu` of `P` applied to `t`; likewise `φ.Uc`, `t.constants`,
  `P.Omega`. The dot selects a component or a function attached to the object on its left.
- `⟨a, b⟩` builds an object from its components: `⟨X, h⟩` is the term with set of constants
  `X`, where `h` is the proof that `X` is a term.
- `{x : X // p x}` is the type of the `x` in `X` that satisfy `p`; `↥S` is a set regarded
  as a type.
- `structure … where` introduces an object made of the listed fields. When the structure is
  a statement (`: Prop`), it is the conjunction of its fields.
- `def` introduces a definition, `abbrev` an abbreviation. `noncomputable` has no
  mathematical significance.
- `⊔` is the join of a semilattice, the paper's `⊙`, and, on atoms, the paper's `▽`.
  `IsLUB S x` says that `x` is the least upper bound of the set `S`; `IsLeast S x` that `x`
  is the least element of `S`.
- `fun x => e` is the function `x ↦ e`. `List X` is the type of finite lists, `[r, s]` a
  list. `Bool` is the two-element type `false < true`. `ℕ∞` is `ℕ` with a top element `⊤`.
- A hypothesis whose name begins with an underscore, such as `_hT`, is stated by the paper
  and not used by the proof (§4.10).

---

## 3. Dictionary

| paper | Lean |
|---|---|
| set of constants `C` | `C : Type u` |
| set of terms `T` over `C` (Def 2.5) | `T : TermSet C`; a set `X : Set C` is a term when `T.mem X` |
| a term `t ∈ T`; its constants `C(t)` | `t : Free T`; `t.constants` |
| `F_{C;T}(∅)`, `F_C(∅)`, `F̃_C(∅)` | `Free T`, with `T = TermSet.fin C`, `T = TermSet.all C`; as a semilattice over `C`: `Pfree T` |
| semilattice `M` over `C` with terms `T` (Def 2.6) | `P : Presentation C M`, with `P.T` its set of terms |
| `ν_M(t)`; the constant `c` in `M` | `P.nu t`; `P.constM c` |
| `M` finitely generated, `M` complete (Defs 2.1, 2.2) | `P.FinitelyGenerated`, `P.Complete` |
| the same, as the conventions of §4 | `P.T.IsFinitary`, `P.T.IsComplete` (§4.6) |
| duple `r = (r_L, r_R)` of `M` (Def 2.7) | `r : Duple C` with `IsDupleOf P.T r`; `r.1`, `r.2` |
| `M ⊨ r⁺`, `M ⊨ r⁻`; `Th₀⁺(M)`, `Th₀⁻(M)` | `r ∈ P.posTh`, `r ∈ P.negTh` |
| interpretation-preserving homomorphism; isomorphism (Def 2.8) | `InterpHom P Q`; `P.InterpIso Q` |
| `M` is a completion of `S` (Def 2.9) | `P.HasCompletion Q` |
| `A` atomizes `M` (Def 2.10) | `Atomizes P A` |
| atom `φ` over `C`; `Uᶜ(φ)`; `φ :< U` (Def 2.15) | `φ : Atom C`; `φ.Uc`; `Atom.ofUc U hU` |
| `φ < t` for a term `t` | `Free.lo φ t`, or `φ.loSet X` for the set of constants `X` |
| `φ < x` for an element `x` of `M` | `P.lo φ x` (§4.4) |
| `φ` discriminates `r` | `Discriminates φ r` |
| `L^a_M(x)`, relative to the atomization `A` | `P.La A x` |
| `φ` compatible with `M`; `Ω(M)` (Def 2.16) | `φ ∈ P.Omega` |
| `⊖_C`; `ψ_c :< {c}` | `Atom.zero C`; `Atom.single c` |
| the semilattice `M_A` spawned by `A` with terms `T` (Prop 2.21) | `spawned T A` |
| `φ ▽ ψ`, `▽_i φ_i`; `φ` wider than `ψ` | `φ ⊔ ψ`, `Atom.iJoin f`; `Atom.Wider φ ψ` (§4.5) |
| freer or as free (Def 3.5) | `FreerOrAsFree P Q` |
| `dis_M(r)`; `□_r M`; `□_R M` | `dis A r`; `fullCross A r`; `crossSet (Omega T A) R` |
| `F_{C;T}(R)` | a set of atoms `A` with `IsFreest T R A` (§4.7) |
| congruence `θ`; `Θ(a, b)`; `M/θ`; `π_θ` | `θ : SupCongruence M`; `SupCongruence.principal a b`; `θ.Quot`; `θ.proj` |
| `θ_R`; `h_R`; `θ` is `T`-aligned | `P.crossingCongruence R`; `P.crossHom h hR`; `P.Aligned θ` |
| `φ` is a union of atoms of `W` different from `φ` | `Reducible φ W` |
| `φ` is a union (join) of atoms of `W` | `IsJoinOfAtoms φ W` |
| `A ∖ {φ}` and `A ∪ {φ}` both atomize `M` | `P.Removable A φ` |
| the pinning term `T_φ` exists; `s` pins `φ` (Def 4.2) | `FullPinMem T φ`; `P.Pins s φ` |
| `R(M)`, `WR(M)`, `NR(M)`, `NWR(M)` (Def 4.7) | `P.RM`, `P.WRM`, `P.NRM`, `P.NWRM` |
| the least atomization of `M` | `P.IsLeastAtomization A` |
| finite, cofinite, coinfinite atom (Def 4.14) | `φ.Uc.Finite`, `φ.Ucᶜ.Finite`, `φ.Ucᶜ.Infinite` |
| completely equivalent atomizations (Def 4.20) | `CompletelyEquivalent A₁ A₂` |
| the freest completion of `S` | `P.IsFreestCompletion Q`; `spawned (TermSet.all C) P.Omega` |
| no infinite ascending chain of terms, distinct in `M` | `P.AscendingChainCondition` |
| limit atom (Def 4.30) | `LimitAtom T A ψ` |
| closed set of constants; `F_φ` (Rem 4.32) | `P.IsClosedC F`; `φ.Ucᶜ` |

---

## 4. Conventions of the encoding

### 4.1 Two settings: for a semilattice, and carrier-free

A statement of the paper about "a semilattice `M` over `C` with terms `T`" is, in Lean, a
statement about `P : Presentation C M` (Def 2.6): the type `M` with its join, the set of
terms `P.T`, and the map `ν_M = P.nu`. An atomization is a hypothesis `h : Atomizes P A`.

Many statements of the paper depend on `M` only through its terms and the atoms of an
atomization. For these the library also has a *carrier-free* form: a statement about a set
of terms `T : TermSet C` and a set of atoms `A : Set (Atom C)`, with no semilattice in it.
There `Th₀⁺(M)` is `posTh T A`, the set of the duples `(t, s)` of `T` such that every atom of
`A` lower than `t` is lower than `s`; `Ω(M)` is `Omega T A`; and (AS6) is `Spawns T A`. The
semilattice is the one that `A` spawns, `spawned T A` (Prop 2.21), and the two settings are
connected by `Atomizes.posTh_eq`: if `A` atomizes `M`, then `P.posTh = posTh P.T A`.

Section 3 up to Corollary 3.21 is carrier-free: full crossing is an operation on sets of
atoms. From Definition 3.22 on, and in Section 4, the numbered statements are stated for a
semilattice, and the carrier-free form, when there is one, has the same name with the suffix
`_theory`.

### 4.2 Atoms are their upper constant segments; Definition 2.10 in reduced form

By (AS5) an atom is determined by its upper constant segment, and the paper says so:
`φ :< U` "is enough to fully characterize the atom", and "an atom can be described
independently of any atomized semilattice". In Lean an atom over `C` *is* a non-empty set of
constants (`Atom C`), so (AS1) and (AS5) hold by construction, and (AS2) holds because atoms
and elements have different types. The relation `φ < t` between an atom and a term is that
of Def 2.15, `Uᶜ(φ) ∩ C(t) ≠ ∅`, which builds (AS4) in.

What remains of Def 2.10 for a set of atoms `A` is (AS3) and (AS6), and that is
`Atomizes P A`. The definition with the six axioms as the paper writes them is
`SpelledAxioms`, and `atomizes_iff_exists_spelledAxioms` proves the two equivalent (Part 1,
Def 2.10).

### 4.3 Duples are pairs of sets of constants

A duple is `r : Duple C`, a pair of sets of constants, and the conditions "duple over `C`",
"duple of `M`", "finitely generated duple" are predicates on it (Def 2.7). A positive duple
is a member of `posTh`, a negative one a member of `negTh`; the signs `r⁺`, `r⁻` are not
part of the object.

### 4.4 The relation `φ < x` on elements

For an element `x` of `M`, `P.lo φ x` says that `x` is the value of some term that `φ` is
lower than. For an atom of an atomization, or any atom compatible with `M`, this does not
depend on the term: `φ < ν_M(t)` if and only if `φ < t` (`Atomizes.lo_nu`,
`Atomizes.lo_nu_of_mem_Omega`), which is the paper's remark after Def 2.16 that the reading
of Def 2.15 "is well defined for such atoms".

### 4.5 The order on atoms

The paper writes `φ < ψ` when `φ` is wider than `ψ`, `Uᶜ(φ) ⊋ Uᶜ(ψ)` (Def 3.1). Lean's order
on `Atom C` is the inclusion of upper constant segments, for which `⊔` is the join `▽`. So
the paper's `φ < ψ` is `Atom.Wider φ ψ`, and in Lean's order it reads `ψ < φ`. The statements
avoid the ambiguity by writing `Wider` or the inclusion of segments explicitly; a "chain of
atoms" is a chain for either order.

### 4.6 "Finitely generated" and "complete" as conditions on the set of terms

Section 4 opens with two conventions: for a finitely generated `M` the set of terms is the
set of finite subsets of `C`, and for a complete `M` it is the set of all non-empty subsets.
The results of §4 that say "finitely generated" or "complete" therefore take as hypothesis
`P.T.IsFinitary` ("every term is finite") or `P.T.IsComplete` ("every non-empty set of
constants is a term"). Defs 2.1 and 2.2 themselves are `P.FinitelyGenerated` and
`P.Complete`, and they hold under the two conventions
(`Presentation.finitelyGenerated_of_isFinitary`, `Presentation.complete_of_isComplete`).

### 4.7 The freest model `F_{C;T}(R)` as a property

`F_{C;T}(R)` is defined by a universal property (Def 3.12). Carrier-free, the library states
"the semilattice atomized by `A` is `F_{C;T}(R)`" as `IsFreest T R A`: the duples of `R` are
positive for `A`, and every positive duple of `A` is positive for every set of atoms for
which those of `R` are. A statement about `M = F_{C;T}(R)` has a hypothesis of this form
(Cor 4.17, Prop 4.35). Existence and uniqueness as a semilattice are Cor 3.21 (1).

### 4.8 `□_R M = M/θ`

The paper writes `□_R M = M/θ` "when `θ = ker h_R`". The Lean statements say `θ = ker h_R`,
or, in Thm 3.26 (1) and (3), that the quotient `M/θ`, as a semilattice over `C` with terms
`T`, is atomized by the set of atoms that defines the full crossing.

### 4.9 `⊖_C` and the non-emptiness of `C`

The zero atom `⊖_C :< C` exists only if `C` is non-empty. Statements that mention it carry
`[Nonempty C]`. The paper's sets of constants are non-empty throughout.

### 4.10 Hypotheses that the paper states and the proofs do not use

Where the paper states a hypothesis that its proof does not use, the Lean statement either
omits it or keeps it under a name beginning with an underscore; Lean accepts an unused
hypothesis, and the underscore records that it is unused.

- Omitted: "over an infinite set of constants `C`" (Props 4.25, 4.26, 4.29, Cors 4.27, 4.28,
  Def 4.30, Thm 4.31); "`M` has at least two elements" in Thm 2.22, used only for `A′ ≠ ∅`;
  `φ ∈ Ω(M)` in Prop 4.11.
- Kept with an underscore: (AS4f) in Prop 2.13 (3); the terms of `M/θ` in Lem 3.24 (b)⇒(c);
  `φ ∈ Ω(M)` in Prop 4.12 and Prop 4.37 (1); "`A` atomizes `M`" and "`r` is a duple of `M`"
  in Cor 4.16; "the terms are finite" in the first claim of Rem 4.32 and in the paragraph
  after Cor 4.28.

### 4.11 Universes

`C`, `M` and `N` live in universes `u`, `v`, `w` that are independent, so that a statement
applies to semilattices of any size. One definition quantifies over semilattices:
`P.IsFreestCompletion Q` says that `Q` is freer or as free as every completion of `S`, and
the completions it ranges over have their carrier in the universe of `C`. This loses nothing:
`IsFreestCompletion.freerOrAsFree` proves the same for a completion in any universe.

### 4.12 Where choice is used

Lean's logic here is classical, and `Classical.choice` appears in the axioms of almost every
statement through Mathlib. Explicit choices, as the paper makes them, occur in: Prop 3.6 (a
term for each element of `M`); Thm 3.19 (an atom for each negative duple); Prop 4.19 (1) (a
term for each element); Props 4.25 and 4.26 (the chains); Cor 4.28 and the paragraph after
it (a maximal element, by dependent choice); Thm 4.31 (the atom chosen at each successor
step of the transfinite recursion); and Part 6 (Zorn's lemma). Thm 2.22 chooses nothing: it
decides classically whether `φ < x`. The header of a file that chooses says where.

---

## 5. The 87 items at a glance

The declarations listed are those named in the heading of the entry; the entry shows the
others. "Part" says where the entry is.

| item | label | Lean declarations | where | correspondence |
|---|---|---|---|---|
| Def 2.1 | — | `Presentation.FinitelyGenerated`, `TermSet.IsFinitary` | Part 1 | encoded |
| Def 2.2 | — | `Presentation.Complete`, `TermSet.IsComplete` | Part 1 | exact |
| Def 2.3 | — | `TermSet.fin` | Part 1 | encoded |
| Def 2.4 | — | `TermSet.all` | Part 1 | encoded |
| Def 2.5 | — | `TermSet`, `Free`, `Free.constants` | Part 1 | exact |
| Def 2.6 | `definition:admissible_terms` | `Presentation`, `Presentation.constM` | Part 1 | encoded |
| Def 2.7 | `definition:duples` | `IsDupleOver`, `IsDupleOf`, `IsFGDuple` | Part 1 | encoded |
| Def 2.8 | `definition:interpretation_preserving` | `InterpHom`, `InterpHom.map_nu_of_subset` | Part 1 | encoded |
| Def 2.9 | `definition:completion` | `InterpHom.IsCompletion`, `Presentation.HasCompletion` | Part 1 | exact |
| Def 2.10 | `definition:atomized_semilattice` | `SpelledAxioms`, `Atomizes` | Part 1 | encoded |
| Rem 2.11 | — | `Free.le_iff_constants_subset` | Part 2 | exact |
| Rem 2.12 | — | `AxAS4f`, `SpelledAxioms.as4f`, `rem_2_12_as4_of_as4f` | Part 2 | exact |
| Prop 2.13 | — | `prop_2_13_1`, `prop_2_13_2`, `prop_2_13_3` | Part 2 | encoded |
| Prop 2.14 | `proposition:atomizations_and_order` | `Presentation.prop_2_14_1`, `Atomizes.prop_2_14_2`, `Atomizes.prop_2_14_3`, `Atomizes.prop_2_14_4`, `Presentation.prop_2_14_4_isLUB`, `Atomizes.prop_2_14_5` | Part 2 | exact |
| Def 2.15 | `definition:atom_from_ucs` | `Atom`, `Atom.ofUc`, `Atom.loSet`, `Discriminates` | Part 1 | exact |
| Def 2.16 | `definition:compatible` | `Compatible`, `Presentation.Omega`, `Omega` | Part 1 | exact |
| Prop 2.17 | `proposition:all_atoms_fit_freest` | `prop_2_17` | Part 2 | exact |
| Prop 2.18 | `proposition:freest_admits_atomization` | `prop_2_18` | Part 2 | exact |
| Prop 2.19 | `proposition:atoms_and_freest_model` | `Presentation.prop_2_19_1`, `Atomizes.prop_2_19_2` | Part 2 | encoded |
| Prop 2.20 | — | `prop_2_20` | Part 2 | encoded |
| Prop 2.21 | `proposition:spawned` | `Spawned`, `spawned`, `prop_2_21_1`, `prop_2_21_2`, `prop_2_21_3` | Part 2 | encoded |
| Thm 2.22 | `theorem:subdirect` | `thm_2_22_1`, `thm_2_22_2` | Part 2 | encoded |
| Def 3.1 | — | `Atom.Wider` | Part 3 | exact |
| Def 3.2 | `definition:atom_join` | `Atom.join`, `Atom.iJoin` | Part 3 | exact |
| Prop 3.3 | `proposition:join_properties` | `prop_3_3_1`, `prop_3_3_2`, `prop_3_3_3`, `prop_3_3_4`, `prop_3_3_5` | Part 3 | exact |
| Cor 3.4 | `corollary:join_still_in_model` | `cor_3_4` | Part 3 | stronger |
| Def 3.5 | `definition:freer_or_as_free` | `FreerHom`, `FreerOrAsFree` | Part 3 | exact |
| Prop 3.6 | `proposition:characterization_of_freedom` | `prop_3_6` | Part 3 | exact |
| Def 3.7 | — | `dis`, `disSet` | Part 3 | exact |
| Def 3.8 | — | `posTh`, `negTh`, `Presentation.posTh`, `Presentation.negTh` | Part 3 | exact |
| Prop 3.9 | — | `prop_3_9_1`, `prop_3_9_2` | Part 3 | encoded |
| Def 3.10 | `definition:full_crossing` | `fullCross` | Part 3 | encoded |
| Prop 3.11 | `proposition:logical_cosequences` | `prop_3_11` | Part 3 | exact |
| Def 3.12 | `definition:freest_over_duples` | `IsFreest` | Part 3 | encoded |
| Thm 3.13 | `theorem:full_crossing_freest` | `thm_3_13` | Part 3 | exact |
| Cor 3.14 | `corollary:cardinal_atomization_crossing` | `cor_3_14` | Part 3 | encoded |
| Cor 3.15 | `corollary:commutativity` | `cor_3_15` | Part 3 | encoded |
| Def 3.16 | `definition:full_crossing_finite` | `crossList` | Part 3 | encoded |
| Def 3.17 | `definition:full_crossing_infinite` | `crossSet` | Part 3 | encoded |
| Lem 3.18 | `lemma:compatible_atom_exists` | `Presentation.lem_3_18` | Part 3 | exact |
| Thm 3.19 | `theorem:every_semilattice_atomizable` | `Presentation.thm_3_19` | Part 3 | exact |
| Prop 3.20 | `proposition:full_crossing_freest` | `prop_3_20` | Part 3 | exact |
| Cor 3.21 | `corollary:freest_models` | `cor_3_21_1_models`, `cor_3_21_1_freest`, `cor_3_21_1_unique`, `cor_3_21_2` | Part 3 | encoded |
| Def 3.22 | — | `SupCongruence` | Part 3 | exact |
| Def 3.23 | `definition:aligned` | `Presentation.Aligned` | Part 3 | exact |
| Lem 3.24 | `lemma:aligned` | `Presentation.lem_3_24_ab`, `Presentation.lem_3_24_bc`, `Presentation.lem_3_24_ca`, `Presentation.lem_3_24_posTh`, `Presentation.lem_3_24_finitary` | Part 3 | exact |
| Lem 3.25 | `lemma:principal_aligned` | `SupCongruence.lem_3_25_1`, `SupCongruence.lem_3_25_1_greatest`, `Presentation.lem_3_25_2`, `Presentation.lem_3_25` | Part 3 | exact |
| Thm 3.26 | `theorem:congruences` | `Presentation.thm_3_26_hR`, `Presentation.thm_3_26_iff`, `Presentation.thm_3_26_1`, `Presentation.thm_3_26_2`, `Presentation.thm_3_26_3` | Part 3 | encoded |
| Cor 3.27 | `corollary:compactness` | `Presentation.cor_3_27` | Part 3 | exact |
| Prop 4.1 | `proposition:atom_join_right_to_left` | `Presentation.prop_4_1`, `Presentation.prop_4_1_general` | Part 4 | exact |
| Def 4.2 | — | `FullPinMem`, `Presentation.Pins` | Part 4 | exact |
| Thm 4.3 | `theorem:complete_semilattice_atom_join` | `Presentation.thm_4_3` | Part 4 | exact |
| Ex 4.4 | `example:infinite_chain` | `IASExamples.InfiniteChain.A4_atomizes_PF`, `IASExamples.InfiniteChain.A4_atomizes_PM` | Part 5 | encoded |
| Prop 4.5 | `proposition:redundancy_if_complete` | `Presentation.prop_4_5` | Part 4 | exact |
| Thm 4.6 | `theorem:weakly_redundant_removable` | `Presentation.thm_4_6` | Part 4 | exact |
| Def 4.7 | `definition:redundancy` | `Presentation.RM`, `Presentation.WRM`, `Presentation.NRM`, `Presentation.NWRM` | Part 4 | exact |
| Lem 4.8 | `lemma:redundant_implies_in_model` | `Presentation.lem_4_8` | Part 4 | exact |
| Prop 4.9 | — | `Presentation.prop_4_9` | Part 4 | exact |
| Cor 4.10 | `corollary:every_atomization_contains_non-weekly_redundant` | `Presentation.cor_4_10`, `Presentation.cor_4_10_subset`, `Presentation.cor_4_10_least` | Part 4 | exact |
| Prop 4.11 | `proposition:redundancy_and_weak_redundancy` | `Presentation.prop_4_11_1`, `Presentation.prop_4_11_2` | Part 4 | exact |
| Prop 4.12 | `proposition:NWR_pinned` | `Presentation.prop_4_12` | Part 4 | exact |
| Ex 4.13 | `example:every_atom_redundant` | `IASExamples.ex_4_13_atomizes`, `IASExamples.ex_4_13_redundant` | Part 5 | encoded |
| Def 4.14 | — | `Atom.Uc` | Part 4 | exact |
| Prop 4.15 | `proposition:finite_constant_segments_non_redundant` | `Presentation.prop_4_15` | Part 4 | exact |
| Cor 4.16 | `corollary:finite-implies-finite-after-crossing` | `Presentation.cor_4_16` | Part 4 | encoded |
| Cor 4.17 | `corollary:finite_theory_non_redundant` | `Presentation.cor_4_17` | Part 4 | encoded |
| Prop 4.18 | `proposition:compatible_atoms_decomposition` | `Presentation.prop_4_18_1`, `Presentation.prop_4_18_2` | Part 4 | exact |
| Prop 4.19 | `proposition:completion_atomization_base` | `Presentation.prop_4_19_1`, `Presentation.prop_4_19_2` | Part 4 | exact |
| Def 4.20 | — | `CompletelyEquivalent` | Part 4 | exact |
| Prop 4.21 | — | `Presentation.prop_4_21` | Part 4 | exact |
| Thm 4.22 | `theorem:freest_completion` | `Presentation.IsFreestCompletion`, `Presentation.thm_4_22`, `Presentation.IsFreestCompletion.atomizes_Omega` | Part 4 | encoded |
| Cor 4.23 | `corollary:freest_completion_same_atoms` | `Presentation.cor_4_23` | Part 4 | exact |
| Ex 4.24 | — | `IASExamples.ex_4_24_A_atomizes_S`, `IASExamples.ex_4_24_MA_not_freest` | Part 5 | encoded |
| Prop 4.25 | `proposition:reduntant_not_union_infinite_atom_chain` | `Presentation.prop_4_25` | Part 4 | exact |
| Prop 4.26 | `proposition:ascending_chain_terms` | `Presentation.prop_4_26` | Part 4 | exact |
| Cor 4.27 | — | `Presentation.cor_4_27` | Part 4 | exact |
| Cor 4.28 | `corollary:ascending_chain_least_atomization` | `Presentation.cor_4_28` | Part 4 | exact |
| Prop 4.29 | `proposition:limit_atom_finite_generated` | `Presentation.prop_4_29` | Part 4 | exact |
| Def 4.30 | — | `LimitAtom` | Part 4 | encoded |
| Thm 4.31 | `theorem:finitely_generated_join_redundant` | `Presentation.thm_4_31` | Part 4 | exact |
| Rem 4.32 | `remark:Birkhoff_Frink` | `Presentation.IsClosedC`, `Presentation.rem_4_32_compatible_iff_closed`, `Presentation.rem_4_32_thm_4_31_birkhoffFrink` | Part 4 | exact |
| Prop 4.33 | `proposition:completion_finitely_generated_NR` | `Presentation.prop_4_33` | Part 4 | exact |
| Prop 4.34 | `proposition:coinfinite_weakly_redundant` | `Presentation.prop_4_34` | Part 4 | exact |
| Prop 4.35 | — | `Presentation.prop_4_35` | Part 4 | encoded |
| Ex 4.36 | — | `IASExamples.ex_4_36_Omega_eq`, `IASExamples.ex_4_36_nonWeaklyRedundant` | Part 5 | encoded |
| Prop 4.37 | `proposition:atom_classification_finitely_generated` | `Presentation.prop_4_37_1`, `Presentation.prop_4_37_2` | Part 4 | exact |
| Cor 4.38 | — | `Presentation.cor_4_38` | Part 4 | exact |
