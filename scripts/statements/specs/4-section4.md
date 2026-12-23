# Part 4 — Section 4: atom redundancy in infinite semilattices

The numbered items of §4 other than its four examples (Ex 4.4, 4.13, 4.24, 4.36), which are
in Part 5. The general lattice theory behind Remark 4.32 is in Part 6.

Notation in force. Statements are about a semilattice `M` over `C` with terms `T`,
`P : Presentation C M`; `Ω(M)` is `P.Omega`; `R(M)`, `WR(M)`, `NR(M)`, `NWR(M)` are `P.RM`,
`P.WRM`, `P.NRM`, `P.NWRM`. "`φ` is a union of atoms of `W` different from `φ`" is
`Reducible φ W`, and "a union (join) of atoms of `W`" is `IsJoinOfAtoms φ W`. The two
conventions that open §4 are hypotheses on the set of terms: "finitely generated" is
`P.T.IsFinitary` and "complete" is `P.T.IsComplete` (Defs 2.1 and 2.2 in Part 1). A name
ending in `_theory` is the carrier-free form of the same item, for a set of terms `T` and a
set of atoms `A`.

Several items of §4 say "over an infinite set of constants `C`". No proof uses it, and no
Lean statement assumes it (§4.10 of the guide).

---

## Proposition 4.1 — a union of atoms can be removed and added
@head Prop 4.1 | Presentation.prop_4_1, Presentation.prop_4_1_general

**Paper.** "Let `M` be an atomized semilattice atomized by a set of atoms `A`. If an atom `φ`
is a union of atoms of `A` different from `φ`, both `A ∖ {φ}` and `A ∪ {φ}` atomize `M`. More
generally, if `B ⊆ Ω(M)` is a set of atoms such that every atom of `A` is a union of atoms of
`B`, then `B` atomizes `M`."

**Lean.**

@lean Reducible, IsJoinOfAtoms, RdcSet, Presentation.Removable, Presentation.RemSet, Presentation.prop_4_1, Presentation.prop_4_1_general, prop_4_1_theory

**Reading.** `Reducible φ W`: `Uᶜ(φ)` is the union of the upper constant segments of a set of
atoms of `W` none of which is `φ`. `IsJoinOfAtoms φ W`: the same without the last condition.
`P.Removable A φ`: `A ∖ {φ}` and `A ∪ {φ}` both atomize `M`; `RdcSet A` and `P.RemSet A` are
the sets of the atoms with each property. First statement: if `A` atomizes `M`, every atom
that is a union of atoms of `A` different from itself has `A ∖ {φ}` and `A ∪ {φ}` atomizing
`M`. Second: if `A` atomizes `M`, `B ⊆ Ω(M)`, and every atom of `A` is a union of atoms of
`B`, then `B` atomizes `M`.

**Correspondence.** *Exact*. A union of atoms is a join (Def 3.2), written on the upper
constant segments; the union may be of a single atom. The carrier-free form says that
removing or adding `φ` does not change the positive theory, and that (AS6) is kept.

**Proof.** The paper's.

## Definition 4.2 — the pinning term `T_φ`
@head Def 4.2 | FullPinMem, Presentation.Pins

**Paper.** "Let `φ` be an atom, `φ ≠ ⊖_C`. We say that the term
`T_φ = ⊙{c : c ∈ C ∖ Uᶜ(φ)}` is the *pinning term of `φ`*. We say that the pinning term
exists for `M` if `T_φ` is in `T`. If the pinning term exists, for each `c ∈ Uᶜ(φ)`, we say
that `(c, T_φ)` is a *pinning duple* of `φ`." After it: "we say that a term `s ∈ T` *pins*
`φ` if `C(s) ∩ Uᶜ(φ) = ∅` and `M ⊨ c ≤ s` for every `c ∈ C ∖ Uᶜ(φ)`. If `T_φ ∈ T`, it pins
`φ`, and every term pinning `φ` has the same value as `T_φ`."

**Lean.**

@lean FullPinMem, Presentation.Pins, Presentation.fullPin_pins, Presentation.nu_eq_of_pins, Presentation.pins_isLUB, Presentation.Pinned

**Reading.** `FullPinMem T φ`: the set `C ∖ Uᶜ(φ)` is a term of `T`, that is, the pinning
term exists. `P.Pins s φ`: no constant of `s` is in `Uᶜ(φ)`, and every constant outside
`Uᶜ(φ)` is below `ν_M(s)`. The pinning term, when it is a term, pins `φ`. Two terms pinning
`φ` have the same value, and that value is the join of the constants outside `Uᶜ(φ)`.
`P.Pinned`: every atom of `Ω(M)` other than `⊖_C` is pinned by some term.

**Correspondence.** *Exact*. `T_φ` is the set `φ.Ucᶜ`; for `φ ≠ ⊖_C` it is non-empty, and it
is a term exactly when `FullPinMem` holds. Pinning duples have no name: they appear as
`({c}, φ.Ucᶜ)`. `Pinned` is not in the paper; it names the hypothesis under which the paper
obtains `R(M) = WR(M)` (after Prop 4.11, and Cor 4.28).

## Theorem 4.3 — complete semilattices
@head Thm 4.3 | Presentation.thm_4_3

**Paper.** "Let `M` be a complete atomized semilattice. Assume that `M` is atomized by a set
of atoms `A`. Then, the sets `A ∖ {φ}` and `A ∪ {φ}` both atomize `M` if and only if `φ` is a
union of atoms of `A` different from `φ`."

**Lean.**

@lean Presentation.thm_4_3, thm_4_3_theory

**Reading.** If every non-empty set of constants is a term and `A` atomizes `M`: `A ∖ {φ}`
and `A ∪ {φ}` both atomize `M` if and only if `φ` is a union of atoms of `A` different from
`φ`. For every atom `φ`, the zero atom included.

**Correspondence.** *Exact*, with "complete" as the convention of §4.

**Proof.** The paper's, with the pinning duples `(c, T_φ)`; for `⊖_C`, whose pinning term
does not exist, by the remark after Def 4.7.

## Proposition 4.5 — redundancy relative to an atomization
@head Prop 4.5 | Presentation.prop_4_5

**Paper.** "Let `M` be a complete semilattice over a set of constants `C` atomized by a set
`A` of atoms. Let `φ` be an atom over `C`. Then `φ` is a union of atoms of `A` different from
`φ` if and only if `φ` is a union of atoms of `Ω(M)` different from `φ`."

**Lean.**

@lean Presentation.prop_4_5, prop_4_5_theory

**Reading.** As stated: `Reducible φ A ↔ Reducible φ P.Omega`, for a complete `M` atomized
by `A`.

**Correspondence.** *Exact*.

**Proof.** The paper's, through Thm 4.3.

## Theorem 4.6 — when an atom can be removed and added
@head Thm 4.6 | Presentation.thm_4_6

**Paper.** "Let `A` be a set of atoms atomizing `M` and let `φ` be an atom. The sets
`A ∖ {φ}` and `A ∪ {φ}` both atomize `M` if and only if for every constant `c ∈ Uᶜ(φ)` and
every `t ∈ T` with `C(t) ⊆ C ∖ Uᶜ(φ)`, there is an atom `ψ ∈ A` such that `ψ ≠ φ`, `ψ < c`,
`ψ ≮ t`, and for every constant `c ∈ Uᶜ(φ)` there is an atom `ψ ∈ A` such that `ψ ≠ φ`,
`ψ < c`."

**Lean.**

@lean Presentation.thm_4_6, WeaklyRedundant, Presentation.removable_iff_weaklyRedundant, Presentation.wrM_eq_remM

**Reading.** `thm_4_6` is the statement, with "`ψ < c`" written `c ∈ ψ.Uc`.
`WeaklyRedundant T W φ` is the pair of conditions of Def 4.7 relative to a set of atoms `W`;
for `W = A` it is equivalent to the right-hand side (`removable_iff_weaklyRedundant`). For
`A = Ω(M)`: the atoms weakly redundant with `M` are those `φ` for which `Ω(M) ∖ {φ}` and
`Ω(M) ∪ {φ}` atomize `M` (`wrM_eq_remM`; `P.RemM` is `P.RemSet P.Omega`).

**Correspondence.** *Exact*.

**Proof.** The paper's: the first condition is what (AS3) needs, the second what (AS6)
needs.

## Definition 4.7 — redundant, weakly redundant, and their negations
@head Def 4.7 | Presentation.RM, Presentation.WRM, Presentation.NRM, Presentation.NWRM

**Paper.** "We say that `φ` is: *redundant with `M`* if `φ` is a union of atoms of `Ω(M)`
different from `φ`; *weakly redundant with `M`* if for every constant `c ∈ C` and every term
`t ∈ T` such that `φ` discriminates `(c, t)` there is an atom `ψ ∈ Ω(M)` different from `φ`
that also discriminates `(c, t)`, and for every constant `c ∈ Uᶜ(φ)` there is an atom
`ψ ∈ Ω(M)` different from `φ` with `ψ < c`; *non-redundant with `M`* if `φ ∈ Ω(M)` and `φ` is
not redundant with `M`; *non-weakly-redundant with `M`* if `φ ∈ Ω(M)` and `φ` is not weakly
redundant with `M`. The sets of atoms redundant with `M`, weakly redundant with `M`,
non-redundant with `M`, and non-weakly-redundant with `M` are respectively denoted by
`R(M)`, `WR(M)`, `NR(M)`, and `NWR(M)`."

**Lean.**

@lean WeaklyRedundant, IrrSet, WRSet, Presentation.RM, Presentation.WRM, Presentation.NRM, Presentation.NWRM

@lean RedundantM, WeaklyRedundantM, NonRedundantM, NonWeaklyRedundantM

**Reading.** `P.RM` is the set of the atoms that are unions of atoms of `Ω(M)` different from
themselves. `P.WRM` is the set of the atoms satisfying the two conditions of
`WeaklyRedundant` for `W = Ω(M)`: every duple `({c}, X)`, `X` a term, that `φ` discriminates
is discriminated by an atom of `Ω(M)` other than `φ`; and every constant of `Uᶜ(φ)` is in
`Uᶜ(ψ)` for an atom `ψ` of `Ω(M)` other than `φ`. `P.NRM` is `Ω(M) ∖ R(M)`, and `P.NWRM` the
set of the atoms of `Ω(M)` that are not weakly redundant. The second block is the same four
notions carrier-free, as predicates on an atom.

**Correspondence.** *Exact*. The first condition of weak redundancy alone has a name of its
own in the library, `WRDiscr` (`WRDiscrM` for `Ω(M)`), because most proofs work with it; for
`φ ≠ ⊖_C` it is equivalent to weak redundancy, as the paper remarks after the definition
("the second condition of weak redundancy only matters for the zero atom";
`weaklyRedundantM_iff_wrDiscrM_of_ne_zero`). No numbered statement is stated with it.

## Lemma 4.8 — redundant and weakly redundant atoms are compatible
@head Lem 4.8 | Presentation.lem_4_8

**Paper.** "If `φ` is redundant or weakly redundant with `M`, `φ ∈ Ω(M)`."

**Lean.**

@lean Presentation.lem_4_8, lem_4_8_theory

**Reading.** As stated.

**Correspondence.** *Exact*.

## Proposition 4.9 — non-weakly-redundant atoms
@head Prop 4.9 | Presentation.prop_4_9

**Paper.** "An atom `φ ∈ Ω(M)` is non-weakly-redundant if and only if there exists a duple
`r` of `M` such that `M ⊨ r⁻` and such that `φ` is the only atom compatible with `M`
discriminating `r`, or there exists a constant `c` such that `φ` is the only atom compatible
with `M` lower than `c`."

**Lean.**

@lean Presentation.prop_4_9, prop_4_9_theory

**Reading.** For `φ ∈ Ω(M)`: `φ ∈ NWR(M)` if and only if either some negative duple `r` of
`M` is discriminated by `φ` and by no other atom of `Ω(M)`, or some constant `c ∈ Uᶜ(φ)` is
in the upper constant segment of no other atom of `Ω(M)`.

**Correspondence.** *Exact*; "the only atom discriminating `r`" is spelled as "`φ`
discriminates `r`, and every atom of `Ω(M)` discriminating `r` is `φ`".

## Corollary 4.10 — the intersection of all atomizations
@head Cor 4.10 | Presentation.cor_4_10, Presentation.cor_4_10_subset, Presentation.cor_4_10_least

**Paper.** "Then `NWR(M)` is the intersection of all atomizations of `M`; in particular,
`NWR(M) ⊆ A` for every atomization `A` of `M`. Consequently, `M` has a least atomization if
and only if `NWR(M)` atomizes `M`, and in that case the least atomization is `NWR(M)`."

**Lean.**

@lean Presentation.cor_4_10, Presentation.cor_4_10_subset, Presentation.IsLeastAtomization, Presentation.cor_4_10_least, Presentation.IsLeastAtomization.eq_nwrM

**Reading.** `NWR(M)` is the intersection of the sets of atoms that atomize `M`; it is
contained in each of them. `P.IsLeastAtomization A`: `A` atomizes `M` and is contained in
every set that atomizes `M`. Such an `A` exists if and only if `NWR(M)` atomizes `M`; and
then `A = NWR(M)`.

**Correspondence.** *Exact*, the four sentences.

**Proof.** The paper's, from Thm 4.6.

## Proposition 4.11 — redundant and weakly redundant
@head Prop 4.11 | Presentation.prop_4_11_1, Presentation.prop_4_11_2

**Paper.** "Let `φ ∈ Ω(M)` be an atom. (1) If `φ` is redundant, it is weakly redundant.
(2) If `φ` is weakly redundant and some term of `T` pins `φ`, it is redundant." After it:
"if `M` is a complete semilattice … an atom is redundant in `M` if and only if it is weakly
redundant … Thus, if `M` is complete, `NR(M) = NWR(M)`, so, by Corollary 4.10, `NR(M)` is
contained in every atomization of `M`, and `M` has a least atomization if and only if `NR(M)`
atomizes `M`."

**Lean.**

@lean Presentation.prop_4_11_1, Presentation.prop_4_11_2

@lean Presentation.rM_eq_wrM_of_isComplete, Presentation.nrM_eq_nwrM_of_isComplete, Presentation.nrM_subset_of_atomizes_of_isComplete, Presentation.exists_isLeastAtomization_iff_of_isComplete

**Reading.** (1) `R(M) ⊆ WR(M)`. (2) If a term `s` pins `φ` and `φ` is weakly redundant, `φ`
is redundant. Second block, for a complete `M`: `R(M) = WR(M)`; `NR(M) = NWR(M)`; `NR(M)` is
contained in every atomization; and `M` has a least atomization if and only if `NR(M)`
atomizes it.

**Correspondence.** *Exact*. The hypothesis `φ ∈ Ω(M)` is not written: it follows from either
form of redundancy (Lem 4.8).

**Proof.** The paper's.

## Proposition 4.12 — non-weakly-redundant atoms are the pinned non-redundant ones
@head Prop 4.12 | Presentation.prop_4_12

**Paper.** "Let `φ ∈ Ω(M)`, `φ ≠ ⊖_C`. Then `φ` is non-weakly-redundant if and only if `φ` is
non-redundant and some term of `T` pins `φ`." After it: the atoms that are non-redundant and
weakly redundant are the non-redundant atoms other than `⊖_C` that no term pins.

**Lean.**

@lean Presentation.prop_4_12, Presentation.nrM_diff_nwrM

**Reading.** As stated; and `NR(M) ∖ NWR(M)` is the set of the atoms of `NR(M)` other than
`⊖_C` that no term pins.

**Correspondence.** *Exact*. The hypothesis `φ ∈ Ω(M)` is not used (both sides imply it); it
is kept, as `_hφ`.

**Proof.** The paper's, with the atom `φ′ :< {d : M ⊨ (d ≰ t)}` (`pinAtom`).

## Definition 4.14 — finite, infinite, cofinite and coinfinite atoms
@head Def 4.14 | Atom.Uc

**Paper.** "We say that `φ` is: *finite* if `Uᶜ(φ)` is finite; *infinite* if `Uᶜ(φ)` is
infinite; *cofinite* if `C ∖ Uᶜ(φ)` is finite; *coinfinite* if `C ∖ Uᶜ(φ)` is infinite."

**Lean.** No declaration: the four conditions are written where they are used, as
`φ.Uc.Finite`, `φ.Uc.Infinite`, `φ.Ucᶜ.Finite`, `φ.Ucᶜ.Infinite`.

**Reading.** `φ.Uc` is `Uᶜ(φ)` and `φ.Ucᶜ` its complement in `C`.

**Correspondence.** *Exact*.

## Proposition 4.15 — atomizations by finite atoms
@head Prop 4.15 | Presentation.prop_4_15

**Paper.** "Let `M` be a semilattice. Assume that `M` can be atomized by a set of finite
atoms `A`. Then `M` is atomized by `NR(M)`."

**Lean.**

@lean Presentation.prop_4_15, Presentation.isJoinOf_nrM_of_finite, prop_4_15_theory

**Reading.** If `A` atomizes `M` and every atom of `A` is finite, `NR(M)` atomizes `M`. On
the way: every finite atom compatible with `M` is a union of atoms of `NR(M)`.

**Correspondence.** *Exact*.

**Proof.** The paper's: a redundant finite atom is a union of atoms with strictly smaller
upper constant segments, and the process ends because the atoms are finite; then Prop 4.1.
The process is an induction on the size of `Uᶜ(φ)`.

## Corollary 4.16 — finite atoms after a full crossing
@head Cor 4.16 | Presentation.cor_4_16

**Paper.** "Let `M` be a semilattice atomized by a set of finite atoms `A`. Let `r` be a
duple of `M`. Then `□_r M` can also be atomized by a set of finite atoms. In particular, it
is atomized by `NR(□_r M)`."

**Lean.**

@lean Presentation.cor_4_16, cor_4_16_theory

**Reading.** `Q` presents a semilattice atomized by the full crossing of `r` in `A`
(Def 3.10), that is, `□_r M`. Then every atom of that full crossing is finite, and `NR(□_r M)`
atomizes `□_r M`.

**Correspondence.** *Encoded*: `□_r M` is any semilattice atomized by `fullCross A r`, which
determines it up to isomorphism (Prop 2.21). The hypotheses that `A` atomizes `M` and that
`r` is a duple of `M` are not used and are kept as `_h` and `_hr`.

## Corollary 4.17 — `F_{C;T}(R)` for a finite `R`
@head Cor 4.17 | Presentation.cor_4_17

**Paper.** "Let `C` be a set of constants, `T` a set of terms over `C` and `R` a finite set
of duples of `T`. Then `F_{C;T}(R)` is atomized by its non-redundant atoms." After it: "in
the case of complete models, this equivalently tells us that the model is atomized by its
non-weakly-redundant atoms, which then form its least atomization, Corollary 4.10."

**Lean.**

@lean Presentation.cor_4_17, cor_4_17_crossList, Presentation.isLeastAtomization_nwrM_of_isFreest_of_isComplete

**Reading.** `R` is a list of duples of `M`, and `M` is atomized by a set `A` that is freest
for `R` (Def 3.12): `M` is `F_{C;T}(R)`. Then `NR(M)` atomizes `M`. Carrier-free: the set of
atoms obtained from the atoms `ψ_c` by crossing the duples of `R` consists of finite atoms,
is freest for `R`, and its non-redundant atoms have its positive theory and satisfy (AS6). If
moreover `M` is complete, `NWR(M)` is the least atomization of `M`.

**Correspondence.** *Encoded*: a finite set is a list, and "`M = F_{C;T}(R)`" is the
hypothesis `hA`.

**Proof.** The paper's: `F_{C;T}(∅)` is atomized by the finite atoms `ψ_c` (Prop 2.18);
Thm 3.13 and Cor 4.16, once for each duple; Prop 4.15.

## Proposition 4.18 — decompositions of `Ω(M)`
@head Prop 4.18 | Presentation.prop_4_18_1, Presentation.prop_4_18_2

**Paper.** "(1) `Ω(M)` is the union of the set of redundant atoms with `M` and the set of
atoms non-redundant with `M`. (2) `Ω(M)` is the union of the set of weakly redundant atoms
with `M` and the set of atoms non-redundant with `M`."

**Lean.**

@lean Presentation.prop_4_18_1, Presentation.prop_4_18_2

**Reading.** `Ω(M) = R(M) ∪ NR(M)` and `Ω(M) = WR(M) ∪ NR(M)`.

**Correspondence.** *Exact*.

## Proposition 4.19 — completions and positive duples
@head Prop 4.19 | Presentation.prop_4_19_1, Presentation.prop_4_19_2

**Paper.** "Let `S` be a semilattice over a constant set `C` with terms `T`, and let `M` be a
complete semilattice over `C`. (1) `M` is a completion of `S` if and only if `S` and `M` have
the same positive duples over `T`. (2) If `M` is a completion of `S`, any atomization of `M`
is also an atomization of `S`."

**Lean.**

@lean Presentation.prop_4_19_1, Presentation.prop_4_19_2, Presentation.omega_subset_of_hasCompletion

**Reading.** `P` presents `S` and `Q` presents `M`, whose terms are all the non-empty sets of
constants. (1) `M` is a completion of `S` (Def 2.9) if and only if every duple of `T` is
positive in `S` exactly when it is positive in `M`. (2) If `M` is a completion of `S`, every
set of atoms that atomizes `M` atomizes `S`; hence `Ω(M) ⊆ Ω(S)`.

**Correspondence.** *Exact*; "a complete semilattice over `C`" is the convention of §4.

## Definition 4.20 — completely equivalent atomizations
@head Def 4.20 | CompletelyEquivalent

**Paper.** "We say that two atomizations `A₁` and `A₂` of `S` are *completely equivalent* if
the complete semilattices they spawn have the same positive theories over the set of every
duple over `C`, with finite or infinite terms."

**Lean.**

@lean CompletelyEquivalent

**Reading.** `A₁` and `A₂` have the same positive theory with respect to the set of all
non-empty sets of constants as terms.

**Correspondence.** *Exact*: the complete semilattice spawned by `A_i` is
`spawned (TermSet.all C) A_i`, whose positive theory is `posTh (TermSet.all C) A_i`.

## Proposition 4.21 — completely equivalent atomizations share their non-redundant atoms
@head Prop 4.21 | Presentation.prop_4_21

**Paper.** "Let `S` be a semilattice and let `A₁` and `A₂` be completely equivalent
atomizations of `S`. Then, `A₁ ∩ NR(S) = A₂ ∩ NR(S)` and `A₁ ∩ NWR(S) = A₂ ∩ NWR(S)`."

**Lean.**

@lean Presentation.prop_4_21

**Reading.** As stated.

**Correspondence.** *Exact*.

## Theorem 4.22 — the freest completion
@head Thm 4.22 | Presentation.IsFreestCompletion, Presentation.thm_4_22, Presentation.IsFreestCompletion.atomizes_Omega

**Paper.** Before it: "We say that a completion of `S` is the *freest completion* of `S` if
it is freer or as free as every completion of `S`, Definition 3.5; it is unique up to an
interpretation-preserving isomorphism". The theorem: "Let `S` be a semilattice over a set of
constants `C` with terms `T`. Then, `Ω(S)` is an atomization for the freest completion of
`S`."

**Lean.**

@lean Presentation.IsFreestCompletion, Presentation.thm_4_22, Presentation.thm_4_22_Omega_atomizes, Presentation.IsFreestCompletion.atomizes_Omega, Presentation.IsFreestCompletion.interpIso

**Reading.** `P.IsFreestCompletion Q`: `Q` presents a completion of `S`, freer or as free as
every completion of `S`. The semilattice spawned by `Ω(S)` with all non-empty sets of
constants as terms is a freest completion of `S`, and `Ω(S)` atomizes it. Every freest
completion of `S` is atomized by `Ω(S)`. Two freest completions are isomorphic by an
interpretation-preserving isomorphism.

**Correspondence.** *Encoded*: "the" freest completion is any `Q` with the property; the
theorem is stated both for the one that `Ω(S)` spawns and for an arbitrary one. In the
definition, the completions compared with `Q` have their carrier in the universe of `C`
(§4.11 of the guide); `IsFreestCompletion.freerOrAsFree` removes the restriction.

**Proof.** The paper's: every atom compatible with a completion of `S` is compatible with
`S`.

## Corollary 4.23 — the freest completion has the same compatible atoms
@head Cor 4.23 | Presentation.cor_4_23

**Paper.** "Let `S` be a semilattice over a set of constants `C` and let `M` be the freest
completion of `S`. Then, `Ω(M) = Ω(S)`."

**Lean.**

@lean Presentation.cor_4_23, Presentation.IsFreestCompletion.nrM_eq

**Reading.** If `Q` presents a freest completion of `S`, then `Ω(M) = Ω(S)`; hence also
`NR(M) = NR(S)`.

**Correspondence.** *Exact*.

## Proposition 4.25 — a chain of redundant atoms
@head Prop 4.25 | Presentation.prop_4_25

**Paper.** "Let `M` be an atomized semilattice over an infinite set of constants `C`. If `φ`
is redundant with `M` but not equal to a union of atoms non-redundant with `M`, then there is
an infinite ascending chain `φ = φ₀ < φ₁ < φ₂ < ⋯` of distinct redundant atoms with `M`."

**Lean.**

@lean AscendingChain, Presentation.prop_4_25, exists_redundantM_notUnionNR_narrower

**Reading.** `AscendingChain f`: `Uᶜ(f (i+1))` is strictly contained in `Uᶜ(f i)` for every
`i`, which is `f 0 < f 1 < ⋯` in the order of Def 3.1. If `φ ∈ R(M)` is not a union of atoms
of `NR(M)`, there is such a chain of atoms of `R(M)` starting at `φ`. The step: such a `φ`
has a strictly narrower atom with the same two properties.

**Correspondence.** *Exact*. The atoms of a strictly ascending chain are distinct. "Not equal
to a union of atoms non-redundant with `M`" is `¬ Reducible φ P.NRM`; since `φ` is redundant
it is not in `NR(M)`, so "different from `φ`" adds nothing.

**Proof.** The paper's; one atom is chosen at each step.

## Proposition 4.26 — a chain of terms
@head Prop 4.26 | Presentation.prop_4_26

**Paper.** "If `φ` is redundant with `M` but not equal to a union of atoms non-redundant with
`M`, there is an infinite ascending chain of terms of `T`, distinct in `M`, such that
`t₁ < t₂ < t₃ < ⋯`."

**Lean.**

@lean Presentation.prop_4_26, prop_4_26_theory

**Reading.** There is a sequence of terms with `ν_M(t_i) < ν_M(t_{i+1})` for every `i`.
Carrier-free: the terms can be taken finite, with `(t_i, t_{i+1})` positive and
`(t_{i+1}, t_i)` negative.

**Correspondence.** *Exact*; the sequence is indexed from `0`.

**Proof.** The paper's, from the chain of Prop 4.25.

## Corollary 4.27 — without ascending chains of terms
@head Cor 4.27 | Presentation.cor_4_27

**Paper.** "If there is no infinite ascending chain of terms of `T`, distinct in `M`,
`t₀ < t₁ < t₂ < ⋯`, every redundant atom with `M` is a union of atoms non-redundant with
`M`."

**Lean.**

@lean Presentation.AscendingChainCondition, Presentation.acc_iff_no_chain, Presentation.cor_4_27

**Reading.** `P.AscendingChainCondition`: there is no sequence of terms with
`ν_M(t_i) < ν_M(t_{i+1})` for all `i`. Equivalently, `M` has no infinite strictly ascending
sequence of elements, whatever the set of terms. Under it, every atom of `R(M)` is a union of
atoms of `NR(M)`.

**Correspondence.** *Exact*.

## Corollary 4.28 — the least atomization without ascending chains
@head Cor 4.28 | Presentation.cor_4_28

**Paper.** "Assume there is no infinite ascending chain of terms of `T`, distinct in `M`.
Then every atom `φ ∈ Ω(M)`, `φ ≠ ⊖_C`, is pinned by a finite term of `T`. Consequently,
`R(M) = WR(M)`, `NR(M) = NWR(M)`, and `NR(M)` is the least atomization of `M`." The paragraph
after it: the hypothesis "does not depend on `T`"; "every non-empty set `U` of constants has
a join in `M`, equal to `ν_M(u₀)` for some finite `u₀ ⊆ U`. Hence `M` is both finitely
generated and complete"; "both readings of `M` have the same compatible atoms and the same
atomizations".

**Lean.**

@lean Presentation.cor_4_28

@lean Presentation.exists_finite_join_of_acc, Presentation.complete_and_finitelyGenerated_of_acc, Presentation.readings_agree_of_acc

**Reading.** Under the hypothesis: every atom of `Ω(M)` other than `⊖_C` is pinned by a term
with finitely many constants; `R(M) = WR(M)`; `NR(M) = NWR(M)`; and `NR(M)` is the least
atomization. Second block: every non-empty set `U` of constants has a least upper bound,
which is the value of a finite term with constants in `U`; `M` is complete and finitely
generated (Defs 2.1, 2.2); and two presentations of `M` with the same constants, one with
finite terms and one with all non-empty sets as terms, have the same compatible atoms and the
same atomizations.

**Correspondence.** *Exact*. "Both readings of `M`" are two presentations of the same `M`
with the same constants. In `readings_agree_of_acc` the hypothesis that the terms of the
first are finite is not used, and is kept as `_hT₁`.

**Proof.** The paper's: a finite set of constants outside `Uᶜ(φ)` of maximal value pins `φ`;
then Prop 4.11, Cor 4.27, Prop 4.1 and Cor 4.10. The maximal value is obtained by dependent
choice.

## Proposition 4.29 — the atom of a chain
@head Prop 4.29 | Presentation.prop_4_29

**Paper.** "Let `S` be a finitely generated atomized semilattice over an infinite set of
constants `C`, and let `Φ` be a non-empty chain of atoms in `Ω(S)` with no greatest element,
for instance an infinite ascending chain `φ₀ < φ₁ < φ₂ < ⋯`. If
`U = ∩_{φ∈Φ} Uᶜ(φ) ≠ ∅`, then `ψ :< U` is in `Ω(S)` and is weakly redundant with `S`."

**Lean.**

@lean Presentation.prop_4_29, Presentation.prop_4_29_clauses, prop_4_29_ascending

**Reading.** The terms are finite; `Φ` is a non-empty set of atoms of `Ω(S)`, a chain for
the order of atoms; no atom of `Φ` has its upper constant segment contained in all the
others (`hno`); and the intersection `U` of the segments is non-empty. Then `ψ :< U` is in
`Ω(S)` and in `WR(S)`. `prop_4_29_clauses` separates what needs `hno`: compatibility, and
the fact that every duple discriminated by `ψ` is discriminated by an atom of `Φ`, hold for
every non-empty chain; weak redundancy needs that `U` is the segment of no atom of `Φ`.
`prop_4_29_ascending` is the case of a sequence `φ₀ < φ₁ < ⋯`.

**Correspondence.** *Exact*. A greatest element of `Φ` for the paper's order (Def 3.1) is an
atom of `Φ` with the smallest upper constant segment, which is how `hno` is written.

**Proof.** The paper's: the sets `C(t) ∩ Uᶜ(φ)`, `φ ∈ Φ`, are finite, non-empty and totally
ordered by inclusion, so there is a least one.

## Definition 4.30 — limit atom
@head Def 4.30 | LimitAtom

**Paper.** "A limit atom of `M` is an atom of `Ω(M)` whose upper constant segment is equal to
the non-empty intersection of the upper constant segments of the atoms of a non-empty chain
of atoms with no greatest element."

**Lean.**

@lean LimitAtom, LimitAtom.weaklyRedundantM

**Reading.** Carrier-free. `ψ ∈ Ω(M)`, and there is a non-empty set `Φ` of atoms of `Ω(M)`,
totally ordered by the inclusion of upper constant segments, none of whose segments is the
intersection, with `Uᶜ(ψ)` equal to the intersection. In a finitely generated semilattice a
limit atom is weakly redundant (Prop 4.29).

**Correspondence.** *Encoded* on one point: the chain is taken in `Ω(M)`, as in Prop 4.29;
the definition says "a chain of atoms". The intersection is
non-empty because it is `Uᶜ(ψ)`.

## Theorem 4.31 — redundant atoms of a finitely generated semilattice
@head Thm 4.31 | Presentation.thm_4_31

**Paper.** "Let `S` be a finitely generated atomized semilattice over an infinite set of
constants `C`. Every atom redundant with `S` is equal to a union of atoms non-redundant with
`S`."

**Lean.**

@lean Presentation.thm_4_31, thm_4_31_theory

**Reading.** If the terms are finite, every atom of `R(S)` is a union of atoms of `NR(S)`.

**Correspondence.** *Exact*.

**Proof.** The paper's, by transfinite recursion: if `φ` were not such a union, a strictly
ascending chain of atoms indexed by the ordinals below the successor cardinal of `2^|C|`
would be built (`atomChain`), with Prop 4.29 at the limit steps, and there are at most
`2^|C|` atoms. A second proof, from the theorem of Birkhoff and Frink, is under Rem 4.32.

## Remark 4.32 — the theorem of Birkhoff and Frink
@head Rem 4.32 | Presentation.IsClosedC, Presentation.rem_4_32_compatible_iff_closed, Presentation.rem_4_32_thm_4_31_birkhoffFrink
@kind exact

**Paper.** "Theorem 4.31 can also be proved from the theorem of Birkhoff and Frink that
every element of the lattice of subalgebras of an algebra with finitary operations, an
algebraic lattice, is a meet of completely meet-irreducible elements. … Call a set `F ⊆ C`
closed if `c ∈ F` whenever `S ⊨ (c ≤ t)` for a term `t` with `C(t) ⊆ F`. Since the terms of
`S` are finite, closedness is a closure property of finite character … For an atom `φ` write
`F_φ = C ∖ Uᶜ(φ)`. The atom `φ` discriminates `(t, s)` exactly when `C(s) ⊆ F_φ` and
`C(t) ⊄ F_φ`, so `φ ∈ Ω(S)` exactly when `F_φ` is closed, and every closed set other than `C`
is `F_φ` for a unique `φ ∈ Ω(S)`. Joins of atoms correspond to intersections,
`F_{▽_i φ_i} = ∩_i F_{φ_i}`, so `φ` is non-redundant with `S` exactly when `F_φ` is
completely meet-irreducible, that is, not an intersection of closed sets different from
`F_φ`. By the theorem of Birkhoff and Frink, `F_φ` is an intersection of completely
meet-irreducible closed sets `F_{ψ_i}`, so `φ = ▽_i ψ_i` with every `ψ_i` non-redundant with
`S`. In these terms, Proposition 4.29, used in the limit step of the proof above, says that
the union of a chain of closed sets is closed."

**Lean.**

@lean Presentation.IsClosedC, rem_4_32_discriminates_iff, Presentation.rem_4_32_compatible_iff_closed, Presentation.rem_4_32_existsUnique, rem_4_32_join, Presentation.IsCMIClosedC, Presentation.rem_4_32_nr_iff

@lean Presentation.closureC!sig, Presentation.closureC_isFinitary, Presentation.closureC_isCompactlyGenerated, Presentation.rem_4_32_birkhoffFrink, Presentation.rem_4_32_thm_4_31_birkhoffFrink, Presentation.rem_4_32_prop_4_29

**Reading.** First block, the dictionary. `P.IsClosedC F`: for every term whose constants are
in `F`, every constant below its value is in `F`. An atom discriminates `(X, Y)` exactly when
`Y ⊆ F_φ` and `X ⊄ F_φ`. `φ ∈ Ω(S)` if and only if `F_φ` is closed. A closed set other than
`C` is `F_φ` for exactly one `φ ∈ Ω(S)`. `F` of a join is the intersection.
`P.IsCMIClosedC F`: `F` is closed and belongs to every family of closed sets whose
intersection it is. When the terms are finite, `φ ∈ NR(S)` if and only if `F_φ` is
completely meet-irreducible. Second block, the proof. `P.closureC` is the closure operator whose closed
sets are the closed sets; when the terms are finite it is of finite character, and its
closed sets form a compactly generated complete lattice. Every closed set is an intersection
of completely meet-irreducible closed sets. Hence Thm 4.31. Last: the union of a chain of
closed sets is closed.

**Correspondence.** *Exact*, claim by claim. "The lattice of subalgebras of an algebra with
finitary operations" is not built: the closure operator takes the place of the algebra, and
"algebraic lattice" is "compactly generated complete lattice", the hypothesis under which the
decomposition theorem is proved (Part 6). `rem_4_32_thm_4_31_birkhoffFrink` does not use
`thm_4_31`: it is an independent proof. `rem_4_32_prop_4_29` is derived from Prop 4.29.
`rem_4_32_compatible_iff_closed` carries the hypothesis that the terms are finite, unused, as
`_hfin`.

## Proposition 4.33 — atoms of a completion of a finitely generated semilattice
@head Prop 4.33 | Presentation.prop_4_33

**Paper.** "Every atom of a completion of a finitely generated semilattice `S` is obtainable
as a join of the non-redundant atoms of `S`." In its proof: "since `Ω(S)` atomizes `S`, `S`
itself is atomized by `NR(S)`, Proposition 4.1."

**Lean.**

@lean Presentation.prop_4_33, Presentation.prop_4_33_atomizes

**Reading.** If the terms of `S` are finite and `M` is a completion of `S`, every atom
compatible with `M` is a union of atoms of `NR(S)`. And `NR(S)` atomizes `S`.

**Correspondence.** *Exact*; "an atom of a completion" is an atom compatible with it.

**Proof.** The paper's: Prop 4.19 (2) and Thm 4.31.

## Proposition 4.34 — coinfinite atoms
@head Prop 4.34 | Presentation.prop_4_34

**Paper.** "Let `φ` be a coinfinite atom compatible with `M`. Then either `φ` is weakly
redundant or there exists `t ∈ T` such that for every `c ∈ C ∖ Uᶜ(φ)`, `c ≤ t`."

**Lean.**

@lean Presentation.prop_4_34, prop_4_34_theory

**Reading.** As stated: `φ ∈ WR(M)`, or some term `t` has every constant outside `Uᶜ(φ)`
below its value.

**Correspondence.** *Exact*.

**Proof.** The paper's, by crossing the duple `(c, T_φ)` in the freest completion of `M`
(Thm 4.22) and Prop 3.11.

## Proposition 4.35 — coinfinite atoms of `F_C(R)`
@head Prop 4.35 | Presentation.prop_4_35

**Paper.** "Let `C` be a set of constants and let `R` be a finite set of finite duples over
`C`. Let `M = F_C(R)`. If `φ` is a coinfinite atom compatible with `M`, it is weakly
redundant with `M`."

**Lean.**

@lean Presentation.prop_4_35, prop_4_35_theory

**Reading.** The terms of `M` are the finite non-empty sets of constants; `R` is a list of
finitely generated duples; `M` is atomized by a set `A` that is freest for `R`. Then every
coinfinite atom of `Ω(M)` is in `WR(M)`.

**Correspondence.** *Encoded*: "`M = F_C(R)`" is the pair of hypotheses `hT` and `hA`, as in
Cor 4.17.

**Proof.** The paper's, with the two-element semilattice in which one constant is `1` and
the others are `0`.

## Proposition 4.37 — cofinite atoms
@head Prop 4.37 | Presentation.prop_4_37_1, Presentation.prop_4_37_2

**Paper.** "(1) If a cofinite atom in `Ω(M)` is weakly redundant with `M`, then it is
redundant. (2) An atom weakly redundant with `M` that is non-redundant with `M` is
coinfinite."

**Lean.**

@lean Presentation.prop_4_37_1, Presentation.prop_4_37_2

**Reading.** As stated.

**Correspondence.** *Exact*; in (1) the hypothesis `φ ∈ Ω(M)` is not used and is kept as
`_hφ`.

## Corollary 4.38 — non-redundant cofinite atoms are in every atomization
@head Cor 4.38 | Presentation.cor_4_38

**Paper.** "If `φ ∈ Ω(M)` is non-redundant and cofinite, then `φ ∈ A` for any atomization `A`
of `M`."

**Lean.**

@lean Presentation.cor_4_38, cor_4_38_theory

**Reading.** As stated.

**Correspondence.** *Exact*.

**Proof.** The paper's: Prop 4.37 (1) and Cor 4.10.

## Prose of Section 4

**After Def 4.7.** "The zero atom `⊖_C` discriminates no duple, so it is weakly redundant
with `M` if and only if … `⊖_C` is redundant with `M` … this happens if and only if `M` has
no least element."

@lean Presentation.zero_mem_WRM_iff_mem_RM, Presentation.zero_mem_NRM_iff_exists_least

**After Def 4.2.** Pinning terms "always exist in complete semilattices".

@lean Presentation.fullPin_pins_of_isComplete
