# Part 1 — The definitions of Section 2

Definitions 2.1–2.10, 2.15 and 2.16. Remarks 2.11 and 2.12 and the results of §2 are in
Part 2. The definitions of §3 and §4 are in Parts 3 and 4, next to the results that use them.

Every statement of the library lives in one of two settings, described in §4.1 of the guide.
*For a semilattice*: a type `M` with a join (`[SemilatticeSup M]`), a type of constants `C`,
and `P : Presentation C M`, which is "`M` is a semilattice over `C` with terms `T`"
(Def 2.6). *Carrier-free*: a set of terms `T : TermSet C` and a set of atoms
`A : Set (Atom C)`, with no semilattice in sight; the semilattice is the one that `A` spawns
(Prop 2.21).

---

## Definition 2.1 — finitely generated semilattice
@head Def 2.1 | Presentation.FinitelyGenerated, TermSet.IsFinitary

**Paper.** "Let `M` be a semilattice defined over a set of constants `C`. We say that `M` is
*finitely generated* over `C` if every element of `M` can be written as a join of a finite
number of elements of `C`."

**Lean.**

@lean Presentation.FinitelyGenerated, TermSet.IsFinitary, TermSet.mem_of_finite_of_nonempty, Presentation.finitelyGenerated_of_isFinitary

**Reading.** `P.FinitelyGenerated`: every element `x` of `M` is the value `ν_M(t)` of a term
`t` with finitely many constants. `T.IsFinitary`: every term of `T` is a finite set.

**Correspondence.** *Encoded.* "A join of a finite number of elements of `C`" is the value of
a finite term: by Def 2.6 the value of a term is the join of its constants.
`TermSet.IsFinitary` is not Def 2.1 but the convention that opens §4: "whenever we say that a
semilattice `M` over a set of constants `C` is finitely generated, we are assuming that its
set of terms `T` is the set of finite subsets of `C`". A set of terms contains every finite
non-empty set of constants (`mem_of_finite_of_nonempty`), so "every term is finite" says that
`T` is exactly the set of finite non-empty subsets. A semilattice with such a set of terms is
finitely generated (`finitelyGenerated_of_isFinitary`). The results of §4 on finitely
generated semilattices take `T.IsFinitary` as their hypothesis.

## Definition 2.2 — complete semilattice
@head Def 2.2 | Presentation.Complete, TermSet.IsComplete

**Paper.** "We say that `M` is *complete* if the join of any non-empty subset of elements of
`C` is an element in `M`."

**Lean.**

@lean Presentation.Complete, TermSet.IsComplete, Presentation.complete_of_isComplete

**Reading.** `P.Complete`: every non-empty set `X` of constants has a least upper bound in
`M` (`P.constM '' X` is the set of the interpretations of the constants of `X`).
`T.IsComplete`: every non-empty set of constants is a term.

**Correspondence.** *Exact* for `Complete`. `TermSet.IsComplete` is the second convention of
§4: "whenever we say that `M` is complete, we are assuming that its set of terms `T` is the
set of all non-empty subsets of `C`". A semilattice with such a set of terms is complete
(`complete_of_isComplete`), since every term has a value.

## Definition 2.3 — the freest finitely generated semilattice `F_C(∅)`
@head Def 2.3 | TermSet.fin

**Paper.** "The freest (finitely generated) semilattice over `C`, denoted `F_C(∅)`, is the
semilattice that has one different element per each element of `C`, together with every
finite idempotent summation of elements of `C`. Therefore, it is the set of all finite
non-empty subsets of `C`."

**Lean.**

@lean TermSet.fin, Free, Free.constants_sup

**Reading.** `TermSet.fin C` is the set of terms whose members are the finite non-empty
subsets of `C`. `Free T` is the type of the terms of `T`; it is a semilattice whose join is
the union (`constants_sup`). So `F_C(∅)` is `Free (TermSet.fin C)`.

**Correspondence.** *Encoded*: the paper's last sentence is taken as the definition. The
three remaining fields of `TermSet.fin` are the proofs that singletons are finite non-empty
sets, that the union of two such sets is one, and that they are non-empty.

## Definition 2.4 — the freest complete semilattice `F̃_C(∅)`
@head Def 2.4 | TermSet.all

**Paper.** "The freest complete semilattice over `C`, denoted `F̃_C(∅)`, is the semilattice
that has one different element per each element of `C`, together with every (finite and
infinite) idempotent summation of elements of `C`. Therefore, it is the set of all non-empty
subsets of `C`."

**Lean.**

@lean TermSet.all

**Reading.** The set of terms whose members are all the non-empty subsets of `C`;
`F̃_C(∅)` is `Free (TermSet.all C)`, with union as join.

**Correspondence.** *Encoded*, as Def 2.3.

## Definition 2.5 — set of terms, `F_{C;T}(∅)`, `C(t)`
@head Def 2.5 | TermSet, Free, Free.constants

**Paper.** "Let `C` be a set of constants and let `T` be a set of non-empty subsets of `C`
such that `{c} ∈ T`, for all `c ∈ C`. Assume that `T` is closed under finite unions, thus it
is a semilattice. We can view it as a semilattice over `C` where the join is the set union.
We denote it by `F_{C;T}(∅)`, and we say `F_{C;T}(∅)` is the *freest semilattice over `C`
with terms `T`*. We say that `T` is a *set of terms*, and an element `t ∈ T` is implicitly
seen as the element `t ∈ F_{C;T}(∅)`. We then use the notation `C(t)` to refer to the set of
constants mentioned in `t`."

**Lean.**

@lean TermSet, Free, Free.constants, Free.const

**Reading.** A `TermSet C` is a predicate `mem` on sets of constants ("`X` is a term") that
holds for every singleton, is closed under the union of two sets, and holds only for
non-empty sets. `Free T` is the type of the sets satisfying it: this is `F_{C;T}(∅)`.
`t.constants` is `C(t)`, the set itself. `Free.const T c` is the term `{c}`.

**Correspondence.** *Exact*. A set of subsets is given by its membership predicate, and
"closed under finite unions" is closure under the union of two terms, the empty union being
excluded by non-emptiness. That the join is the union is `Free.constants_sup` (Def 2.3).

## Definition 2.6 — a set of terms for `M`
@head Def 2.6 | Presentation, Presentation.constM

**Paper.** "Let `M` be a semilattice over a set of constants `C`. Let `T` be a set of
non-empty subsets of `C` closed under finite unions such that `{c} ∈ T`, for all `c ∈ C`. We
say that `T` is a *set of terms* for `M` if every element of `M` can be expressed as the join
of constants in `t` for some `t ∈ T`; and for every `t ∈ T`, the join of the constants in `t`
is well-defined in `M`. The elements of `T` are then referred to as *admissible terms* or
just *terms* of `M`." The prose after it introduces `ν_{M;T} : F_{C;T}(∅) → M`, which sends a
term to the join in `M` of its constants.

**Lean.**

@lean Presentation, Presentation.constM

**Reading.** A `Presentation C M` consists of a set of terms `T`, a map `nu` from the terms
to `M`, and two properties: for every term `t`, `nu t` is the least upper bound in `M` of the
interpretations of the constants of `t`; and `nu` is surjective. The interpretation of a
constant `c` is `P.constM c`, the value of the term `{c}`.

**Correspondence.** *Encoded*. The paper's "semilattice `M` over `C` with terms `T`" is one
object, `P : Presentation C M`: the semilattice `M`, the set of terms `P.T`, and the natural
map `ν_M = P.nu`. "The join of the constants in `t` is well-defined in `M`" is `nu_isLUB`
(the join exists, and it is `nu t`); "every element of `M` can be expressed as the join of
constants in `t` for some `t ∈ T`" is `nu_surjective`. That "`M` is a semilattice over `C`"
(a map from `C` to `M`) is not a separate datum: it is `constM`. Constants need not have
different interpretations.

## Definition 2.7 — duples
@head Def 2.7 | IsDupleOver, IsDupleOf, IsFGDuple

**Paper.** "A *duple* over a constant set `C` is an ordered pair of elements `r = (r_L, r_R)`
of `F̃_C(∅)`. If `M` is a semilattice over `C` with terms `T`, a *duple of `M`* is an ordered
pair `r = (r_L, r_R)` of elements of `F_{C;T}(∅)`. We consider positive and negative duples,
`r⁺` and `r⁻`, where we say `M ⊨ r⁺` if `M ⊨ (ν_M(r_L) ≤ ν_M(r_R))`; and `M ⊨ r⁻`
otherwise. If `r_L, r_R ∈ F_C(∅)` we say that `r` is a *finitely generated* duple. Note that
if `M` is any semilattice over `C` with terms `T` and `r` is a finitely generated duple, it
is always the case that `r_L, r_R ∈ F_{C;T}(∅)`, so `r` is a duple of `M`."

**Lean.**

@lean Duple, IsDupleOver, IsDupleOf, IsFGDuple, IsFGDuple.isDupleOf, Presentation.posTh, Presentation.negTh

**Reading.** A `Duple C` is a pair of sets of constants. It is a duple over `C` if both sets
are non-empty, a duple of `T` if both are terms of `T`, and finitely generated if both are
finite and non-empty. A finitely generated duple is a duple of every set of terms. `P.posTh`
is the set of the duples `r` of `M` with `ν_M(r_L) ≤ ν_M(r_R)`, and `P.negTh` the set of the
duples of `M` that are not in it.

**Correspondence.** *Encoded*. A duple is a pair of sets with the conditions as predicates,
rather than a pair of elements of `F̃_C(∅)`; so `r_L` is `r.1` and `r_R` is `r.2`.
"`M ⊨ r⁺`" is `r ∈ P.posTh` and "`M ⊨ r⁻`" is `r ∈ P.negTh`; these two sets are `Th₀⁺(M)` and
`Th₀⁻(M)` of Def 3.8. The final note is `IsFGDuple.isDupleOf`.

## Definition 2.8 — interpretation-preserving homomorphism
@head Def 2.8 | InterpHom, InterpHom.map_nu_of_subset

**Paper.** "Let `M` and `N` be semilattices over a set of constants `C`, and let `T` and `T′`
be sets of terms for `M` and `N` respectively, with `T ⊆ T′`. A semilattice homomorphism
`f : M → N` is *interpretation-preserving* if `f(ν_M(t)) = ν_N(t)` for every `t ∈ T`."

**Lean.**

@lean InterpHom, InterpHom.map_nu_of_subset, InterpHom.map_const, Presentation.InterpIso

**Reading.** An `InterpHom P Q` is a map `M → N` that preserves joins and sends `ν_M(X)` to
`ν_N(X)` for every set of constants `X` that is a term of both. If every term of `M` is a
term of `N`, it sends `ν_M(t)` to `ν_N(t)` for every term `t` of `M`. In any case it sends
constants to constants. `InterpIso P Q`: there are interpretation-preserving homomorphisms in
both directions, inverse to each other.

**Correspondence.** *Encoded*. The homomorphism and its property are one structure. The
hypothesis `T ⊆ T′` is not part of it: preservation is asked for the common terms, which are
all the terms of `M` when `T ⊆ T′` (`map_nu_of_subset`). This lets the same structure serve
when the two sets of terms are equal (Prop 2.21, Thm 2.22) and when they are not (Def 2.9).
`InterpIso` is the "interpretation-preserving isomorphism" of Prop 2.21, Cor 3.21 and
Thm 4.22.

## Definition 2.9 — completion
@head Def 2.9 | InterpHom.IsCompletion, Presentation.HasCompletion

**Paper.** "Let `S` be a semilattice over a constant set `C` with terms `T`. We say that a
complete semilattice `M` over `C` is a *completion of `S`* if there is an injective,
interpretation-preserving semilattice homomorphism `i : S → M`, Definition 2.8, where `M` has
as terms all non-empty subsets of `C`."

**Lean.**

@lean InterpHom.IsCompletion, InterpHom.IsCompletion.complete, InterpHom.IsCompletion.subset, Presentation.HasCompletion

**Reading.** An interpretation-preserving homomorphism `f` from `S` (presented by `P`) to `M`
(presented by `Q`) is a completion if it is injective and every non-empty set of constants is
a term of `M`. Then `M` is complete, and every term of `S` is a term of `M`.
`P.HasCompletion Q`: such an `f` exists, that is, `M` is a completion of `S`.

**Correspondence.** *Exact*: the two fields are "injective" and "`M` has as terms all
non-empty subsets of `C`"; "interpretation-preserving semilattice homomorphism" is the type of
`f`. "A complete semilattice `M`" is not a field because it follows (`IsCompletion.complete`),
and so does the `T ⊆ T′` of Def 2.8 (`IsCompletion.subset`).

## Definition 2.10 — atomized semilattice
@head Def 2.10 | SpelledAxioms, Atomizes

**Paper.** "An *atomized semilattice* `M` over a set of constants `C` with terms `T` is a
semilattice `(M, ⊙)` over `C` with terms `T` (whose elements are called *regular elements*)
together with a set of special elements, called *atoms*, such that the partial order relation
in `M` can be extended to include the atoms and such that the following axioms are satisfied.
(AS1) `∀φ ∃c : (c ∈ C) ∧ (φ < c)`; (AS2) `∀φ ∀a, (a ≰ φ)`;
(AS3) `∀a ∀b (a ≤ b ⇔ ¬∃φ : ((φ < a) ∧ (φ ≮ b)))`;
(AS4) `∀φ ∀t ∈ T ((φ < ν_M(t)) ⇔ (∃c ∈ C(t) : φ < ν_M(c)))`;
(AS5) `∀φ ∀ψ (∀c ∈ C ((φ < c) ⇔ (ψ < c)) ⇒ (φ = ψ))`; (AS6) `∀a ∃φ : (φ < a)`."
Notation: `L^a_M(b)`, the lower atomic segment of `b`, is the set of atoms `φ` with
`M ⊨ (φ < b)`; `Uᶜ(φ)`, the upper constant segment of `φ`, is the set of constants `c` with
`M ⊨ (φ < c)`; `φ :< U` is the atom with `Uᶜ(φ) = U`, "which by (AS5) is enough to fully
characterize the atom".

**Lean.**

@lean SpelledAxioms, Atomizes, atOrder, Spawns, atomizes_iff_exists_spelledAxioms, Presentation.lo, Presentation.La

**Reading.** `SpelledAxioms P A lo`: for the set of atoms `A` and a relation `lo φ x`
("`φ < x`") between atoms and elements of `M`, the axioms hold as the paper writes them, with
two clauses that tie them to the notation: `lo_const` (`φ < c` exactly for the constants `c`
of `Uᶜ(φ)`) and `extends_le` (`φ < a ≤ b` implies `φ < b`). `Atomizes P A`: (`as3`) for all
terms `t`, `s`, `ν_M(t) ≤ ν_M(s)` if and only if every atom of `A` lower than `t` is lower
than `s`; (`as6`) every term has an atom of `A` lower than it. Here "lower than a term" is
Def 2.15: `Uᶜ(φ) ∩ C(t) ≠ ∅`. The two are equivalent
(`atomizes_iff_exists_spelledAxioms`). `P.lo φ x` is "`φ < x`" for an element `x`: `x` is the
value of a term `φ` is lower than. `P.La A x` is `L^a_M(x)` relative to `A`.

**Correspondence.** *Encoded*; this is the main change of representation of the library
(§4.2 of the guide). An atom is its upper constant segment: `Atom C` is the type of the
non-empty sets of constants (Def 2.15). So (AS1) and (AS5) hold by construction, and (AS2) by
typing, atoms and elements being of different types. "`M` is atomized by `A`" is
`Atomizes P A`, which keeps the two axioms that constrain `A`, (AS3) and (AS6), stated on
terms, with (AS4) built into the relation `<` between atoms and terms. `SpelledAxioms` is the
definition as the paper writes it, and the equivalence theorem is what entitles the library
to use the short form. In `SpelledAxioms`, (AS3) is written with `∀ φ, φ < x → φ < y` for
`¬∃φ (φ < x ∧ φ ≮ y)`.

**Instance.** Prop 2.18: the atoms `ψ_c :< {c}` atomize `F_{C;T}(∅)`.

## Definition 2.15 — the atom `φ :< U`; discrimination
@head Def 2.15 | Atom, Atom.ofUc, Atom.loSet, Discriminates

**Paper.** "Let `U` be a non-empty subset of a set of constants `C`. The *atom over `C` with
upper constant segment `U`*, denoted `φ :< U`, is the atom `φ` with `Uᶜ(φ) = U`. For a term
`t` over `C` we write `φ < t` if `U ∩ C(t) ≠ ∅`, and `φ ≮ t` otherwise. We say that `φ`
*discriminates* a pair of terms `(t, s)` if `φ < t` and `φ ≮ s`."

**Lean.**

@lean Atom, Atom.Uc, Atom.ofUc, Atom.loSet, Free.lo, Discriminates, Atom.single, Atom.zero

**Reading.** An atom over `C` is a non-empty set of constants; `φ.Uc` is that set, and
`Atom.ofUc U hU` is the atom `φ :< U`. `φ.loSet X` ("`φ < X`") says that `X` meets `Uᶜ(φ)`;
for a term `t` it is `Free.lo φ t`. `φ` discriminates the duple `r` if it is lower than `r_L`
and not lower than `r_R`. Two atoms have names: `Atom.single c` is `ψ_c :< {c}`, and
`Atom.zero C` is the zero atom `⊖_C :< C`.

**Correspondence.** *Exact*. `loSet` is stated for any set of constants, so that it applies
to both sides of a duple whatever the set of terms. `⊖_C` needs `C` non-empty, which is why
the statements that mention it carry `[Nonempty C]` (§4.9 of the guide).

## Definition 2.16 — compatible atoms, `Ω(M)`
@head Def 2.16 | Compatible, Presentation.Omega, Omega

**Paper.** "Let `M` be a semilattice over `C` with terms `T`. We say that an atom `φ` over
`C` is *compatible with `M`* or just that `φ` is in `M`, written `φ ∈ M`, if every duple of
`M` discriminated by `φ` is negative in `M`. We denote the set of all atoms compatible with
`M` by `Ω(M)`."

**Lean.**

@lean Compatible, Presentation.Omega, posTh, Omega

**Reading.** `Compatible Th φ`: for every duple `r` of the set `Th`, if `φ` is lower than
`r_L` then it is lower than `r_R`; that is, `φ` discriminates no duple of `Th`. `P.Omega` is
the set of the atoms compatible with the positive duples of `M`. Carrier-free, `posTh T A` is
the set of the duples `(t, s)` of `T` such that every atom of `A` lower than `t` is lower
than `s`, and `Omega T A` the set of the atoms compatible with it.

**Correspondence.** *Exact*, in contrapositive form: "every duple of `M` discriminated by `φ`
is negative" is "`φ` discriminates no positive duple of `M`". The carrier-free `Omega T A` is
`Ω(M)` for the semilattice that `A` spawns; when `A` atomizes `M` the two coincide
(`Atomizes.Omega_eq`).
