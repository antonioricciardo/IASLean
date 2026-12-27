# Part 3 — Section 3: freedom and full crossing

The 27 numbered items of §3, with the prose around Theorem 3.26 that defines `θ_R` and
`h_R`. What §3 says about the ascending chain is in Part 5.

Notation in force. Most of §3 is carrier-free (§4.1 of the guide): an atomized semilattice
`M` with terms `T` is given by a set of atoms `A : Set (Atom C)` and `T : TermSet C`. Then
`Th₀⁺(M)` is `posTh T A`, `Th₀⁻(M)` is `negTh T A`, `L^a_M(X)` is `La A X`, `Ω(M)` is
`Omega T A`, and "`A` satisfies (AS6)" is `Spawns T A`. The semilattice itself is
`spawned T A` (Prop 2.21), whose positive duples are `posTh T A`. From Def 3.22 on the
statements are about a semilattice `M`, `P : Presentation C M`, as in Part 2.

---

## Definition 3.1 — wider
@head Def 3.1 | Atom.Wider

**Paper.** "Let `φ` and `ψ` be two atoms. We say that `φ` is *wider* than `ψ`, denoted
`φ < ψ`, if `Uᶜ(φ) ⊋ Uᶜ(ψ)`."

**Lean.**

@lean Atom.Wider, Atom.le_iff_Uc_subset

**Reading.** `Atom.Wider φ ψ`: `Uᶜ(ψ)` is strictly contained in `Uᶜ(φ)`. Atoms also carry an
order, `ψ ≤ φ` if `Uᶜ(ψ) ⊆ Uᶜ(φ)`.

**Correspondence.** *Exact*. Note the direction: the paper writes `φ < ψ` when `φ` is wider,
while Lean's order on atoms is the inclusion of upper constant segments, so "`φ` is wider or
equal to `ψ`" is `ψ ≤ φ` (§4.5 of the guide). The statements below use `Wider` or the
inclusion of segments explicitly.

## Definition 3.2 — join of atoms
@head Def 3.2 | Atom.join, Atom.iJoin

**Paper.** "The *join* of `φ` and `ψ`, denoted by `φ ▽ ψ`, is the atom with upper constant
segment `Uᶜ(φ ▽ ψ) = Uᶜ(φ) ∪ Uᶜ(ψ)`. More generally, if `φ_i`, `i ∈ I`, are atoms with
`I ≠ ∅`, `▽_{i∈I} φ_i` is the atom with upper constant segment `∪_{i∈I} Uᶜ(φ_i)`."

**Lean.**

@lean Atom.join, Atom.iJoin!sig, Atom.iJoin_Uc, Atom.sJoin!sig, Atom.sJoin_Uc

**Reading.** `φ ⊔ ψ` (`Atom.join`) has upper constant segment `Uᶜ(φ) ∪ Uᶜ(ψ)`. For a family
indexed by a non-empty type, `Atom.iJoin f` has the union of the segments; for a non-empty
set `S` of atoms, `Atom.sJoin S` likewise.

**Correspondence.** *Exact*. `I ≠ ∅` is `[Nonempty ι]`, or the hypothesis `hS : S.Nonempty`.

## Proposition 3.3 — properties of the join
@head Prop 3.3 | prop_3_3_1, prop_3_3_2, prop_3_3_3, prop_3_3_4, prop_3_3_5

**Paper.** "Let `x` be a term over a set of constants `C` and let `φ`, `ψ` and `φ_i`,
`i ∈ I`, `I ≠ ∅`, be atoms over `C`, with `<` read as in Definition 2.15. Then, (1) `▽` is
idempotent, commutative and associative; (2) `φ < x ⇒ (φ ▽ ψ) < x`; (3)
`(▽_{i∈I} φ_i < x) ⇔ (∃i ∈ I : φ_i < x)`; (4) `(φ ▽ ψ < x) ∧ (φ ≮ x) ⇒ (ψ < x)`; (5) `φ` is
wider or equal to `ψ` if and only if `φ = φ ▽ ψ`."

**Lean.**

@lean prop_3_3_1, prop_3_3_2, prop_3_3_3, prop_3_3_4, prop_3_3_5

**Reading.** (1) `φ ⊔ φ = φ`, `φ ⊔ ψ = ψ ⊔ φ`, `(φ ⊔ ψ) ⊔ χ = φ ⊔ (ψ ⊔ χ)`. (2)–(4) are
stated for a set of constants `X` and the relation `loSet` of Def 2.15. (5)
`Uᶜ(ψ) ⊆ Uᶜ(φ)` if and only if `φ = φ ⊔ ψ`.

**Correspondence.** *Exact*; the term `x` is its set of constants `X`, and nothing depends on
`X` being a term, so (2)–(4) hold for every set.

## Corollary 3.4 — joins of compatible atoms are compatible
@head Cor 3.4 | cor_3_4

**Paper.** "Let `M` be an atomized semilattice over `C` and let `{ψ_i}_{i∈I}`, `I ≠ ∅`, be a
set of atoms compatible with `M`. Then `▽_i ψ_i` is compatible with `M`."

**Lean.**

@lean cor_3_4, cor_3_4_pair, cor_3_4_sJoin

**Reading.** If every atom of a non-empty family is compatible with a set of duples `Th`, so
is their join; the same for two atoms and for a non-empty set of atoms.

**Correspondence.** *Stronger*: `Th` is any set of duples. The paper's statement is the case
`Th = Th₀⁺(M)` (Def 2.16); `M` need not be atomized.

## Definition 3.5 — freer or as free
@head Def 3.5 | FreerHom, FreerOrAsFree

**Paper.** "Let `M` and `N` be two semilattices over a set of constants `C` with terms `T`.
We say that `M` is *freer or as free* as `N` if there is a surjective,
interpretation-preserving homomorphism `f : M → N`, Definition 2.8."

**Lean.**

@lean FreerHom, FreerOrAsFree

**Reading.** A `FreerHom P Q` is an interpretation-preserving homomorphism (Def 2.8) that is
surjective. `FreerOrAsFree P Q`: one exists.

**Correspondence.** *Exact*. That the two semilattices have the same terms is a hypothesis
of the statements that use the definition (`hT : P.T = Q.T` in Prop 3.6).

## Proposition 3.6 — characterization of freedom
@head Prop 3.6 | prop_3_6

**Paper.** "Let `M` and `N` be two semilattices over `C` with equal sets of terms `T`. Then,
`M` is freer or as free as `N` if and only if for every duple `r` of `M`,
`N ⊨ r⁻ ⇒ M ⊨ r⁻`."

**Lean.**

@lean prop_3_6

**Reading.** If `M` and `N` have the same terms: `M` is freer or as free as `N` if and only
if every duple of `T` that is negative in `N` is negative in `M`.

**Correspondence.** *Exact*.

**Proof.** The paper's.

## Definition 3.7 — discriminant
@head Def 3.7 | dis, disSet

**Paper.** "The *discriminant* of a duple `r = (r_L, r_R)` of `M` is the set
`dis_M(r) = L^a_M(r_L) ∖ L^a_M(r_R)`. If `R` is a set of duples of `M`, the discriminant of
`R` is the set `dis_M(R) = ∪_{r∈R} dis_M(r)`."

**Lean.**

@lean dis, disSet

**Reading.** For a set of atoms `A`: the atoms of `A` lower than `r_L` and not lower than
`r_R`; and the union over the duples of `R`.

**Correspondence.** *Exact*, carrier-free: `M` is the semilattice atomized by `A`.

## Definition 3.8 — theories
@head Def 3.8 | posTh, negTh, Presentation.posTh, Presentation.negTh

**Paper.** "The *theory of `M`*, `Th₀(M)`, is the set of duples of `M` satisfied by `M`, that
is, `Th₀(M) = Th₀⁺(M) ∪ Th₀⁻(M)`, where the *positive and negative theories of `M`*,
`Th₀⁺(M)` and `Th₀⁻(M)`, are respectively the sets of positive and negative duples satisfied
by `M`."

**Lean.**

@lean Presentation.posTh, Presentation.negTh, posTh, negTh, Atomizes.posTh_eq

**Reading.** For a semilattice: `P.posTh` is the set of the duples `r` of `M` with
`ν_M(r_L) ≤ ν_M(r_R)`, `P.negTh` the set of the other duples of `M`. Carrier-free:
`posTh T A` is the set of the duples `(t, s)` of `T` such that every atom of `A` lower than
`t` is lower than `s`, and `negTh T A` the set of the other duples of `T`. If `A` atomizes
`M`, the two positive theories are equal.

**Correspondence.** *Exact*. `Th₀(M)` itself has no name: every statement is about one of the
two halves. A positive duple is recorded without its sign, as a member of `posTh`.

## Proposition 3.9 — theories of a sum
@head Prop 3.9 | prop_3_9_1, prop_3_9_2

**Paper.** "Let `M` and `N` be two models over `C` with terms `T` and atomized by respective
sets of atoms `A` and `B`. Then, `Th₀⁺(M + N) = Th₀⁺(M) ∩ Th₀⁺(N)` and
`Th₀⁻(M + N) = Th₀⁻(M) ∪ Th₀⁻(N)`."

**Lean.**

@lean prop_3_9_1, prop_3_9_2

**Reading.** The positive theory of `A ∪ B` is the intersection of those of `A` and `B`; its
negative theory is the union.

**Correspondence.** *Encoded*: `M + N` is the semilattice atomized by `A ∪ B`.

## Definition 3.10 — full crossing of a duple
@head Def 3.10 | fullCross

**Paper.** "Assume that `M` is atomized by `A`. The *full crossing of `r` in `M`*, denoted
`□_r M`, is the model with the same terms as `M` and atomized by `(A ∖ H) ∪ (H ▽ B)`, where
`H = dis_M(r)`, `B = L^a_M(r_R)` and `H ▽ B = {φ ▽ ψ : (φ ∈ H) ∧ (ψ ∈ B)}`."

**Lean.**

@lean joinSet, fullCross

**Reading.** `joinSet H B` is the set of the joins `φ ⊔ ψ`, `φ ∈ H`, `ψ ∈ B`.
`fullCross A r` is `(A ∖ dis A r) ∪ joinSet (dis A r) (La A r_R)`.

**Correspondence.** *Encoded*: the full crossing is the set of atoms; "the model atomized by"
it is the semilattice it spawns with the same terms.

## Proposition 3.11 — logical consequences of a full crossing
@head Prop 3.11 | prop_3_11

**Paper.** "Let `r = (r_L, r_R)` and `s = (s_L, s_R)` be duples of `M`. If `M ⊨ s⁻` and
`□_r M ⊨ s⁺`, then `M ⊨ ((s_L ≤ s_R ⊙ r_L) ∧ (r_R ≤ s_R))`."

**Lean.**

@lean prop_3_11

**Reading.** For duples `r`, `s` of `T`: if `s` is negative for `A` and positive for the full
crossing of `r` in `A`, then `(s_L, s_R ∪ r_L)` and `(r_R, s_R)` are positive for `A`.

**Correspondence.** *Exact*; the term `s_R ⊙ r_L` is the union of the two sets of constants.

**Proof.** The paper's.

## Definition 3.12 — the freest model `F_{C;T}(R)`
@head Def 3.12 | IsFreest

**Paper.** "Let `R` be a set of duples of elements in `T`. Then, `F_{C;T}(R)` denotes the
freest semilattice over `C` with terms `T` that models `R⁺`. Similarly, `F_C(R)` and
`F̃_C(R)` respectively denote the freest finitely-generated and complete semilattices that
model `R⁺`."

**Lean.**

@lean IsFreest

**Reading.** `IsFreest T R A`: every duple of `R` is positive for `A`, and the positive
theory of `A` is contained in that of every set of atoms `B` for which the duples of `R` are
positive.

**Correspondence.** *Encoded*: "the semilattice atomized by `A` is `F_{C;T}(R)`" is a
property of `A` (§4.7 of the guide). "Freest" is read through Prop 3.6: `M` is freer or as
free as `N` when `Th₀⁺(M) ⊆ Th₀⁺(N)`. Existence and uniqueness are Cor 3.21 (1). `F_C(R)` and
`F̃_C(R)` are the cases `T = TermSet.fin C` and `T = TermSet.all C`.

## Theorem 3.13 — the full crossing is the freest model
@head Thm 3.13 | thm_3_13

**Paper.** "Let `M` be an atomized semilattice over a set of constants `C` with terms `T` and
let `r` be a duple of `M`. The full crossing of `r` in `M` is the freest model of
`Th₀⁺(M) ∪ r⁺` with terms `T`, `□_r M = F_{C;T}(Th₀⁺(M) ∪ {r})`."

**Lean.**

@lean thm_3_13

**Reading.** For a duple `r` of `T`: the full crossing of `r` in `A` is freest for
`{r} ∪ posTh T A`.

**Correspondence.** *Exact*, with Def 3.12 as encoded there.

**Proof.** The paper's, through Prop 3.11.

## Corollary 3.14 — cardinality of the atomization after a crossing
@head Cor 3.14 | cor_3_14

**Paper.** "Let `M` be atomized by an atomization `A` with `|A| = κ` an infinite cardinal.
Let `r` be any duple of `M`. Then `F_{C;T}(Th₀⁺(M) ∪ {r})` admits an atomization of
cardinality at most `κ`."

**Lean.**

@lean cor_3_14

**Reading.** If `A` is infinite, the full crossing of `r` in `A` has at most as many atoms
as `A`.

**Correspondence.** *Encoded*: the atomization "admitted" is the full crossing, which
atomizes `F_{C;T}(Th₀⁺(M) ∪ {r})` by Thm 3.13.

## Corollary 3.15 — commutativity of full crossing
@head Cor 3.15 | cor_3_15

**Paper.** "The full crossing operation over a finite set of duples is commutative. More
concretely, although the resulting atomizations may be different, the resulting semilattice
is independent of the order of crossings."

**Lean.**

@lean cor_3_15

**Reading.** Two lists `R`, `R′` of duples of `T` with the same members give, by successive
full crossings from `A`, sets of atoms with the same positive theory.

**Correspondence.** *Encoded*, and a little *stronger*: "the resulting semilattice is the
same" is equality of positive theories, and the two lists may also differ in repetitions.

## Definition 3.16 — full crossing of a finite set of duples
@head Def 3.16 | crossList

**Paper.** "Let `R = {r_1, r_2, …, r_n}` be a finite set of duples of `M`. We denote
`□_R M = □_{r_n} ⋯ □_{r_2} □_{r_1} M`."

**Lean.**

@lean crossList

**Reading.** `crossList A [r_1, …, r_n]` crosses `r_1` first, then `r_2`, and so on.

**Correspondence.** *Encoded*: the finite set is a list, which fixes the order of the
crossings; Cor 3.15 says the order does not matter.

## Definition 3.17 — full crossing of a set of duples
@head Def 3.17 | crossSet

**Paper.** "Let `M` be atomized by the full atomization `Ω(M)`. Let `R` be a set of duples of
`M`. The *full crossing* of `R` in `M`, denoted `□_R M`, is the model with admissible terms
`T` atomized by `Ω(M) ∖ dis_M(R)`, which contains `⊖_C`, since `⊖_C` discriminates no duple,
and thus atomizes a semilattice by Proposition 2.21."

**Lean.**

@lean crossSet

**Reading.** `crossSet W R` is `W ∖ disSet W R`: the atoms of `W` that discriminate no duple
of `R`. The full crossing of `R` in `M` is `crossSet (Omega T A) R`.

**Correspondence.** *Encoded*, as Def 3.10; the definition is stated for any set `W` and used
with `W = Ω(M)` (and with `W` the set of all atoms in Cor 3.21).

## Lemma 3.18 — a compatible atom discriminating a negative duple
@head Lem 3.18 | Presentation.lem_3_18

**Paper.** "Let `s` be a duple of `M` such that `M ⊨ s⁻`. Then, there exists an atom `φ`
compatible with `M` such that `φ` discriminates `s`."

**Lean.**

@lean Presentation.lem_3_18

**Reading.** For a negative duple `s` of `M` there is an atom compatible with the positive
theory of `M` that discriminates `s`.

**Correspondence.** *Exact*.

**Proof.** The paper's: the atom `φ :< K`, `K = {c : M ⊨ (c ≰ s_R)}`.

## Theorem 3.19 — every semilattice is atomizable
@head Thm 3.19 | Presentation.thm_3_19

**Paper.** "Let `C` be a set of constants and let `M` be a semilattice over `C` with terms
`T`. Then `M` is atomizable."

**Lean.**

@lean Presentation.thm_3_19, Presentation.chosenAtoms, Presentation.atomizes_chosenAtoms, Presentation.atomizes_Omega

**Reading.** Some set of atoms atomizes `M`. Namely: the set made of one atom of Lem 3.18
chosen for each negative duple, together with the atom whose upper constant segment is `C`;
and also `Ω(M)`.

**Correspondence.** *Exact*. `atomizes_Omega` is the sentence the paper uses throughout:
`Ω(M)` "atomizes every semilattice".

**Proof.** The paper's construction (`chosenAtoms`); the choice of an atom for each negative
duple is `Classical.choose`. `chosenAtoms` is written with `φ.Uc = Set.univ` for the zero
atom so that it does not need `C` to be non-empty.

## Proposition 3.20 — the full crossing of a set of duples is the freest model
@head Prop 3.20 | prop_3_20

**Paper.** "Let `M` be a semilattice over `C` with terms `T` and atomized by `Ω(M)` and let
`R` be a set of duples of terms in `T`. Then, `□_R M` is the freest semilattice model of
`Th₀⁺(M) ∪ R⁺` with terms `T`."

**Lean.**

@lean prop_3_20

**Reading.** For a set `R` of duples of `T`: `crossSet (Omega T A) R` is freest for
`posTh T A ∪ R`.

**Correspondence.** *Exact*, carrier-free.

**Proof.** The paper's.

## Corollary 3.21 — existence and uniqueness of freest models
@head Cor 3.21 | cor_3_21_1_models, cor_3_21_1_freest, cor_3_21_1_unique, cor_3_21_2

**Paper.** "(1) For every set `R` of duples of `T`, the freest model `F_{C;T}(R)` of
Definition 3.12 exists and is unique up to an interpretation-preserving isomorphism. It is the
semilattice spawned with terms `T`, Proposition 2.21, by all the atoms over `C` that
discriminate no duple of `R`, `⊖_C` among them. (2) If `M` is a semilattice over `C` with
terms `T` and `R` is a finite set of duples of `M`, Definitions 3.16 and 3.17 give the same
semilattice `□_R M`, the freest model of `Th₀⁺(M) ∪ R⁺`."

**Lean.**

@lean cor_3_21_1_models, cor_3_21_1_freest, cor_3_21_1_unique, cor_3_21_2

**Reading.** Let `F` be the semilattice spawned with terms `T` by the atoms that discriminate
no duple of `R` (`crossSet Set.univ R`). (1) Every duple of `R` is positive in `F`; `F` is
freer or as free as every semilattice `N` with terms `T` in which the duples of `R` are
positive; and every semilattice with terms `T` that models `R⁺` and is freer or as free as
`F` is isomorphic to `F` by an interpretation-preserving isomorphism. (2) If `R` is the set
of the members of a list `L` of duples of `T`, the full crossing of `R` from `Ω(M)` (Def 3.17)
and the successive full crossings of the members of `L` from `A` (Def 3.16) have the same
positive theory. Here `A` is any set of atoms and `Ω(M)` is `Omega T A`.

**Correspondence.** *Encoded*. Here the freest model is a semilattice, and "freest" is
Def 3.5 itself, with homomorphisms: `cor_3_21_1_models` and `_freest` are existence,
`_unique` is uniqueness. `N` may live in any universe. (2) is equality of positive theories;
that the common semilattice is the freest model of `Th₀⁺(M) ∪ R⁺` is Prop 3.20. The crossing
of Def 3.16 starts from any atomization `A` of `M`, as that definition allows; the case
`A = Ω(M)` is `crossSet_posTh_eq_crossList`.

**Proof.** The paper's.

## Definition 3.22 — congruence
@head Def 3.22 | SupCongruence

**Paper.** "A congruence on a semilattice `M` is an equivalence relation `θ` on `M` that is
compatible with the semilattice operation in `M`. More concretely,
`a₁ θ b₁ ∧ a₂ θ b₂ ⇒ (a₁ ⊙ a₂) θ (b₁ ⊙ b₂)`." The prose after it recalls the lattice of
congruences, the principal congruence `Θ(a, b)`, "the smallest congruence in which `a` and
`b` are in the same equivalence class", the quotient `M/θ` and the projection `π_θ`.

**Lean.**

@lean SupCongruence, SupCongruence.rel, SupCongruence.le_def, SupCongruence.principal, SupCongruence.principal_le_iff, SupCongruence.sSup, SupCongruence.Quot, SupCongruence.proj

**Reading.** A `SupCongruence M` is an equivalence relation on `M` (`Setoid`) such that
`a θ b` and `c θ d` imply `(a ⊔ c) θ (b ⊔ d)`; `θ.rel a b` is "`a θ b`". Congruences are
ordered by inclusion. `principal a b` is the intersection of the congruences relating `a` and
`b`, so it is below `θ` exactly when `θ` relates them. `sSup S` is the join of a set of
congruences, the least congruence above all of them. `θ.Quot` is `M/θ`, a semilattice, and
`θ.proj` is `π_θ`.

**Correspondence.** *Exact*. The lattice operations are defined from the intersection
(`sInf`), which is how the paper describes them.

## The congruence `θ_R` and the homomorphism `h_R` (prose before Theorem 3.26)
@head - | Presentation.crossingCongruence, Presentation.crossHom, FreerHom.ker

**Paper.** "Let `R` be a set of duples of `M`. Here `□_R M` is the full crossing of
Definition 3.17, computed from `Ω(M)` … We set `θ_R = ∨_{(r_L, r_R)∈R} Θ(r_R, r_L ⊙ r_R)`,
where terms stand for their interpretations in `M`. By Proposition 3.20, `□_R M ⊨ Th₀⁺(M)`,
so `M` is freer or as free as `□_R M`, and Proposition 3.6 provides a surjective,
interpretation-preserving homomorphism `h_R : M → □_R M`. By the Homomorphism Theorem,
`□_R M ≅ M/ker h_R`, and we write `□_R M = M/θ` when `θ = ker h_R`."

**Lean.**

@lean Presentation.crossingCongruence, Presentation.crossHom!sig, FreerHom.ker!sig, FreerHom.ker_rel, Presentation.kerCongruence!sig, Presentation.kerCongruence_rel, Presentation.quot!data, Presentation.quot_ker_interpIso

**Reading.** `P.crossingCongruence R` is `θ_R`: the join of the principal congruences
`Θ(ν_M(r_R), ν_M(r_L) ⊔ ν_M(r_R))`, `r ∈ R`. For an atomization `A` of `M`,
`P.crossHom h hR` is `h_R`, a surjective interpretation-preserving homomorphism from `M` to
the semilattice spawned by `crossSet (Omega T A) R`. `f.ker` relates `x` and `y` when
`f x = f y`. `P.kerCongruence h hW`, for a set `W` of atoms compatible with `M`, relates `x`
and `y` when the same atoms of `W` are lower than each; for `W = Ω(M) ∖ dis_M(R)` it is
`ker h_R`, described without `h_R`. `P.quot θ halign` is `M/θ` as a semilattice over `C` with
terms `T`, for a `T`-aligned `θ` (Lem 3.24); and `M/ker f` is isomorphic to the image of `f`.

**Correspondence.** *Encoded*: "`□_R M = M/θ`" means `θ = ker h_R` (§4.8 of the guide).
`Ω(M)` appears as `Omega P.T A` for an atomization `A`, which is the same set
(`Atomizes.Omega_eq`).

## Definition 3.23 — `T`-aligned congruence
@head Def 3.23 | Presentation.Aligned

**Paper.** "Let `θ` be a congruence on a semilattice `M` over `C` with terms `T`. Since
`c ≤ ν_M(t)` for every `c ∈ C(t)`, `π_θ(ν_M(t))` is an upper bound in `M/θ` of the classes
`π_θ(c)`, `c ∈ C(t)`. We say that `θ` is *`T`-aligned* if, for every `t ∈ T`, `π_θ(ν_M(t))`
is the least upper bound of these classes."

**Lean.**

@lean Presentation.Aligned, Presentation.aligned_iff_rel

**Reading.** `P.Aligned θ`: for every term `t`, the class of `ν_M(t)` is the least upper
bound in `M/θ` of the classes of the constants of `t`. Equivalently, on elements: for every
term `t` and every `m`, if `(c ⊔ m) θ m` for every constant `c` of `t`, then
`(ν_M(t) ⊔ m) θ m`.

**Correspondence.** *Exact*. `aligned_iff_rel` restates it in `M`, using that
`π_θ(x) ≤ π_θ(y)` if and only if `(x ⊙ y, y) ∈ θ`; it is the form of Cor 3.27.

## Lemma 3.24 — characterizations of alignment
@head Lem 3.24 | Presentation.lem_3_24_ab, Presentation.lem_3_24_bc, Presentation.lem_3_24_ca, Presentation.lem_3_24_posTh, Presentation.lem_3_24_finitary

**Paper.** "Let `θ` be a congruence on a semilattice `M` over `C` with terms `T`. The
following are equivalent. (a) `θ` is `T`-aligned. (b) `M/θ` is a semilattice over `C` through
`π_θ`, `T` is a set of terms for `M/θ`, and `ν_{M/θ} = π_θ ∘ ν_M`. (c) `θ = ker f` for a
surjective, interpretation-preserving homomorphism `f : M → N` onto a semilattice `N` over
`C` with terms `T`. If `θ` is `T`-aligned, then `M/θ ⊨ Th₀⁺(M)`. If every term of `T` is
finite, every congruence on `M` is `T`-aligned."

**Lean.**

@lean Presentation.lem_3_24_ab, Presentation.lem_3_24_bc, Presentation.lem_3_24_ca, Presentation.lem_3_24_posTh, Presentation.lem_3_24_finitary

**Reading.** (a)⇒(b): if `θ` is aligned, `M/θ` has a presentation over `C` with the terms of
`M` whose `ν` is `π_θ ∘ ν_M`. (b)⇒(c): from such a presentation, a surjective
interpretation-preserving homomorphism `M → M/θ` with kernel `θ`. (c)⇒(a): the kernel of a
surjective interpretation-preserving homomorphism onto a semilattice with the same terms is
aligned. If `θ` is aligned, the positive duples of `M` are positive in `M/θ`. If every term
is finite, every congruence is aligned.

**Correspondence.** *Exact*, as three implications. In (b)⇒(c) the hypothesis that the terms
are those of `M` is not used and is kept as `_hT`.

**Proof.** The paper's.

## Lemma 3.25 — principal congruences of comparable elements
@head Lem 3.25 | SupCongruence.lem_3_25_1, SupCongruence.lem_3_25_1_greatest, Presentation.lem_3_25_2, Presentation.lem_3_25

**Paper.** "(1) If `u ≤ v` in `M`, then `x Θ(u, v) y` if and only if `x = y`, or `u ≤ x`,
`u ≤ y` and `x ⊙ v = y ⊙ v`. In particular, every class of `Θ(u, v)` has a greatest element.
(2) Every congruence on `M` whose classes have greatest elements is `T`-aligned.
Consequently, `Θ(b, a ⊙ b)` is `T`-aligned for all `a, b ∈ M`."

**Lean.**

@lean SupCongruence.lem_3_25_1, SupCongruence.lem_3_25_1_greatest, Presentation.lem_3_25_2, Presentation.lem_3_25

**Reading.** (1) As stated; and for `u ≤ v` every `x` has an element `m` related to it that
is above every element related to `x`. (2) If every class of `θ` has such a greatest
element, `θ` is aligned. Hence `Θ(b, a ⊔ b)` is aligned.

**Correspondence.** *Exact*. (1) is a statement about semilattices and does not mention
constants or terms.

**Proof.** The paper's.

## Theorem 3.26 — full crossing and congruences
@head Thm 3.26 | Presentation.thm_3_26_hR, Presentation.thm_3_26_iff, Presentation.thm_3_26_1, Presentation.thm_3_26_2, Presentation.thm_3_26_3

**Paper.** "Let `M` be a semilattice over a set of constants `C` and terms `T`, let `a` and
`b` be regular elements of `M` and let `R` be a set of duples of `M`. Then `ker h_R` is the
least `T`-aligned congruence on `M` containing `θ_R`. In particular, `□_R M = M/θ_R` if and
only if `θ_R` is `T`-aligned. Moreover, (1) `□_{a≤b} M = M/Θ(b, a ⊙ b)`; (2) if `R` is
finite, `□_R M = M/θ_R`, and every finitely generated congruence on `M` is `T`-aligned; (3)
`M/Θ(a, b) = □_{a≤b} □_{b≤a} M`."

**Lean.**

@lean Presentation.thm_3_26_hR, Presentation.thm_3_26, Presentation.thm_3_26_iff

@lean Presentation.thm_3_26_1, Presentation.thm_3_26_2_hR, Presentation.thm_3_26_2, Presentation.thm_3_26_2_atomizes, Presentation.fgCongruence, Presentation.thm_3_26_2_fg, Presentation.thm_3_26_3

**Reading.** `A` is an atomization of `M` and `R` a set of duples of `M`. Main statement:
`ker h_R` is the least element of the set of the aligned congruences above `θ_R`
(`thm_3_26_hR`); the same with `ker h_R` described by atoms (`thm_3_26`); and `θ_R = ker h_R`
if and only if `θ_R` is aligned. (1) For a duple `r` of `M`, the quotient of `M` by
`Θ(ν_M(r_R), ν_M(r_L) ⊔ ν_M(r_R))` is atomized by the full crossing of `r` in `A`. (2) If
`R` is finite, `θ_R = ker h_R`, and `M/θ_R` is atomized by `Ω(M) ∖ dis_M(R)`; and the join of
finitely many principal congruences `Θ(ν_M(t), ν_M(s))` is aligned. (3) The quotient of `M`
by `Θ(ν_M(r_L), ν_M(r_R))` is atomized by the full crossing of `(r_R, r_L)` and then of `r`
in `A`.

**Correspondence.** *Encoded*. "`□_R M = M/θ`" is `θ = ker h_R` in the main statement and in
(2). In (1) and (3) it is said the other way round, and more concretely: the quotient, as a
semilattice over `C` with terms `T`, is atomized by the set of atoms that defines the full
crossing (Defs 3.10 and 3.16), so it is that full crossing by Prop 2.21. That crossing is
taken from the atomization `A`, which is any atomization of `M`. The regular elements
`a`, `b` are the values of the two terms of a duple `r`, `a = ν_M(r_L)` and `b = ν_M(r_R)`;
every element is such a value. "Finitely generated congruence" is the join of a finite set
of principal congruences (`fgCongruence S`, `S` finite). (3) carries `[Nonempty C]`.

**Proof.** The paper's: the main statement by Lem 3.24 and Prop 3.20; (1) by Lem 3.25 and
Cor 3.21 (2); (2) by induction on `R`, through the quotient by the congruence of the first
duples and Lem 3.25 in that quotient; (3) from (2).

## Corollary 3.27 — when `θ_R` is aligned
@head Cor 3.27 | Presentation.cor_3_27

**Paper.** "Let `M` be a semilattice over `C` with terms `T` and let `R` be a set of duples
of `M`. Then `θ_R` is `T`-aligned, that is, `□_R M = M/θ_R`, if and only if, whenever `t ∈ T`
and `m ∈ M` satisfy `(c ⊙ m, m) ∈ θ_R` for every `c ∈ C(t)`, there is a finite `R₀ ⊆ R` with
`(c ⊙ m, m) ∈ θ_{R₀}` for every `c ∈ C(t)`."

**Lean.**

@lean Presentation.cor_3_27, Presentation.crossingCongruence_rel_iff_exists_finite

**Reading.** For a set `R` of duples of `M`: `θ_R` is aligned if and only if, for every term
`t` and element `m` with `(c ⊔ m) θ_R m` for all constants `c` of `t`, some finite `R₀ ⊆ R`
has `(c ⊔ m) θ_{R₀} m` for all those `c`. Also: `x θ_R y` if and only if `x θ_{R₀} y` for
some finite `R₀ ⊆ R`.

**Correspondence.** *Exact*; "that is, `□_R M = M/θ_R`" is `thm_3_26_iff`.

**Proof.** The paper's; `θ_R` is the directed union of the `θ_{R₀}`.

## Prose after Corollary 3.27
@head - | Presentation.ker_nu_aligned, Presentation.quot_ker_nu_interpIso

**Paper.** "The kernel of `ν_M : F_{C;T}(∅) → M` is a `T`-aligned congruence on
`F_{C;T}(∅)`, by Lemma 3.24, and `M = F_{C;T}(∅)/ker ν_M`."

**Lean.**

@lean FreerHom.nu!sig, Presentation.ker_nu_aligned, Presentation.quot_ker_nu_interpIso

**Reading.** `FreerHom.nu P` is `ν_M` as a surjective interpretation-preserving homomorphism
from `F_{C;T}(∅)` to `M`. Its kernel is aligned, and the quotient of `F_{C;T}(∅)` by it is
isomorphic to `M` by an interpretation-preserving isomorphism.

**Correspondence.** *Exact*; the equality `M = F_{C;T}(∅)/ker ν_M` is an isomorphism.
