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
no label in the text · `Atom.Wider` · IASAtomJoin.lean

**Paper.** "Let `φ` and `ψ` be two atoms. We say that `φ` is *wider* than `ψ`, denoted
`φ < ψ`, if `Uᶜ(φ) ⊋ Uᶜ(ψ)`."

**Lean.**

```lean
-- Atom.Wider · IASAtomJoin.lean
def Wider (φ ψ : Atom C) : Prop := ψ.Uc ⊂ φ.Uc

-- Atom.le_iff_Uc_subset · IASAtomJoin.lean
theorem le_iff_Uc_subset (φ ψ : Atom C) : φ ≤ ψ ↔ φ.Uc ⊆ ψ.Uc
```

**Reading.** `Atom.Wider φ ψ`: `Uᶜ(ψ)` is strictly contained in `Uᶜ(φ)`. Atoms also carry an
order, `ψ ≤ φ` if `Uᶜ(ψ) ⊆ Uᶜ(φ)`.

**Correspondence.** *Exact*. Note the direction: the paper writes `φ < ψ` when `φ` is wider,
while Lean's order on atoms is the inclusion of upper constant segments, so "`φ` is wider or
equal to `ψ`" is `ψ ≤ φ` (§4.5 of the guide). The statements below use `Wider` or the
inclusion of segments explicitly.

## Definition 3.2 — join of atoms
`definition:atom_join` · `Atom.join`, `Atom.iJoin` · IASAtomJoin.lean

**Paper.** "The *join* of `φ` and `ψ`, denoted by `φ ▽ ψ`, is the atom with upper constant
segment `Uᶜ(φ ▽ ψ) = Uᶜ(φ) ∪ Uᶜ(ψ)`. More generally, if `φ_i`, `i ∈ I`, are atoms with
`I ≠ ∅`, `▽_{i∈I} φ_i` is the atom with upper constant segment `∪_{i∈I} Uᶜ(φ_i)`."

**Lean.**

```lean
-- Atom.join · IASAtomJoin.lean
def join (φ ψ : Atom C) : Atom C :=
  ⟨φ.Uc ∪ ψ.Uc, φ.Uc_nonempty.inl⟩

-- Atom.iJoin · IASAtomJoin.lean
def iJoin {ι : Sort*} [Nonempty ι] (f : ι → Atom C) : Atom C

-- Atom.iJoin_Uc · IASAtomJoin.lean
theorem iJoin_Uc {ι : Sort*} [Nonempty ι] (f : ι → Atom C) :
    (iJoin f).Uc = ⋃ i, (f i).Uc

-- Atom.sJoin · IASAtomJoin.lean
def sJoin (S : Set (Atom C)) (hS : S.Nonempty) : Atom C

-- Atom.sJoin_Uc · IASAtomJoin.lean
theorem sJoin_Uc (S : Set (Atom C)) (hS : S.Nonempty) :
    (sJoin S hS).Uc = ⋃ φ ∈ S, φ.Uc
```

**Reading.** `φ ⊔ ψ` (`Atom.join`) has upper constant segment `Uᶜ(φ) ∪ Uᶜ(ψ)`. For a family
indexed by a non-empty type, `Atom.iJoin f` has the union of the segments; for a non-empty
set `S` of atoms, `Atom.sJoin S` likewise.

**Correspondence.** *Exact*. `I ≠ ∅` is `[Nonempty ι]`, or the hypothesis `hS : S.Nonempty`.

## Proposition 3.3 — properties of the join
`proposition:join_properties` · `prop_3_3_1`, `prop_3_3_2`, `prop_3_3_3`, `prop_3_3_4`, `prop_3_3_5` · IASAtomJoin.lean

**Paper.** "Let `x` be a term over a set of constants `C` and let `φ`, `ψ` and `φ_i`,
`i ∈ I`, `I ≠ ∅`, be atoms over `C`, with `<` read as in Definition 2.15. Then, (1) `▽` is
idempotent, commutative and associative; (2) `φ < x ⇒ (φ ▽ ψ) < x`; (3)
`(▽_{i∈I} φ_i < x) ⇔ (∃i ∈ I : φ_i < x)`; (4) `(φ ▽ ψ < x) ∧ (φ ≮ x) ⇒ (ψ < x)`; (5) `φ` is
wider or equal to `ψ` if and only if `φ = φ ▽ ψ`."

**Lean.**

```lean
-- prop_3_3_1 · IASAtomJoin.lean
theorem prop_3_3_1 (φ ψ χ : Atom C) :
    φ ⊔ φ = φ ∧ φ ⊔ ψ = ψ ⊔ φ ∧ (φ ⊔ ψ) ⊔ χ = φ ⊔ (ψ ⊔ χ)

-- prop_3_3_2 · IASAtomJoin.lean
theorem prop_3_3_2 (φ ψ : Atom C) (X : Set C) (h : φ.loSet X) : (φ ⊔ ψ).loSet X

-- prop_3_3_3 · IASAtomJoin.lean
theorem prop_3_3_3 {ι : Sort*} [Nonempty ι] (f : ι → Atom C) (X : Set C) :
    (Atom.iJoin f).loSet X ↔ ∃ i, (f i).loSet X

-- prop_3_3_4 · IASAtomJoin.lean
theorem prop_3_3_4 (φ ψ : Atom C) (X : Set C) (h : (φ ⊔ ψ).loSet X) (hn : ¬ φ.loSet X) :
    ψ.loSet X

-- prop_3_3_5 · IASAtomJoin.lean
theorem prop_3_3_5 (φ ψ : Atom C) : ψ ≤ φ ↔ φ = φ ⊔ ψ
```

**Reading.** (1) `φ ⊔ φ = φ`, `φ ⊔ ψ = ψ ⊔ φ`, `(φ ⊔ ψ) ⊔ χ = φ ⊔ (ψ ⊔ χ)`. (2)–(4) are
stated for a set of constants `X` and the relation `loSet` of Def 2.15. (5)
`Uᶜ(ψ) ⊆ Uᶜ(φ)` if and only if `φ = φ ⊔ ψ`.

**Correspondence.** *Exact*; the term `x` is its set of constants `X`, and nothing depends on
`X` being a term, so (2)–(4) hold for every set.

## Corollary 3.4 — joins of compatible atoms are compatible
`corollary:join_still_in_model` · `cor_3_4` · IASAtomJoin.lean

**Paper.** "Let `M` be an atomized semilattice over `C` and let `{ψ_i}_{i∈I}`, `I ≠ ∅`, be a
set of atoms compatible with `M`. Then `▽_i ψ_i` is compatible with `M`."

**Lean.**

```lean
-- cor_3_4 · IASAtomJoin.lean
theorem cor_3_4 {Th : Set (Duple C)} {ι : Sort*} [Nonempty ι]
    {f : ι → Atom C} (h : ∀ i, Compatible Th (f i)) :
    Compatible Th (Atom.iJoin f)

-- cor_3_4_pair · IASAtomJoin.lean
theorem cor_3_4_pair {Th : Set (Duple C)} {φ ψ : Atom C}
    (hφ : Compatible Th φ) (hψ : Compatible Th ψ) :
    Compatible Th (φ ⊔ ψ)

-- cor_3_4_sJoin · IASAtomJoin.lean
theorem cor_3_4_sJoin {Th : Set (Duple C)} {S : Set (Atom C)}
    (hS : S.Nonempty) (h : ∀ φ ∈ S, Compatible Th φ) :
    Compatible Th (Atom.sJoin S hS)
```

**Reading.** If every atom of a non-empty family is compatible with a set of duples `Th`, so
is their join; the same for two atoms and for a non-empty set of atoms.

**Correspondence.** *Stronger*: `Th` is any set of duples. The paper's statement is the case
`Th = Th₀⁺(M)` (Def 2.16); `M` need not be atomized.

## Definition 3.5 — freer or as free
`definition:freer_or_as_free` · `FreerHom`, `FreerOrAsFree` · IASFreedom.lean

**Paper.** "Let `M` and `N` be two semilattices over a set of constants `C` with terms `T`.
We say that `M` is *freer or as free* as `N` if there is a surjective,
interpretation-preserving homomorphism `f : M → N`, Definition 2.8."

**Lean.**

```lean
variable {C : Type u} {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
-- FreerHom · IASFreedom.lean
structure FreerHom (P : Presentation C M) (Q : Presentation C N)
    extends InterpHom P Q where
  /-- `f` is surjective -/
  surjective : Function.Surjective toFun

-- FreerOrAsFree · IASFreedom.lean
def FreerOrAsFree (P : Presentation C M) (Q : Presentation C N) : Prop :=
  Nonempty (FreerHom P Q)
```

**Reading.** A `FreerHom P Q` is an interpretation-preserving homomorphism (Def 2.8) that is
surjective. `FreerOrAsFree P Q`: one exists.

**Correspondence.** *Exact*. That the two semilattices have the same terms is a hypothesis
of the statements that use the definition (`hT : P.T = Q.T` in Prop 3.6).

## Proposition 3.6 — characterization of freedom
`proposition:characterization_of_freedom` · `prop_3_6` · IASFreedom.lean

**Paper.** "Let `M` and `N` be two semilattices over `C` with equal sets of terms `T`. Then,
`M` is freer or as free as `N` if and only if for every duple `r` of `M`,
`N ⊨ r⁻ ⇒ M ⊨ r⁻`."

**Lean.**

```lean
variable {C : Type u} {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
-- prop_3_6 · IASFreedom.lean
theorem prop_3_6 {P : Presentation C M} {Q : Presentation C N}
    (hT : P.T = Q.T) :
    FreerOrAsFree P Q ↔
      ∀ r : Duple C, IsDupleOf P.T r → r ∈ Q.negTh → r ∈ P.negTh
```

**Reading.** If `M` and `N` have the same terms: `M` is freer or as free as `N` if and only
if every duple of `T` that is negative in `N` is negative in `M`.

**Correspondence.** *Exact*.

**Proof.** The paper's.

## Definition 3.7 — discriminant
no label in the text · `dis`, `disSet` · IASFreedom.lean

**Paper.** "The *discriminant* of a duple `r = (r_L, r_R)` of `M` is the set
`dis_M(r) = L^a_M(r_L) ∖ L^a_M(r_R)`. If `R` is a set of duples of `M`, the discriminant of
`R` is the set `dis_M(R) = ∪_{r∈R} dis_M(r)`."

**Lean.**

```lean
variable {C : Type u} {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
-- dis · IASFreedom.lean
def dis (A : Set (Atom C)) (r : Duple C) : Set (Atom C) :=
  La A r.1 \ La A r.2

-- disSet · IASFreedom.lean
def disSet (A : Set (Atom C)) (R : Set (Duple C)) : Set (Atom C) :=
  ⋃ r ∈ R, dis A r
```

**Reading.** For a set of atoms `A`: the atoms of `A` lower than `r_L` and not lower than
`r_R`; and the union over the duples of `R`.

**Correspondence.** *Exact*, carrier-free: `M` is the semilattice atomized by `A`.

## Definition 3.8 — theories
no label in the text · `posTh`, `negTh`, `Presentation.posTh`, `Presentation.negTh` · IASTheories.lean, IASPresentation.lean

**Paper.** "The *theory of `M`*, `Th₀(M)`, is the set of duples of `M` satisfied by `M`, that
is, `Th₀(M) = Th₀⁺(M) ∪ Th₀⁻(M)`, where the *positive and negative theories of `M`*,
`Th₀⁺(M)` and `Th₀⁻(M)`, are respectively the sets of positive and negative duples satisfied
by `M`."

**Lean.**

```lean
variable (P : Presentation C M)
-- Presentation.posTh · IASPresentation.lean
def posTh : Set (Duple C) :=
  {r | ∃ (h1 : P.T.mem r.1) (h2 : P.T.mem r.2), P.nu ⟨r.1, h1⟩ ≤ P.nu ⟨r.2, h2⟩}

-- Presentation.negTh · IASPresentation.lean
def negTh : Set (Duple C) :=
  {r | IsDupleOf P.T r ∧ r ∉ P.posTh}

-- posTh · IASTheories.lean
def posTh (T : TermSet C) (A : Set (Atom C)) : Set (Duple C) :=
  {r | IsDupleOf T r ∧ atOrder A r.1 r.2}

-- negTh · IASTheories.lean
def negTh (T : TermSet C) (A : Set (Atom C)) : Set (Duple C) :=
  {r | IsDupleOf T r ∧ ¬ atOrder A r.1 r.2}

variable {P : Presentation C M} {A : Set (Atom C)}
-- Atomizes.posTh_eq · IASPresentation.lean
theorem posTh_eq (h : Atomizes P A) : P.posTh = posTh P.T A
```

**Reading.** For a semilattice: `P.posTh` is the set of the duples `r` of `M` with
`ν_M(r_L) ≤ ν_M(r_R)`, `P.negTh` the set of the other duples of `M`. Carrier-free:
`posTh T A` is the set of the duples `(t, s)` of `T` such that every atom of `A` lower than
`t` is lower than `s`, and `negTh T A` the set of the other duples of `T`. If `A` atomizes
`M`, the two positive theories are equal.

**Correspondence.** *Exact*. `Th₀(M)` itself has no name: every statement is about one of the
two halves. A positive duple is recorded without its sign, as a member of `posTh`.

## Proposition 3.9 — theories of a sum
no label in the text · `prop_3_9_1`, `prop_3_9_2` · IASFreedom.lean

**Paper.** "Let `M` and `N` be two models over `C` with terms `T` and atomized by respective
sets of atoms `A` and `B`. Then, `Th₀⁺(M + N) = Th₀⁺(M) ∩ Th₀⁺(N)` and
`Th₀⁻(M + N) = Th₀⁻(M) ∪ Th₀⁻(N)`."

**Lean.**

```lean
variable {C : Type u} {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
-- prop_3_9_1 · IASFreedom.lean
theorem prop_3_9_1 (T : TermSet C) (A B : Set (Atom C)) :
    posTh T (A ∪ B) = posTh T A ∩ posTh T B

-- prop_3_9_2 · IASFreedom.lean
theorem prop_3_9_2 (T : TermSet C) (A B : Set (Atom C)) :
    negTh T (A ∪ B) = negTh T A ∪ negTh T B
```

**Reading.** The positive theory of `A ∪ B` is the intersection of those of `A` and `B`; its
negative theory is the union.

**Correspondence.** *Encoded*: `M + N` is the semilattice atomized by `A ∪ B`.

## Definition 3.10 — full crossing of a duple
`definition:full_crossing` · `fullCross` · IASFullCrossing.lean

**Paper.** "Assume that `M` is atomized by `A`. The *full crossing of `r` in `M`*, denoted
`□_r M`, is the model with the same terms as `M` and atomized by `(A ∖ H) ∪ (H ▽ B)`, where
`H = dis_M(r)`, `B = L^a_M(r_R)` and `H ▽ B = {φ ▽ ψ : (φ ∈ H) ∧ (ψ ∈ B)}`."

**Lean.**

```lean
-- joinSet · IASFullCrossing.lean
def joinSet (H B : Set (Atom C)) : Set (Atom C) :=
  Set.image2 (· ⊔ ·) H B

-- fullCross · IASFullCrossing.lean
def fullCross (A : Set (Atom C)) (r : Duple C) : Set (Atom C) :=
  (A \ dis A r) ∪ joinSet (dis A r) (La A r.2)
```

**Reading.** `joinSet H B` is the set of the joins `φ ⊔ ψ`, `φ ∈ H`, `ψ ∈ B`.
`fullCross A r` is `(A ∖ dis A r) ∪ joinSet (dis A r) (La A r_R)`.

**Correspondence.** *Encoded*: the full crossing is the set of atoms; "the model atomized by"
it is the semilattice it spawns with the same terms.

## Proposition 3.11 — logical consequences of a full crossing
`proposition:logical_cosequences` · `prop_3_11` · IASFullCrossing.lean

**Paper.** "Let `r = (r_L, r_R)` and `s = (s_L, s_R)` be duples of `M`. If `M ⊨ s⁻` and
`□_r M ⊨ s⁺`, then `M ⊨ ((s_L ≤ s_R ⊙ r_L) ∧ (r_R ≤ s_R))`."

**Lean.**

```lean
-- prop_3_11 · IASFullCrossing.lean
theorem prop_3_11 {T : TermSet C} {A : Set (Atom C)} {r s : Duple C}
    (hr : IsDupleOf T r) (hs : IsDupleOf T s) (hneg : s ∈ negTh T A)
    (hpos : s ∈ posTh T (fullCross A r)) :
    (s.1, s.2 ∪ r.1) ∈ posTh T A ∧ (r.2, s.2) ∈ posTh T A
```

**Reading.** For duples `r`, `s` of `T`: if `s` is negative for `A` and positive for the full
crossing of `r` in `A`, then `(s_L, s_R ∪ r_L)` and `(r_R, s_R)` are positive for `A`.

**Correspondence.** *Exact*; the term `s_R ⊙ r_L` is the union of the two sets of constants.

**Proof.** The paper's.

## Definition 3.12 — the freest model `F_{C;T}(R)`
`definition:freest_over_duples` · `IsFreest` · IASFullCrossing.lean

**Paper.** "Let `R` be a set of duples of elements in `T`. Then, `F_{C;T}(R)` denotes the
freest semilattice over `C` with terms `T` that models `R⁺`. Similarly, `F_C(R)` and
`F̃_C(R)` respectively denote the freest finitely-generated and complete semilattices that
model `R⁺`."

**Lean.**

```lean
-- IsFreest · IASFullCrossing.lean
structure IsFreest (T : TermSet C) (R : Set (Duple C)) (A : Set (Atom C)) :
    Prop where
  models : R ⊆ posTh T A
  freest : ∀ ⦃B : Set (Atom C)⦄, R ⊆ posTh T B → posTh T A ⊆ posTh T B
```

**Reading.** `IsFreest T R A`: every duple of `R` is positive for `A`, and the positive
theory of `A` is contained in that of every set of atoms `B` for which the duples of `R` are
positive.

**Correspondence.** *Encoded*: "the semilattice atomized by `A` is `F_{C;T}(R)`" is a
property of `A` (§4.7 of the guide). "Freest" is read through Prop 3.6: `M` is freer or as
free as `N` when `Th₀⁺(M) ⊆ Th₀⁺(N)`. Existence and uniqueness are Cor 3.21 (1). `F_C(R)` and
`F̃_C(R)` are the cases `T = TermSet.fin C` and `T = TermSet.all C`.

## Theorem 3.13 — the full crossing is the freest model
`theorem:full_crossing_freest` · `thm_3_13` · IASFullCrossing.lean

**Paper.** "Let `M` be an atomized semilattice over a set of constants `C` with terms `T` and
let `r` be a duple of `M`. The full crossing of `r` in `M` is the freest model of
`Th₀⁺(M) ∪ r⁺` with terms `T`, `□_r M = F_{C;T}(Th₀⁺(M) ∪ {r})`."

**Lean.**

```lean
-- thm_3_13 · IASFullCrossing.lean
theorem thm_3_13 {T : TermSet C} {A : Set (Atom C)} {r : Duple C}
    (hr : IsDupleOf T r) :
    IsFreest T (insert r (posTh T A)) (fullCross A r)
```

**Reading.** For a duple `r` of `T`: the full crossing of `r` in `A` is freest for
`{r} ∪ posTh T A`.

**Correspondence.** *Exact*, with Def 3.12 as encoded there.

**Proof.** The paper's, through Prop 3.11.

## Corollary 3.14 — cardinality of the atomization after a crossing
`corollary:cardinal_atomization_crossing` · `cor_3_14` · IASFullCrossing.lean

**Paper.** "Let `M` be atomized by an atomization `A` with `|A| = κ` an infinite cardinal.
Let `r` be any duple of `M`. Then `F_{C;T}(Th₀⁺(M) ∪ {r})` admits an atomization of
cardinality at most `κ`."

**Lean.**

```lean
-- cor_3_14 · IASFullCrossing.lean
theorem cor_3_14 {A : Set (Atom C)} (r : Duple C)
    (hκ : Cardinal.aleph0 ≤ Cardinal.mk A) :
    Cardinal.mk (fullCross A r) ≤ Cardinal.mk A
```

**Reading.** If `A` is infinite, the full crossing of `r` in `A` has at most as many atoms
as `A`.

**Correspondence.** *Encoded*: the atomization "admitted" is the full crossing, which
atomizes `F_{C;T}(Th₀⁺(M) ∪ {r})` by Thm 3.13.

## Corollary 3.15 — commutativity of full crossing
`corollary:commutativity` · `cor_3_15` · IASFullCrossing.lean

**Paper.** "The full crossing operation over a finite set of duples is commutative. More
concretely, although the resulting atomizations may be different, the resulting semilattice
is independent of the order of crossings."

**Lean.**

```lean
-- cor_3_15 · IASFullCrossing.lean
theorem cor_3_15 {T : TermSet C} {A : Set (Atom C)} {R R' : List (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) (hR' : ∀ r ∈ R', IsDupleOf T r)
    (hmem : {d : Duple C | d ∈ R} = {d : Duple C | d ∈ R'}) :
    posTh T (crossList A R) = posTh T (crossList A R')
```

**Reading.** Two lists `R`, `R′` of duples of `T` with the same members give, by successive
full crossings from `A`, sets of atoms with the same positive theory.

**Correspondence.** *Encoded*, and a little *stronger*: "the resulting semilattice is the
same" is equality of positive theories, and the two lists may also differ in repetitions.

## Definition 3.16 — full crossing of a finite set of duples
`definition:full_crossing_finite` · `crossList` · IASFullCrossing.lean

**Paper.** "Let `R = {r_1, r_2, …, r_n}` be a finite set of duples of `M`. We denote
`□_R M = □_{r_n} ⋯ □_{r_2} □_{r_1} M`."

**Lean.**

```lean
-- crossList · IASFullCrossing.lean
def crossList (A : Set (Atom C)) (R : List (Duple C)) : Set (Atom C) :=
  R.foldl fullCross A
```

**Reading.** `crossList A [r_1, …, r_n]` crosses `r_1` first, then `r_2`, and so on.

**Correspondence.** *Encoded*: the finite set is a list, which fixes the order of the
crossings; Cor 3.15 says the order does not matter.

## Definition 3.17 — full crossing of a set of duples
`definition:full_crossing_infinite` · `crossSet` · IASCrossingSets.lean

**Paper.** "Let `M` be atomized by the full atomization `Ω(M)`. Let `R` be a set of duples of
`M`. The *full crossing* of `R` in `M`, denoted `□_R M`, is the model with admissible terms
`T` atomized by `Ω(M) ∖ dis_M(R)`, which contains `⊖_C`, since `⊖_C` discriminates no duple,
and thus atomizes a semilattice by Proposition 2.21."

**Lean.**

```lean
-- crossSet · IASCrossingSets.lean
def crossSet (W : Set (Atom C)) (R : Set (Duple C)) : Set (Atom C) :=
  W \ disSet W R
```

**Reading.** `crossSet W R` is `W ∖ disSet W R`: the atoms of `W` that discriminate no duple
of `R`. The full crossing of `R` in `M` is `crossSet (Omega T A) R`.

**Correspondence.** *Encoded*, as Def 3.10; the definition is stated for any set `W` and used
with `W = Ω(M)` (and with `W` the set of all atoms in Cor 3.21).

## Lemma 3.18 — a compatible atom discriminating a negative duple
`lemma:compatible_atom_exists` · `Presentation.lem_3_18` · IASCrossingSets.lean

**Paper.** "Let `s` be a duple of `M` such that `M ⊨ s⁻`. Then, there exists an atom `φ`
compatible with `M` such that `φ` discriminates `s`."

**Lean.**

```lean
variable (P : Presentation C M)
-- Presentation.lem_3_18 · IASCrossingSets.lean
theorem lem_3_18 {s : Duple C} (hs : s ∈ P.negTh) :
    ∃ φ : Atom C, Compatible P.posTh φ ∧ Discriminates φ s
```

**Reading.** For a negative duple `s` of `M` there is an atom compatible with the positive
theory of `M` that discriminates `s`.

**Correspondence.** *Exact*.

**Proof.** The paper's: the atom `φ :< K`, `K = {c : M ⊨ (c ≰ s_R)}`.

## Theorem 3.19 — every semilattice is atomizable
`theorem:every_semilattice_atomizable` · `Presentation.thm_3_19` · IASCrossingSets.lean

**Paper.** "Let `C` be a set of constants and let `M` be a semilattice over `C` with terms
`T`. Then `M` is atomizable."

**Lean.**

```lean
variable (P : Presentation C M)
-- Presentation.thm_3_19 · IASCrossingSets.lean
theorem thm_3_19 : ∃ A : Set (Atom C), Atomizes P A

-- Presentation.chosenAtoms · IASCrossingSets.lean
def chosenAtoms : Set (Atom C) :=
  {φ | ∃ (s : Duple C) (hs : s ∈ P.negTh), φ = Classical.choose (P.lem_3_18 hs)} ∪
    {φ | φ.Uc = Set.univ}

-- Presentation.atomizes_chosenAtoms · IASCrossingSets.lean
theorem atomizes_chosenAtoms : Atomizes P P.chosenAtoms

-- Presentation.atomizes_Omega · IASCrossingSets.lean
theorem atomizes_Omega : Atomizes P P.Omega
```

**Reading.** Some set of atoms atomizes `M`. Namely: the set made of one atom of Lem 3.18
chosen for each negative duple, together with the atom whose upper constant segment is `C`;
and also `Ω(M)`.

**Correspondence.** *Exact*. `atomizes_Omega` is the sentence the paper uses throughout:
`Ω(M)` "atomizes every semilattice".

**Proof.** The paper's construction (`chosenAtoms`); the choice of an atom for each negative
duple is `Classical.choose`. `chosenAtoms` is written with `φ.Uc = Set.univ` for the zero
atom so that it does not need `C` to be non-empty.

## Proposition 3.20 — the full crossing of a set of duples is the freest model
`proposition:full_crossing_freest` · `prop_3_20` · IASCrossingSets.lean

**Paper.** "Let `M` be a semilattice over `C` with terms `T` and atomized by `Ω(M)` and let
`R` be a set of duples of terms in `T`. Then, `□_R M` is the freest semilattice model of
`Th₀⁺(M) ∪ R⁺` with terms `T`."

**Lean.**

```lean
-- prop_3_20 · IASCrossingSets.lean
theorem prop_3_20 {T : TermSet C} {A : Set (Atom C)} {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) :
    IsFreest T (posTh T A ∪ R) (crossSet (Omega T A) R)
```

**Reading.** For a set `R` of duples of `T`: `crossSet (Omega T A) R` is freest for
`posTh T A ∪ R`.

**Correspondence.** *Exact*, carrier-free.

**Proof.** The paper's.

## Corollary 3.21 — existence and uniqueness of freest models
`corollary:freest_models` · `cor_3_21_1_models`, `cor_3_21_1_freest`, `cor_3_21_1_unique`, `cor_3_21_2` · IASCrossingSets.lean

**Paper.** "(1) For every set `R` of duples of `T`, the freest model `F_{C;T}(R)` of
Definition 3.12 exists and is unique up to an interpretation-preserving isomorphism. It is the
semilattice spawned with terms `T`, Proposition 2.21, by all the atoms over `C` that
discriminate no duple of `R`, `⊖_C` among them. (2) If `M` is a semilattice over `C` with
terms `T` and `R` is a finite set of duples of `M`, Definitions 3.16 and 3.17 give the same
semilattice `□_R M`, the freest model of `Th₀⁺(M) ∪ R⁺`."

**Lean.**

```lean
-- cor_3_21_1_models · IASCrossingSets.lean
theorem cor_3_21_1_models {T : TermSet C} {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) :
    R ⊆ (spawned T (crossSet (Set.univ : Set (Atom C)) R)).posTh

-- cor_3_21_1_freest · IASCrossingSets.lean
theorem cor_3_21_1_freest {T : TermSet C} {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) {N : Type w} [SemilatticeSup N]
    (Q : Presentation C N) (hT : Q.T = T) (hQ : R ⊆ Q.posTh) :
    FreerOrAsFree (spawned T (crossSet (Set.univ : Set (Atom C)) R)) Q

-- cor_3_21_1_unique · IASCrossingSets.lean
theorem cor_3_21_1_unique {T : TermSet C} {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) {N : Type w} [SemilatticeSup N]
    (P : Presentation C N) (hT : P.T = T) (hP : R ⊆ P.posTh)
    (hfreest : FreerOrAsFree P
      (spawned T (crossSet (Set.univ : Set (Atom C)) R))) :
    Presentation.InterpIso P (spawned T (crossSet (Set.univ : Set (Atom C)) R))

-- cor_3_21_2 · IASCrossingSets.lean
theorem cor_3_21_2 {T : TermSet C} {A : Set (Atom C)} {R : Set (Duple C)}
    {L : List (Duple C)} (hL : ∀ r ∈ L, IsDupleOf T r)
    (hRL : R = {d | d ∈ L}) :
    posTh T (crossSet (Omega T A) R) = posTh T (crossList A L)
```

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
no label in the text · `SupCongruence` · IASSupCongruence.lean

**Paper.** "A congruence on a semilattice `M` is an equivalence relation `θ` on `M` that is
compatible with the semilattice operation in `M`. More concretely,
`a₁ θ b₁ ∧ a₂ θ b₂ ⇒ (a₁ ⊙ a₂) θ (b₁ ⊙ b₂)`." The prose after it recalls the lattice of
congruences, the principal congruence `Θ(a, b)`, "the smallest congruence in which `a` and
`b` are in the same equivalence class", the quotient `M/θ` and the projection `π_θ`.

**Lean.**

```lean
-- SupCongruence · IASSupCongruence.lean
structure SupCongruence (M : Type v) [SemilatticeSup M] extends Setoid M where
  sup_congr : ∀ {a b c d : M}, r a b → r c d → r (a ⊔ c) (b ⊔ d)

-- SupCongruence.rel · IASSupCongruence.lean
def rel (θ : SupCongruence M) (a b : M) : Prop := θ.toSetoid.r a b

-- SupCongruence.le_def · IASSupCongruence.lean
theorem le_def {θ σ : SupCongruence M} :
    θ ≤ σ ↔ ∀ a b, θ.rel a b → σ.rel a b

-- SupCongruence.principal · IASSupCongruence.lean
def principal (a b : M) : SupCongruence M :=
  sInf {θ | θ.rel a b}

-- SupCongruence.principal_le_iff · IASSupCongruence.lean
theorem principal_le_iff {a b : M} {θ : SupCongruence M} :
    principal a b ≤ θ ↔ θ.rel a b

-- SupCongruence.sSup · IASSupCongruence.lean
def sSup (S : Set (SupCongruence M)) : SupCongruence M :=
  sInf {θ | ∀ σ ∈ S, σ ≤ θ}

-- SupCongruence.Quot · IASSupCongruence.lean
def Quot (θ : SupCongruence M) : Type v := Quotient θ.toSetoid

-- SupCongruence.proj · IASSupCongruence.lean
def proj (θ : SupCongruence M) (a : M) : θ.Quot := Quotient.mk θ.toSetoid a
```

**Reading.** A `SupCongruence M` is an equivalence relation on `M` (`Setoid`) such that
`a θ b` and `c θ d` imply `(a ⊔ c) θ (b ⊔ d)`; `θ.rel a b` is "`a θ b`". Congruences are
ordered by inclusion. `principal a b` is the intersection of the congruences relating `a` and
`b`, so it is below `θ` exactly when `θ` relates them. `sSup S` is the join of a set of
congruences, the least congruence above all of them. `θ.Quot` is `M/θ`, a semilattice, and
`θ.proj` is `π_θ`.

**Correspondence.** *Exact*. The lattice operations are defined from the intersection
(`sInf`), which is how the paper describes them.

## The congruence `θ_R` and the homomorphism `h_R` (prose before Theorem 3.26)
`Presentation.crossingCongruence`, `Presentation.crossHom`, `FreerHom.ker` · IASCongruences.lean

**Paper.** "Let `R` be a set of duples of `M`. Here `□_R M` is the full crossing of
Definition 3.17, computed from `Ω(M)` … We set `θ_R = ∨_{(r_L, r_R)∈R} Θ(r_R, r_L ⊙ r_R)`,
where terms stand for their interpretations in `M`. By Proposition 3.20, `□_R M ⊨ Th₀⁺(M)`,
so `M` is freer or as free as `□_R M`, and Proposition 3.6 provides a surjective,
interpretation-preserving homomorphism `h_R : M → □_R M`. By the Homomorphism Theorem,
`□_R M ≅ M/ker h_R`, and we write `□_R M = M/θ` when `θ = ker h_R`."

**Lean.**

```lean
variable (P : Presentation C M) {A : Set (Atom C)}
-- Presentation.crossingCongruence · IASCongruences.lean
def crossingCongruence (R : Set (Duple C)) : SupCongruence M :=
  SupCongruence.sSup {θ | ∃ r ∈ R, ∃ (h1 : P.T.mem r.1) (h2 : P.T.mem r.2),
    θ = SupCongruence.principal (P.nu ⟨r.2, h2⟩)
      (P.nu ⟨r.1, h1⟩ ⊔ P.nu ⟨r.2, h2⟩)}

-- Presentation.crossHom · IASCongruences.lean
noncomputable def crossHom (h : Atomizes P A) {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    FreerHom P (spawned P.T (crossSet (_root_.Omega P.T A) R))

variable {N : Type w} [SemilatticeSup N] {P : Presentation C M} {Q : Presentation C N}
-- FreerHom.ker · IASCongruences.lean
def ker (f : FreerHom P Q) : SupCongruence M

-- FreerHom.ker_rel · IASCongruences.lean
theorem ker_rel (f : FreerHom P Q) (x y : M) :
    f.ker.rel x y ↔ f.toFun x = f.toFun y

-- Presentation.kerCongruence · IASCongruences.lean
def kerCongruence (h : Atomizes P A) {W : Set (Atom C)}
    (hW : W ⊆ P.Omega) : SupCongruence M

-- Presentation.kerCongruence_rel · IASCongruences.lean
theorem kerCongruence_rel (h : Atomizes P A) {W : Set (Atom C)}
    (hW : W ⊆ P.Omega) {x y : M} :
    (P.kerCongruence h hW).rel x y ↔
      (∀ φ ∈ W, P.lo φ x → P.lo φ y) ∧ (∀ φ ∈ W, P.lo φ y → P.lo φ x)

variable (P : Presentation C M)
-- Presentation.quot · IASCongruences.lean
def quot (θ : SupCongruence M) (halign : P.Aligned θ) :
    Presentation C θ.Quot where
  T := P.T
  nu := P.quotMap θ
  nu_isLUB := halign
  nu_surjective := θ.proj_surjective.comp P.nu_surjective

-- Presentation.quot_ker_interpIso · IASAlignment.lean
theorem quot_ker_interpIso {N : Type w} [SemilatticeSup N] (Q : Presentation C N)
    (hT : P.T = Q.T) (f : FreerHom P Q) :
    InterpIso (P.quot f.ker (P.lem_3_24_ca Q hT f)) Q
```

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
`definition:aligned` · `Presentation.Aligned` · IASCongruences.lean

**Paper.** "Let `θ` be a congruence on a semilattice `M` over `C` with terms `T`. Since
`c ≤ ν_M(t)` for every `c ∈ C(t)`, `π_θ(ν_M(t))` is an upper bound in `M/θ` of the classes
`π_θ(c)`, `c ∈ C(t)`. We say that `θ` is *`T`-aligned* if, for every `t ∈ T`, `π_θ(ν_M(t))`
is the least upper bound of these classes."

**Lean.**

```lean
variable (P : Presentation C M)
-- Presentation.Aligned · IASCongruences.lean
def Aligned (θ : SupCongruence M) : Prop :=
  ∀ t : Free P.T,
    IsLUB ((fun c => θ.proj (P.nu (Free.const P.T c))) '' t.constants)
      (θ.proj (P.nu t))

-- Presentation.aligned_iff_rel · IASCongruences.lean
theorem aligned_iff_rel (θ : SupCongruence M) :
    P.Aligned θ ↔ ∀ (t : Free P.T) (m : M),
      (∀ c ∈ t.constants, θ.rel (P.nu (Free.const P.T c) ⊔ m) m) →
        θ.rel (P.nu t ⊔ m) m
```

**Reading.** `P.Aligned θ`: for every term `t`, the class of `ν_M(t)` is the least upper
bound in `M/θ` of the classes of the constants of `t`. Equivalently, on elements: for every
term `t` and every `m`, if `(c ⊔ m) θ m` for every constant `c` of `t`, then
`(ν_M(t) ⊔ m) θ m`.

**Correspondence.** *Exact*. `aligned_iff_rel` restates it in `M`, using that
`π_θ(x) ≤ π_θ(y)` if and only if `(x ⊙ y, y) ∈ θ`; it is the form of Cor 3.27.

## Lemma 3.24 — characterizations of alignment
`lemma:aligned` · `Presentation.lem_3_24_ab`, `Presentation.lem_3_24_bc`, `Presentation.lem_3_24_ca`, `Presentation.lem_3_24_posTh`, `Presentation.lem_3_24_finitary` · IASAlignment.lean

**Paper.** "Let `θ` be a congruence on a semilattice `M` over `C` with terms `T`. The
following are equivalent. (a) `θ` is `T`-aligned. (b) `M/θ` is a semilattice over `C` through
`π_θ`, `T` is a set of terms for `M/θ`, and `ν_{M/θ} = π_θ ∘ ν_M`. (c) `θ = ker f` for a
surjective, interpretation-preserving homomorphism `f : M → N` onto a semilattice `N` over
`C` with terms `T`. If `θ` is `T`-aligned, then `M/θ ⊨ Th₀⁺(M)`. If every term of `T` is
finite, every congruence on `M` is `T`-aligned."

**Lean.**

```lean
variable (P : Presentation C M)
-- Presentation.lem_3_24_ab · IASAlignment.lean
theorem lem_3_24_ab (θ : SupCongruence M) (halign : P.Aligned θ) :
    ∃ Q : Presentation C θ.Quot, Q.T = P.T ∧
      ∀ (X : Set C) (h1 : P.T.mem X) (h2 : Q.T.mem X),
        Q.nu ⟨X, h2⟩ = θ.proj (P.nu ⟨X, h1⟩)

-- Presentation.lem_3_24_bc · IASAlignment.lean
theorem lem_3_24_bc (θ : SupCongruence M) (Q : Presentation C θ.Quot)
    (_hT : Q.T = P.T)
    (hnu : ∀ (X : Set C) (h1 : P.T.mem X) (h2 : Q.T.mem X),
      Q.nu ⟨X, h2⟩ = θ.proj (P.nu ⟨X, h1⟩)) :
    ∃ f : FreerHom P Q, f.ker = θ

-- Presentation.lem_3_24_ca · IASAlignment.lean
theorem lem_3_24_ca {N : Type w} [SemilatticeSup N] (Q : Presentation C N)
    (hT : P.T = Q.T) (f : FreerHom P Q) : P.Aligned f.ker

-- Presentation.lem_3_24_posTh · IASAlignment.lean
theorem lem_3_24_posTh (θ : SupCongruence M) (halign : P.Aligned θ) :
    P.posTh ⊆ (P.quot θ halign).posTh

-- Presentation.lem_3_24_finitary · IASAlignment.lean
theorem lem_3_24_finitary (θ : SupCongruence M) (hfin : P.T.IsFinitary) :
    P.Aligned θ
```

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
`lemma:principal_aligned` · `SupCongruence.lem_3_25_1`, `SupCongruence.lem_3_25_1_greatest`, `Presentation.lem_3_25_2`, `Presentation.lem_3_25` · IASSupCongruence.lean, IASAlignment.lean

**Paper.** "(1) If `u ≤ v` in `M`, then `x Θ(u, v) y` if and only if `x = y`, or `u ≤ x`,
`u ≤ y` and `x ⊙ v = y ⊙ v`. In particular, every class of `Θ(u, v)` has a greatest element.
(2) Every congruence on `M` whose classes have greatest elements is `T`-aligned.
Consequently, `Θ(b, a ⊙ b)` is `T`-aligned for all `a, b ∈ M`."

**Lean.**

```lean
-- SupCongruence.lem_3_25_1 · IASSupCongruence.lean
theorem lem_3_25_1 {u v : M} (huv : u ≤ v) (x y : M) :
    (principal u v).rel x y ↔ x = y ∨ (u ≤ x ∧ u ≤ y ∧ x ⊔ v = y ⊔ v)

-- SupCongruence.lem_3_25_1_greatest · IASSupCongruence.lean
theorem lem_3_25_1_greatest {u v : M} (huv : u ≤ v) (x : M) :
    ∃ m : M, (principal u v).rel m x ∧ ∀ z : M, (principal u v).rel z x → z ≤ m

variable (P : Presentation C M)
-- Presentation.lem_3_25_2 · IASAlignment.lean
theorem lem_3_25_2 (θ : SupCongruence M)
    (hmax : ∀ x : M, ∃ m : M, θ.rel m x ∧ ∀ z : M, θ.rel z x → z ≤ m) :
    P.Aligned θ

-- Presentation.lem_3_25 · IASAlignment.lean
theorem lem_3_25 (a b : M) : P.Aligned (SupCongruence.principal b (a ⊔ b))
```

**Reading.** (1) As stated; and for `u ≤ v` every `x` has an element `m` related to it that
is above every element related to `x`. (2) If every class of `θ` has such a greatest
element, `θ` is aligned. Hence `Θ(b, a ⊔ b)` is aligned.

**Correspondence.** *Exact*. (1) is a statement about semilattices and does not mention
constants or terms.

**Proof.** The paper's.

## Theorem 3.26 — full crossing and congruences
`theorem:congruences` · `Presentation.thm_3_26_hR`, `Presentation.thm_3_26_iff`, `Presentation.thm_3_26_1`, `Presentation.thm_3_26_2`, `Presentation.thm_3_26_3` · IASAlignment.lean

**Paper.** "Let `M` be a semilattice over a set of constants `C` and terms `T`, let `a` and
`b` be regular elements of `M` and let `R` be a set of duples of `M`. Then `ker h_R` is the
least `T`-aligned congruence on `M` containing `θ_R`. In particular, `□_R M = M/θ_R` if and
only if `θ_R` is `T`-aligned. Moreover, (1) `□_{a≤b} M = M/Θ(b, a ⊙ b)`; (2) if `R` is
finite, `□_R M = M/θ_R`, and every finitely generated congruence on `M` is `T`-aligned; (3)
`M/Θ(a, b) = □_{a≤b} □_{b≤a} M`."

**Lean.**

```lean
variable (P : Presentation C M)
variable {A : Set (Atom C)}
-- Presentation.thm_3_26_hR · IASAlignment.lean
theorem thm_3_26_hR (h : Atomizes P A) {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    IsLeast {θ : SupCongruence M | P.Aligned θ ∧ P.crossingCongruence R ≤ θ}
      (P.crossHom h hR).ker

-- Presentation.thm_3_26 · IASAlignment.lean
theorem thm_3_26 (h : Atomizes P A) {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    IsLeast {θ : SupCongruence M | P.Aligned θ ∧ P.crossingCongruence R ≤ θ}
      (P.kerCongruence h (P.crossSet_subset_presentation_Omega h R))

-- Presentation.thm_3_26_iff · IASAlignment.lean
theorem thm_3_26_iff (h : Atomizes P A) {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    P.crossingCongruence R =
        P.kerCongruence h (P.crossSet_subset_presentation_Omega h R) ↔
      P.Aligned (P.crossingCongruence R)
```

```lean
variable (P : Presentation C M)
variable {A : Set (Atom C)}
-- Presentation.thm_3_26_1 · IASAlignment.lean
theorem thm_3_26_1 (h : Atomizes P A) {r : Duple C}
    (hr : IsDupleOf P.T r) :
    Atomizes
      (P.quot (SupCongruence.principal (P.nu ⟨r.2, hr.2⟩)
          (P.nu ⟨r.1, hr.1⟩ ⊔ P.nu ⟨r.2, hr.2⟩))
        (P.thm_3_26_1_aligned hr))
      (fullCross A r)

-- Presentation.thm_3_26_2_hR · IASAlignment.lean
theorem thm_3_26_2_hR (h : Atomizes P A) {R : Set (Duple C)} (hfin : R.Finite)
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    P.crossingCongruence R = (P.crossHom h hR).ker

-- Presentation.thm_3_26_2 · IASAlignment.lean
theorem thm_3_26_2 (h : Atomizes P A) {R : Set (Duple C)} (hfin : R.Finite)
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    P.crossingCongruence R =
      P.kerCongruence h (P.crossSet_subset_presentation_Omega h R)

-- Presentation.thm_3_26_2_atomizes · IASAlignment.lean
theorem thm_3_26_2_atomizes [Nonempty C] (h : Atomizes P A)
    {R : Set (Duple C)} (hfin : R.Finite) (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    Atomizes
      (P.quot (P.crossingCongruence R) (P.thm_3_26_2_aligned hfin hR))
      (crossSet (_root_.Omega P.T A) R)

-- Presentation.fgCongruence · IASAlignment.lean
def fgCongruence (S : Set (Free P.T × Free P.T)) : SupCongruence M :=
  SupCongruence.sSup {θ | ∃ p ∈ S, θ = SupCongruence.principal (P.nu p.1) (P.nu p.2)}

-- Presentation.thm_3_26_2_fg · IASAlignment.lean
theorem thm_3_26_2_fg (S : Set (Free P.T × Free P.T)) (hS : S.Finite) :
    P.Aligned (P.fgCongruence S)

-- Presentation.thm_3_26_3 · IASAlignment.lean
theorem thm_3_26_3 [Nonempty C] (h : Atomizes P A) {r : Duple C}
    (hr : IsDupleOf P.T r) :
    Atomizes
      (P.quot (SupCongruence.principal (P.nu ⟨r.1, hr.1⟩)
          (P.nu ⟨r.2, hr.2⟩))
        (P.thm_3_26_3_aligned hr))
      (crossList A [(r.2, r.1), r])
```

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
`corollary:compactness` · `Presentation.cor_3_27` · IASAlignment.lean

**Paper.** "Let `M` be a semilattice over `C` with terms `T` and let `R` be a set of duples
of `M`. Then `θ_R` is `T`-aligned, that is, `□_R M = M/θ_R`, if and only if, whenever `t ∈ T`
and `m ∈ M` satisfy `(c ⊙ m, m) ∈ θ_R` for every `c ∈ C(t)`, there is a finite `R₀ ⊆ R` with
`(c ⊙ m, m) ∈ θ_{R₀}` for every `c ∈ C(t)`."

**Lean.**

```lean
variable (P : Presentation C M)
-- Presentation.cor_3_27 · IASAlignment.lean
theorem cor_3_27 {R : Set (Duple C)} (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    P.Aligned (P.crossingCongruence R) ↔
      ∀ (t : Free P.T) (m : M),
        (∀ c ∈ t.constants,
            (P.crossingCongruence R).rel (P.nu (Free.const P.T c) ⊔ m) m) →
          ∃ R₀ : Set (Duple C), R₀ ⊆ R ∧ R₀.Finite ∧
            ∀ c ∈ t.constants,
              (P.crossingCongruence R₀).rel (P.nu (Free.const P.T c) ⊔ m) m

-- Presentation.crossingCongruence_rel_iff_exists_finite · IASAlignment.lean
theorem crossingCongruence_rel_iff_exists_finite {R : Set (Duple C)} {x y : M} :
    (P.crossingCongruence R).rel x y ↔
      ∃ R₀ : Set (Duple C), R₀ ⊆ R ∧ R₀.Finite ∧ (P.crossingCongruence R₀).rel x y
```

**Reading.** For a set `R` of duples of `M`: `θ_R` is aligned if and only if, for every term
`t` and element `m` with `(c ⊔ m) θ_R m` for all constants `c` of `t`, some finite `R₀ ⊆ R`
has `(c ⊔ m) θ_{R₀} m` for all those `c`. Also: `x θ_R y` if and only if `x θ_{R₀} y` for
some finite `R₀ ⊆ R`.

**Correspondence.** *Exact*; "that is, `□_R M = M/θ_R`" is `thm_3_26_iff`.

**Proof.** The paper's; `θ_R` is the directed union of the `θ_{R₀}`.

## Prose after Corollary 3.27
`Presentation.ker_nu_aligned`, `Presentation.quot_ker_nu_interpIso` · IASAlignment.lean

**Paper.** "The kernel of `ν_M : F_{C;T}(∅) → M` is a `T`-aligned congruence on
`F_{C;T}(∅)`, by Lemma 3.24, and `M = F_{C;T}(∅)/ker ν_M`."

**Lean.**

```lean
variable {C : Type u} {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
variable {P : Presentation C M} {Q : Presentation C N}
-- FreerHom.nu · IASFreedom.lean
def nu (P : Presentation C M) : FreerHom (Pfree P.T) P

variable (P : Presentation C M)
-- Presentation.ker_nu_aligned · IASAlignment.lean
theorem ker_nu_aligned : (Pfree P.T).Aligned (FreerHom.nu P).ker

-- Presentation.quot_ker_nu_interpIso · IASAlignment.lean
theorem quot_ker_nu_interpIso :
    InterpIso ((Pfree P.T).quot (FreerHom.nu P).ker P.ker_nu_aligned) P
```

**Reading.** `FreerHom.nu P` is `ν_M` as a surjective interpretation-preserving homomorphism
from `F_{C;T}(∅)` to `M`. Its kernel is aligned, and the quotient of `F_{C;T}(∅)` by it is
isomorphic to `M` by an interpretation-preserving isomorphism.

**Correspondence.** *Exact*; the equality `M = F_{C;T}(∅)/ker ν_M` is an isomorphism.
