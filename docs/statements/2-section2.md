# Part 2 — The results of Section 2

Remarks 2.11 and 2.12, Propositions 2.13, 2.14, 2.17–2.21 and Theorem 2.22, followed by the
sentences of the running text of §2 that the library states. The definitions are in Part 1.
What the paper says in §2 about the ascending chain `c₀ < c₁ < ⋯ < c_∞` is in Part 5.

Notation in force. A semilattice `M` over `C` with terms `T` is `P : Presentation C M`
(Def 2.6); `ν_M(t)` is `P.nu t`; "`A` atomizes `M`" is `Atomizes P A` (Def 2.10); `φ < x` for
an element `x` is `P.lo φ x`, and `φ < t` for a term or a set of constants is `Free.lo φ t`,
`φ.loSet X` (Def 2.15); `L^a_M(x)` relative to `A` is `P.La A x`; `Ω(M)` is `P.Omega`;
`F_{C;T}(∅)` as a semilattice over `C` with terms `T` is `Pfree T`.

---

## Remark 2.11 — the order of `F_{C;T}(∅)`
no label in the text · `Free.le_iff_constants_subset` · IASBasic.lean

**Paper.** "The order relation in `F_{C;T}(∅)` is characterized by the fact that given
`t, s ∈ T`, `F_{C;T}(∅) ⊨ t ≤ s` if and only if `C(t) ⊆ C(s)`."

**Lean.**

```lean
variable {T : TermSet C}
-- Free.le_iff_constants_subset · IASBasic.lean
theorem le_iff_constants_subset {t s : Free T} :
    t ≤ s ↔ t.constants ⊆ s.constants
```

**Reading.** For terms `t`, `s` of `T`: `t ≤ s` in `Free T` if and only if the constants of
`t` are among those of `s`.

**Correspondence.** *Exact*.

## Remark 2.12 — the axiom (AS4f)
no label in the text · `AxAS4f`, `SpelledAxioms.as4f`, `rem_2_12_as4_of_as4f` · IASAxiomLemmas.lean

**Paper.** "In [MarPol21], (AS4) is formulated as (AS4f)
`∀φ ∀a ∀b (φ < a ⊙ b ⇔ (φ < a) ∨ (φ < b))`. Both formulations are equivalent when every term
of `T` is finite, in particular in the finite case, since (AS4) then follows from applying
(AS4f) finitely many times. With infinite terms, (AS4f) alone would not determine whether an
atom is lower than an infinite join of constants none of which is in its upper constant
segment, which is why (AS4) is stated for whole terms." The remark then observes that (AS4)
quantifies over the terms of `T`, not over every family whose join exists in `M`, with the
ascending chain as an instance.

**Lean.**

```lean
variable (le : M → M → Prop) (lo : Atom C → M → Prop) (atoms : Set (Atom C))
-- AxAS4f · IASAxiomLemmas.lean
def AxAS4f : Prop := ∀ φ ∈ atoms, ∀ a b : M, lo φ (a ⊔ b) ↔ lo φ a ∨ lo φ b

-- SpelledAxioms.as4f · IASAxiomLemmas.lean
theorem SpelledAxioms.as4f {P : Presentation C M} {A : Set (Atom C)}
    {lo : Atom C → M → Prop} (h : SpelledAxioms P A lo) : AxAS4f lo A

-- rem_2_12_as4_of_as4f · IASAxiomLemmas.lean
theorem rem_2_12_as4_of_as4f {P : Presentation C M} (hfin : P.T.IsFinitary)
    {A : Set (Atom C)} {lo : Atom C → M → Prop} (h4 : AxAS4f lo A) :
    ∀ φ ∈ A, ∀ t : Free P.T,
      lo φ (P.nu t) ↔ ∃ c ∈ t.constants, lo φ (P.constM c)

variable {P : Presentation C M} {A : Set (Atom C)}
-- Atomizes.lo_sup · IASAxiomLemmas.lean
theorem lo_sup (h : Atomizes P A) {φ : Atom C} (hφ : φ ∈ A) (x y : M) :
    P.lo φ (x ⊔ y) ↔ P.lo φ x ∨ P.lo φ y
```

**Reading.** `AxAS4f lo atoms`: for the relation `lo` and the set `atoms`, every atom is
lower than `a ⊙ b` if and only if it is lower than `a` or lower than `b`. The axioms of
Def 2.10 imply it (`SpelledAxioms.as4f`). Conversely, if every term of `T` is finite, a
relation that satisfies (AS4f) satisfies (AS4): `φ < ν_M(t)` if and only if `φ < c` for some
constant `c` of `t`. In a semilattice atomized by `A`, (AS4f) holds for the relation `P.lo`.

**Correspondence.** *Exact*: the definition of (AS4f), and the two implications of "both
formulations are equivalent when every term of `T` is finite". The first implication needs
no hypothesis on the terms. The instance on the ascending chain is in Part 5 (`isLUB_sm_PF`,
`phiInf_lower`).

**Proof.** The paper's: (AS4) for a finite term by induction on its set of constants,
applying (AS4f) once at each step.

## Proposition 2.13 — (AS3) and (AS3b)
no label in the text · `prop_2_13_1`, `prop_2_13_2`, `prop_2_13_3` · IASAxiomLemmas.lean

**Paper.** With (AS3b) `∀a ∀b (a ≤ b ⇔ a ⊙ b = b)`, where "`≤` may be regarded as a partial
order on regular elements and atoms that is not a priori tied to `⊙`": "Assume (AS4). Then,
(1) (AS3) implies (AS3b). (2) If `∀a ∀b (∀φ ((φ < a) ⇔ (φ < b)) ⇒ (a = b))`, then (AS3b)
implies (AS3). (3) (AS3) implies `∀a ∀b (∀φ ((φ < a) ⇔ (φ < b)) ⇒ (a = b))`."

**Lean.**

```lean
variable (le : M → M → Prop) (lo : Atom C → M → Prop) (atoms : Set (Atom C))
-- AxAS3 · IASAxiomLemmas.lean
def AxAS3 : Prop := ∀ a b : M, le a b ↔ ¬ ∃ φ ∈ atoms, lo φ a ∧ ¬ lo φ b

-- AxAS3b · IASAxiomLemmas.lean
def AxAS3b : Prop := ∀ a b : M, le a b ↔ a ⊔ b = b

-- AxAntisymm · IASAxiomLemmas.lean
def AxAntisymm : Prop := ∀ a b : M, le a b → le b a → a = b

-- Determined · IASAxiomLemmas.lean
def Determined : Prop := ∀ a b : M, (∀ φ ∈ atoms, lo φ a ↔ lo φ b) → a = b

-- prop_2_13_1 · IASAxiomLemmas.lean
theorem prop_2_13_1 (h4 : AxAS4f lo atoms) (hanti : AxAntisymm le)
    (h3 : AxAS3 le lo atoms) : AxAS3b le

-- prop_2_13_2 · IASAxiomLemmas.lean
theorem prop_2_13_2 (h4 : AxAS4f lo atoms) (hdet : Determined lo atoms)
    (h3b : AxAS3b le) : AxAS3 le lo atoms

-- prop_2_13_3 · IASAxiomLemmas.lean
theorem prop_2_13_3 (_h4 : AxAS4f lo atoms) (hanti : AxAntisymm le)
    (h3 : AxAS3 le lo atoms) : Determined lo atoms
```

**Reading.** `le` is a relation on `M`, `lo` a relation between atoms and elements, `atoms`
a set of atoms; `⊔` is the join of `M`. `AxAS3` and `AxAS3b` are the two axioms for these
relations, `AxAntisymm` says that `le` is antisymmetric, and `Determined` that two elements
with the same atoms below them are equal. (1) (AS4f), antisymmetry and (AS3) give (AS3b).
(2) (AS4f), `Determined` and (AS3b) give (AS3). (3) Antisymmetry and (AS3) give
`Determined`.

**Correspondence.** *Encoded*. The three parts are stated for abstract relations, which is
the paper's "not a priori tied to `⊙`". "Assume (AS4)" enters through its consequence (AS4f)
(Rem 2.12), the form the proof uses: `φ < a ⊙ b ⇔ φ < a ∨ φ < b`. "`≤` is a partial order"
enters as antisymmetry, the only property of an order that the proof uses. In (3) the
hypothesis (AS4f) is not used; it is kept, with the name `_h4`.

**Proof.** The paper's.

## Proposition 2.14 — atomizations and the order
`proposition:atomizations_and_order` · `Presentation.prop_2_14_1`, `Atomizes.prop_2_14_2`, `Atomizes.prop_2_14_3`, `Atomizes.prop_2_14_4`, `Presentation.prop_2_14_4_isLUB`, `Atomizes.prop_2_14_5` · IASAxiomLemmas.lean

**Paper.** "Let `M` be an atomized semilattice over `C` with terms `T`. Let `t ∈ F_{C;T}(∅)`
be a term and consider `ν_M(t)`. Let `φ` be an atom, `c ∈ C` a constant and `a, b` regular
elements. (1) `∀t ∀c (c ∈ C(t) ⇒ ν_M(c) ≤ ν_M(t))`; (2)
`φ < ν_M(t) ⇔ ∃c : ((c ∈ C(t)) ∧ (φ < ν_M(c)))`; (3)
`∀a ∀t ((a = ν_M(t)) ⇒ L^a_M(a) = {φ an atom of M | C(t) ∩ Uᶜ(φ) ≠ ∅})`; (4) if `t_i ∈ T`,
`i ∈ I`, are terms such that `∪_i t_i ∈ T`, then `⊙_i ν_M(t_i) = ν_M(∪_i t_i)` and
`L^a_M(⊙_i ν_M(t_i)) = ∪_i L^a_M(ν_M(t_i))`; (5) `a ≤ b ⇔ L^a_M(a) ⊆ L^a_M(b)`."

**Lean.**

```lean
variable (P : Presentation C M)
-- Presentation.prop_2_14_1 · IASAxiomLemmas.lean
theorem prop_2_14_1 (t : Free P.T) {c : C} (hc : c ∈ t.constants) :
    P.constM c ≤ P.nu t

variable {P : Presentation C M} {A : Set (Atom C)}
-- Atomizes.prop_2_14_2 · IASAxiomLemmas.lean
theorem prop_2_14_2 (h : Atomizes P A) {φ : Atom C} (hφ : φ ∈ A)
    (t : Free P.T) :
    P.lo φ (P.nu t) ↔ ∃ c ∈ t.constants, P.lo φ (P.constM c)

-- Atomizes.prop_2_14_3 · IASAxiomLemmas.lean
theorem prop_2_14_3 (h : Atomizes P A) {a : M} {t : Free P.T}
    (ha : a = P.nu t) :
    P.La A a = {φ | φ ∈ A ∧ (t.constants ∩ φ.Uc).Nonempty}

-- Presentation.prop_2_14_4_isLUB · IASAxiomLemmas.lean
theorem prop_2_14_4_isLUB {ι : Sort*} (f : ι → Free P.T)
    (hU : P.T.mem (⋃ i, ((f i : Set C)))) :
    IsLUB (Set.range fun i => P.nu (f i)) (P.nu ⟨⋃ i, ((f i : Set C)), hU⟩)

-- Atomizes.prop_2_14_4 · IASAxiomLemmas.lean
theorem prop_2_14_4 (h : Atomizes P A) {ι : Sort*} (f : ι → Free P.T)
    (hU : P.T.mem (⋃ i, ((f i : Set C)))) :
    P.La A (P.nu ⟨⋃ i, ((f i : Set C)), hU⟩) = ⋃ i, P.La A (P.nu (f i))

-- Atomizes.prop_2_14_5 · IASAxiomLemmas.lean
theorem prop_2_14_5 (h : Atomizes P A) (a b : M) :
    a ≤ b ↔ P.La A a ⊆ P.La A b
```

**Reading.** (1) The interpretation of a constant of `t` is below `ν_M(t)`. (2) For an atom
`φ` of the atomization `A`: `φ < ν_M(t)` if and only if `φ` is lower than a constant of `t`.
(3) If `a = ν_M(t)`, the atoms of `A` lower than `a` are the atoms of `A` whose upper
constant segment meets `C(t)`. (4) For a family of terms `f i` whose union is a term:
`ν_M` of the union is the least upper bound of the `ν_M(f i)`, and its lower atomic segment
is the union of theirs. (5) `a ≤ b` if and only if `L^a_M(a) ⊆ L^a_M(b)`.

**Correspondence.** *Exact* for (1), (2), (3), (5). (4) is *encoded*: the join `⊙_i` of an
infinite family is a least upper bound (`IsLUB`), the only meaning it has in a semilattice;
the first equality is `prop_2_14_4_isLUB`, the second `prop_2_14_4`. (1) and the first half
of (4) hold in every semilattice over `C` with terms `T`, atomized or not, and are stated so.

**Proof.** The paper's.

## Proposition 2.17 — adding atoms to an atomization of `F_{C;T}(∅)`
`proposition:all_atoms_fit_freest` · `prop_2_17` · IASCompatibleAtoms.lean

**Paper.** "Let `C` be a set of constants and let `T` be a set of terms over `C`. If `A` is a
set of atoms that atomizes `F_{C;T}(∅)` and `{ψ_i | i ∈ I}` is any set of atoms, then
`A ∪ {ψ_i | i ∈ I}` is an atomization for `F_{C;T}(∅)`." After it: "In particular, the set of
all atoms defined over `C` would atomize `F_{C;T}(∅)`."

**Lean.**

```lean
-- Pfree · IASPresentation.lean
def Pfree (T : TermSet C) : Presentation C (Free T) where
  T := T
  nu := id
  nu_isLUB := fun t => Free.isLUB_const_image t
  nu_surjective := Function.surjective_id

-- prop_2_17 · IASCompatibleAtoms.lean
theorem prop_2_17 (T : TermSet C) {A : Set (Atom C)} (h : Atomizes (Pfree T) A)
    (B : Set (Atom C)) : Atomizes (Pfree T) (A ∪ B)

-- univ_atomizes_Pfree · IASCompatibleAtoms.lean
theorem univ_atomizes_Pfree (T : TermSet C) :
    Atomizes (Pfree T) (Set.univ : Set (Atom C))

-- Omega_Pfree_eq_univ · IASCompatibleAtoms.lean
theorem Omega_Pfree_eq_univ (T : TermSet C) : (Pfree T).Omega = Set.univ
```

**Reading.** `Pfree T` is `F_{C;T}(∅)` as a semilattice over `C` with terms `T`: its `ν` is
the identity. If `A` atomizes it, so does `A ∪ B` for every set of atoms `B`. The set of all
atoms atomizes it, and every atom is compatible with it.

**Correspondence.** *Exact*; the family `{ψ_i}` is the set `B`.

**Proof.** The paper's: every atom over `C` is compatible with `F_{C;T}(∅)`.

## Proposition 2.18 — the atoms `ψ_c` atomize `F_{C;T}(∅)`
`proposition:freest_admits_atomization` · `prop_2_18` · IASCompatibleAtoms.lean

**Paper.** "Let `A = {ψ_c :< {c} | c ∈ C}`. Then `A` atomizes `F_{C;T}(∅)`."

**Lean.**

```lean
-- prop_2_18 · IASCompatibleAtoms.lean
theorem prop_2_18 (T : TermSet C) :
    Atomizes (Pfree T) (Set.range (Atom.single : C → Atom C))
```

**Reading.** The set of the atoms `Atom.single c`, `c ∈ C`, atomizes `Pfree T`.

**Correspondence.** *Exact*.

## Proposition 2.19 — atoms and the freest model
`proposition:atoms_and_freest_model` · `Presentation.prop_2_19_1`, `Atomizes.prop_2_19_2` · IASCompatibleAtoms.lean

**Paper.** "Let `M` be a semilattice over `C` with terms `T`, regarded as atomized by `Ω(M)`,
which atomizes every semilattice, Theorem 3.19. Let `t, s ∈ F_{C;T}(∅)` be two terms. Let `φ`
be an atom over `C` and `ν_M : F_{C;T}(∅) → M` the natural homomorphism. (1)
`(F_{C;T}(∅) ⊨ (t ≤ s)) ⇒ M ⊨ (ν_M(t) ≤ ν_M(s))`; (2)
`(φ ∈ M) ∧ (F_{C;T}(∅) ⊨ (φ < s)) ⇔ M ⊨ (φ < ν_M(s))`."

**Lean.**

```lean
variable (P : Presentation C M)
-- Presentation.prop_2_19_1 · IASCompatibleAtoms.lean
theorem prop_2_19_1 {t s : Free P.T} (h : t ≤ s) : P.nu t ≤ P.nu s

variable {P : Presentation C M} {A : Set (Atom C)}
-- Atomizes.prop_2_19_2 · IASCompatibleAtoms.lean
theorem prop_2_19_2 (h : Atomizes P A) (φ : Atom C) (s : Free P.T) :
    φ ∈ P.Omega ∧ Free.lo φ s ↔ φ ∈ P.Omega ∧ P.lo φ (P.nu s)
```

**Reading.** (1) If `t ≤ s` as terms, then `ν_M(t) ≤ ν_M(s)`. (2) For an atomization `A` of
`M`, an atom `φ` and a term `s`: "`φ ∈ Ω(M)` and `φ < s`" if and only if "`φ ∈ Ω(M)` and
`φ < ν_M(s)`".

**Correspondence.** (1) *Exact*. (2) *Encoded*: on the right-hand side, "`M ⊨ (φ < ν_M(s))`"
is said of an atom of `M`, here `φ ∈ Ω(M)`, so the Lean statement repeats `φ ∈ P.Omega` on
both sides. The hypothesis `h : Atomizes P A` is "regarded as atomized": the statement holds
for any atomization `A`, and one always exists (Thm 3.19, which comes later in the library).

## Proposition 2.20 — an atom discriminating a duple in two semilattices
no label in the text · `prop_2_20` · IASCompatibleAtoms.lean

**Paper.** "Let `M` and `N` be two semilattices over a set of constants `C` with respective
terms `T` and `T′` and let `t, s ∈ T ∩ T′`. If an atom `φ` discriminates a duple `(t, s)` in
`M`, then either `φ ∉ N` or `φ` discriminates `(t, s)` in `N`."

**Lean.**

```lean
-- prop_2_20 · IASCompatibleAtoms.lean
theorem prop_2_20 {N : Type w} [SemilatticeSup N]
    {P : Presentation C M} {Q : Presentation C N} {A B : Set (Atom C)}
    (hM : Atomizes P A) (hN : Atomizes Q B) {φ : Atom C} {X Y : Set C}
    (hX : P.T.mem X) (hY : P.T.mem Y) (hX' : Q.T.mem X) (hY' : Q.T.mem Y)
    (hφ : φ ∈ P.Omega) (hlo : P.lo φ (P.nu ⟨X, hX⟩)) (hnlo : ¬ P.lo φ (P.nu ⟨Y, hY⟩)) :
    φ ∉ Q.Omega ∨ (Q.lo φ (Q.nu ⟨X, hX'⟩) ∧ ¬ Q.lo φ (Q.nu ⟨Y, hY'⟩))
```

**Reading.** `M` and `N` are atomized (by `A` and `B`), and `X`, `Y` are sets of constants
that are terms of both. If `φ` is compatible with `M`, `φ < ν_M(X)` and `φ ≮ ν_M(Y)`, then
either `φ` is not compatible with `N`, or `φ < ν_N(X)` and `φ ≮ ν_N(Y)`.

**Correspondence.** *Encoded*. "`φ` discriminates `(t, s)` in `M`" is read as: `φ ∈ M`,
`M ⊨ (φ < ν_M(t))` and not `M ⊨ (φ < ν_M(s))`, the relations of Prop 2.19 (2); likewise in
`N`. The two semilattices are "regarded as atomized", as in Prop 2.19.

**Proof.** The paper's: Prop 2.19 (2) applied to `M` and to `N`.

## Proposition 2.21 — the semilattice spawned by a set of atoms
`proposition:spawned` · `Spawned`, `spawned`, `prop_2_21_1`, `prop_2_21_2`, `prop_2_21_3` · IASSpawned.lean

**Paper.** "Let `A` be a set of atoms over the set of constants `C` and let `T` be a set of
terms over `C`. Then `A ∪ {⊖_C}` atomizes a semilattice `M_A` over `C` with terms `T`, unique
up to an interpretation-preserving isomorphism, Definition 2.8. Moreover, `A` itself atomizes
`M_A` if and only if the upper constant segments of the atoms of `A` cover `C`."

**Lean.**

```lean
-- La · IASTheories.lean
def La (A : Set (Atom C)) (X : Set C) : Set (Atom C) :=
  {φ | φ ∈ A ∧ φ.loSet X}

-- Spawned · IASSpawned.lean
def Spawned (T : TermSet C) (A : Set (Atom C)) : Type u :=
  {S : Set (Atom C) // ∃ t : Free T, S = La A t.constants}

variable {T : TermSet C} {A : Set (Atom C)}
-- Spawned.ofTerm · IASSpawned.lean
def ofTerm (A : Set (Atom C)) (t : Free T) : Spawned T A :=
  ⟨La A t.constants, t, rfl⟩

-- spawned · IASSpawned.lean
def spawned (T : TermSet C) (A : Set (Atom C)) : Presentation C (Spawned T A) where
  T := T
  nu := Spawned.ofTerm A
  nu_isLUB t := …
  nu_surjective := …

-- prop_2_21_1 · IASSpawned.lean
theorem prop_2_21_1 [Nonempty C] (T : TermSet C) (A : Set (Atom C)) :
    Atomizes (spawned T A) (insert (Atom.zero C) A)

-- prop_2_21_2 · IASSpawned.lean
theorem prop_2_21_2 (T : TermSet C) (A : Set (Atom C)) :
    Atomizes (spawned T A) A ↔ ∀ c : C, ∃ φ ∈ A, c ∈ φ.Uc

-- prop_2_21_3 · IASSpawned.lean
theorem prop_2_21_3 {M : Type v} [SemilatticeSup M] {P : Presentation C M}
    {A : Set (Atom C)} (h : Atomizes P A) :
    Presentation.InterpIso P (spawned P.T A)

-- prop_2_21_3' · IASSpawned.lean
theorem prop_2_21_3' [Nonempty C] {M : Type v} [SemilatticeSup M]
    {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P (insert (Atom.zero C) A)) :
    Presentation.InterpIso P (spawned P.T A)

-- spawned_posTh · IASSpawned.lean
theorem spawned_posTh (T : TermSet C) (A : Set (Atom C)) :
    (spawned T A).posTh = posTh T A
```

**Reading.** `La A X` is the set of the atoms of `A` lower than the set of constants `X`.
`Spawned T A` is the type of the sets `La A C(t)`, `t ∈ T`; it is a semilattice under union,
ordered by inclusion. `spawned T A` presents it over `C` with terms `T`, the value of `t`
being `La A C(t)`: this is `M_A`. (1) `A ∪ {⊖_C}` atomizes `M_A`. (2) `A` atomizes `M_A` if
and only if every constant is in the upper constant segment of some atom of `A`. (3) Every
semilattice with terms `T` atomized by `A` is isomorphic to `M_A` by an
interpretation-preserving isomorphism, and so is every one atomized by `A ∪ {⊖_C}`
(`prop_2_21_3'`). Its positive duples are those of `A` (`spawned_posTh`).

**Correspondence.** *Encoded*. Existence is a construction, `spawned T A`. Uniqueness is the
statement that any semilattice atomized by the same atoms, with the same terms, is isomorphic
to it; `InterpIso` is Def 2.8 in both directions. The paper's sentence has `A ∪ {⊖_C}` in
both places, which is `prop_2_21_1` with `prop_2_21_3'`; `prop_2_21_3` is the same for a set
`A` that already atomizes.

**Proof.** The paper's: the isomorphism is `x ↦ L^a_M(x)` (`Atomizes.toSpawned`).

## Theorem 2.22 — atomizations and subdirect products
`theorem:subdirect` · `thm_2_22_1`, `thm_2_22_2` · IASSubdirect.lean

**Paper.** "Let `M` be a semilattice over `C` with terms `T`, and assume that `M` has at
least two elements. For an atom `φ ≠ ⊖_C` over `C`, let `M_φ` be the semilattice spawned by
`{φ, ⊖_C}` with terms `T` through Proposition 2.21. In particular, `M_φ` has two elements
`0 < 1`, with `φ < 1` and `φ ≮ 0`. (1) If `A` atomizes `M` and `A′ = A ∖ {⊖_C}`, then
`A′ ≠ ∅`. For `φ ∈ A′` the map `χ_φ : M → M_φ`, `χ_φ(x) = 1` if `φ < x` and `χ_φ(x) = 0`
otherwise, is an interpretation-preserving homomorphism and `x ↦ (χ_φ(x))_{φ∈A′}` is an
isomorphism of `M` onto a subdirect product of `(M_φ)_{φ∈A′}`. (2) Conversely, let
`(M_i)_{i∈I}` be two-element semilattices `{0 < 1}` over `C` and `π_i : M → M_i`
interpretation-preserving homomorphisms such that `x ↦ (π_i(x))_{i∈I}` is injective. Set
`U_i = {c ∈ C : ν_{M_i}(c) = 1}` and `φ_i :< U_i`. Then `φ_i ≠ ⊖_C`, the set
`{φ_i : i ∈ I} ∪ {⊖_C}` atomizes `M`, with `φ_i < x` if and only if `π_i(x) = 1`, and
`M_i = M_{φ_i}`, `π_i = χ_{φ_i}`."

**Lean.**

```lean
variable (T : TermSet C) (φ : Atom C)
-- Subdirect.factor · IASSubdirect.lean
noncomputable def factor (hne : ∃ c : C, c ∉ φ.Uc) : Presentation C Bool where
  T := T
  nu := factorNu T φ
  nu_isLUB t := …
  nu_surjective := …

-- Subdirect.factorNu_eq_true_iff · IASSubdirect.lean
theorem factorNu_eq_true_iff (t : Free T) :
    factorNu T φ t = true ↔ φ.loSet t.constants

-- Subdirect.factor_interpIso_spawned · IASSubdirect.lean
theorem factor_interpIso_spawned [Nonempty C] (hne : ∃ c : C, c ∉ φ.Uc) :
    Presentation.InterpIso (factor T φ hne) (spawned T (insert (Atom.zero C) {φ}))

-- Subdirect.chi · IASSubdirect.lean
noncomputable def chi (P : Presentation C M) (φ : Atom C) (x : M) : Bool :=
  if P.lo φ x then true else false

variable (P : Presentation C M) (A : Set (Atom C))
-- Subdirect.factorOf · IASSubdirect.lean
noncomputable def factorOf [Nonempty C] (φ : ↥(A \ {Atom.zero C})) :
    Presentation C Bool :=
  factor P.T φ.1 (Atom.exists_notMem_Uc_of_ne_zero (fun h => φ.2.2 h))

-- Subdirect.prodMap · IASSubdirect.lean
noncomputable def prodMap [Nonempty C] (x : M) : ↥(A \ {Atom.zero C}) → Bool :=
  fun φ => chi P φ.1 x

-- Subdirect.IsSubdirectEmbedding · IASSubdirect.lean
structure IsSubdirectEmbedding {ι : Type*} {N : ι → Type*} [∀ i, SemilatticeSup (N i)]
    (f : M → ∀ i, N i) : Prop where
  /-- `f (x ⊙ y) = f x ⊙ f y` (join in the product is pointwise) -/
  map_sup : ∀ x y : M, f (x ⊔ y) = f x ⊔ f y
  /-- `f` is injective -/
  injective : Function.Injective f
  /-- every projection `x ↦ f x i` is surjective -/
  proj_surjective : ∀ i, Function.Surjective (fun x => f x i)

-- thm_2_22_1 · IASSubdirect.lean
theorem thm_2_22_1 [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) :
    (∀ φ : ↥(A \ {Atom.zero C}),
        ∃ f : InterpHom P (factorOf P A φ), f.toFun = chi P φ.1) ∧
      IsSubdirectEmbedding (prodMap P A)

-- thm_2_22_1_nonempty · IASSubdirect.lean
theorem thm_2_22_1_nonempty [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) {x y : M} (hxy : x ≠ y) :
    (A \ {Atom.zero C}).Nonempty
```

```lean
variable {I : Type w} (Q : I → Presentation C Bool)
-- Subdirect.U · IASSubdirect.lean
def U (i : I) : Set C := {c | (Q i).constM c = true}

-- Subdirect.atomOf · IASSubdirect.lean
def atomOf (i : I) : Atom C := Atom.ofUc (U Q i) (U_nonempty Q i)

-- thm_2_22_2 · IASSubdirect.lean
theorem thm_2_22_2 [Nonempty C] {I : Type w} (Q : I → Presentation C Bool)
    {P : Presentation C M} (hT : ∀ i, (Q i).T = P.T)
    (π : ∀ i, InterpHom P (Q i))
    (hinj : Function.Injective (fun x : M => fun i => (π i).toFun x)) :
    (∀ i, atomOf Q i ≠ Atom.zero C) ∧
      Atomizes P (insert (Atom.zero C) (Set.range (atomOf Q))) ∧
        (∀ i (x : M), P.lo (atomOf Q i) x ↔ (π i).toFun x = true) ∧
          (∀ i, Presentation.InterpIso (Q i)
              (spawned (Q i).T (insert (Atom.zero C) {atomOf Q i}))) ∧
            ∀ i (x : M), (π i).toFun x = chi P (atomOf Q i) x

-- thm_2_22_roundtrip_atom · IASSubdirect.lean
theorem thm_2_22_roundtrip_atom [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (φ : ↥(A \ {Atom.zero C})) :
    atomOf (factorOf P A) φ = φ.1
```

**Reading.** The two-element semilattice is `Bool`, with `false < true`. For an atom `φ`
that misses some constant, `factor T φ` presents `Bool` over `C` with terms `T`, a term
having value `true` exactly when `φ` is lower than it; it is isomorphic to the semilattice
spawned by `{φ, ⊖_C}`, so it is `M_φ`. `chi P φ` is `χ_φ`. For an atom `φ` of
`A′ = A ∖ {⊖_C}`, `factorOf P A φ` is `M_φ`, and `prodMap P A` is `x ↦ (χ_φ(x))_{φ∈A′}`.
(1) If `A` atomizes `M`: every `χ_φ`, `φ ∈ A′`, is an interpretation-preserving homomorphism
`M → M_φ`; and `prodMap P A` preserves joins, is injective, and each of its components is
surjective. If moreover `M` has two different elements, `A′` is non-empty. (2) For a family
`Q i` of presentations of `Bool` over `C` with the terms of `M`, and interpretation-preserving
homomorphisms `π i : M → Bool` that are jointly injective, with `atomOf Q i` the atom
`φ_i :< U_i`: no `φ_i` is `⊖_C`; `{φ_i} ∪ {⊖_C}` atomizes `M`; `φ_i < x` if and only if
`π_i(x) = true`; each `Q i` is isomorphic to the semilattice spawned by `{φ_i, ⊖_C}`; and
`π_i = χ_{φ_i}`. Finally, the atom that (2) builds from the factor `M_φ` of (1) is `φ`.

**Correspondence.** *Encoded*, and (1) slightly *stronger*. "An isomorphism of `M` onto a
subdirect product" is `IsSubdirectEmbedding`: a join-preserving injective map into the
product all of whose projections are surjective. `M_φ` is the concrete `Bool`, identified
with the spawned semilattice by `factor_interpIso_spawned`; "`M_i = M_{φ_i}`" is likewise an
`InterpIso`. In (2), "two-element semilattices over `C`" with the terms of `M` is
`hT : ∀ i, (Q i).T = P.T`. The hypothesis that `M` has at least two elements is used only
for `A′ ≠ ∅`, so it appears only in `thm_2_22_1_nonempty`. The remark after the theorem that
the two constructions are mutually inverse is `thm_2_22_roundtrip_atom`.

**Proof.** The paper's.

## Prose of Section 2

Sentences of the running text that the library states, with the declaration that states
each. They are *exact* unless a note says otherwise.

**After Def 2.6.** "The value `ν_{M;T}(t)`, the join in `M` of the constants of `t`, does not
depend on `T`." Two presentations of the same `M` with the same constants give a common term
the same value.

```lean
-- Presentation.nu_eq_of_constM_eq · IASTermsMonotone.lean
theorem nu_eq_of_constM_eq (P P' : Presentation C M)
    (hc : ∀ c : C, P.constM c = P'.constM c) {X : Set C}
    (h : P.T.mem X) (h' : P'.T.mem X) :
    P.nu ⟨X, h⟩ = P'.nu ⟨X, h'⟩
```

**After Prop 2.13.** "If `T ⊆ T′` are two sets of terms for `M`, every atomization of `M`
with respect to `T′` is also an atomization of `M` with respect to `T`." *Encoded*: "two sets
of terms for `M`" are two presentations of the same `M` with the same constants.

```lean
-- Presentation.atomizes_mono_terms · IASTermsMonotone.lean
theorem atomizes_mono_terms (P P' : Presentation C M)
    (hc : ∀ c : C, P.constM c = P'.constM c)
    (hT : ∀ X : Set C, P.T.mem X → P'.T.mem X)
    {A : Set (Atom C)} (h' : Atomizes P' A) : Atomizes P A
```

**After Def 2.15.** "If `φ` belongs to an atomization of a semilattice `M` with terms `T`,
then `φ < ν_M(t)` if and only if `φ < t`, for every `t ∈ T`."

```lean
variable {P : Presentation C M} {A : Set (Atom C)}
-- Atomizes.lo_nu · IASPresentation.lean
theorem lo_nu (h : Atomizes P A) {φ : Atom C} (hφ : φ ∈ A) (t : Free P.T) :
    P.lo φ (P.nu t) ↔ φ.loSet t.constants
```

**After Def 2.16.** "If `M` is atomized by a set of atoms `A`, then `A ⊆ Ω(M)`";
"`A ∪ {φ}` atomizes `M` if and only if `φ ∈ Ω(M)`"; "if `A` atomizes `M` and
`A ⊆ B ⊆ Ω(M)`, then `B` atomizes `M`".

```lean
variable {P : Presentation C M} {A : Set (Atom C)}
-- Atomizes.subset_Omega · IASPresentation.lean
theorem subset_Omega (h : Atomizes P A) : A ⊆ P.Omega

-- Atomizes.atomizes_insert_iff · IASCompatibleAtoms.lean
theorem atomizes_insert_iff (h : Atomizes P A) (φ : Atom C) :
    Atomizes P (insert φ A) ↔ φ ∈ P.Omega

-- Atomizes.of_subset_of_subset_Omega · IASRemovability.lean
theorem Atomizes.of_subset_of_subset_Omega {M : Type v} [SemilatticeSup M]
    {P : Presentation C M} {A B : Set (Atom C)}
    (h : Atomizes P A) (hAB : A ⊆ B) (hB : B ⊆ P.Omega) : Atomizes P B
```

**After Prop 2.20.** The zero atom `⊖_C` "discriminates no duple, so it is compatible with
every semilattice over `C`".

```lean
-- Presentation.zero_mem_Omega · IASRemovability.lean
theorem zero_mem_Omega [Nonempty C] (P : Presentation C M) : Atom.zero C ∈ P.Omega
```
