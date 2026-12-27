/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASPresentation.lean — semilattices over `C` and atomizations (paper §2).

The statements for a presented semilattice begin here. Formalizes Def 2.6 (a semilattice `M`
over `C` with a set of terms `T`, presented by `ν`), Def 2.10 (atomized semilattice), and
Defs 2.1, 2.2 and 2.16 for a presented semilattice. The results of §2 that use these are in
IASAxiomLemmas (Rem 2.12, Props 2.13 and 2.14) and IASCompatibleAtoms (Props 2.17 – 2.20).

Design choices:
* `ν` is the data of a presentation, with the two conditions of Def 2.6 as axioms (the
  constants of a term have a join in `M`, `ν` is onto). The interpretation of the constants,
  `ν(t ⊔ s) = ν t ⊔ ν s` and monotonicity are derived.
* `Atomizes P A` states Def 2.10 in reduced form: the order of `M` is the order that `A`
  induces on terms (AS3), and every term has an atom of `A` lower than it (AS6). The six
  axioms as the paper writes them are `SpelledAxioms`, and
  `atomizes_iff_exists_spelledAxioms` proves the two definitions equivalent.
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Bounds.Lattice
public import InfiniteAtomizedSemilattices.IASTheories

/-!
# IASLean §2 — presented semilattices and the predicate `Atomizes`

* `Presentation C M` — **Def 2.6**: a semilattice `M` over the constants `C` with a set of
  terms `T` for `M`, presented by `ν : Free T → M` with two axioms: `nu_isLUB` ("for every
  `t ∈ T`, the join of the constants in `t` is well-defined in `M`") and `nu_surjective`
  ("every element of `M` can be expressed as the join of constants in `t` for some
  `t ∈ T`"). The interpretation of the constants `constM`, `nu_sup` and `nu_mono` are
  derived.
* `Atomizes P A` — **Def 2.10** in reduced form: `as3` (the order of `M` is the order
  induced by `A`) and `as6` (IASTheories' `Spawns`). (AS1), (AS2) and (AS5) hold by the
  construction of `Atom C`, (AS4) holds for the relation of Def 2.15, and that this relation
  does not depend on the term chosen for an element is a consequence of `as3`
  (`Atomizes.loSet_congr`).
* `SpelledAxioms P A lo` — **Def 2.10** as the paper writes it: the six axioms for a
  relation `lo` between atoms and elements, with the clause that defines `Uᶜ`;
  `Atomizes.spelledAxioms`, `SpelledAxioms.atomizes`, `atomizes_iff_exists_spelledAxioms`,
  and `SpelledAxioms.lo_eq_intrinsic` (on the atoms of `A` the relation is determined).
* `Presentation.lo` — the relation `φ < x` for an element `x` of `M`, through a term of
  value `x`; `Atomizes.lo_nu` is Prop 2.14 (2).
* `Presentation.posTh`, `negTh` — the theories of `M` (Def 3.8);
  `Atomizes.posTh_eq : P.posTh = posTh P.T A` identifies them with the theories of the set
  of atoms; `atomizes_iff_posTh_eq`.
* `Presentation.Omega` — **Def 2.16** for a presented semilattice, with `Atomizes.Omega_eq`,
  `Atomizes.subset_Omega` and `Atomizes.union_of_subset_Omega` (prose after Def 2.16).
* `Presentation.FinitelyGenerated` (**Def 2.1**), `Presentation.Complete` (**Def 2.2**).
  `finitelyGenerated_of_isFinitary`, `complete_of_isComplete`: they hold under the
  conventions of §4 on the set of terms.
* `Pfree T` (`F_{C;T}(∅)` presented by the identity), `Pfree_fin_finitelyGenerated`,
  `Pfree_all_complete`, and `Atomizes.nu_isLUB'` (`nu_isLUB` derived from `Atomizes` alone).
-/

@[expose] public section

universe u v w

variable {C : Type u} {M : Type v} [SemilatticeSup M]

/-!
## Presented semilattices (Def 2.6)
-/

/-- **Def 2.6** · `\label{definition:admissible_terms}`: a semilattice `M` over the
constants `C` with a set of terms `T` for `M`. The map `ν = ν_{M;T} : F_{C;T}(∅) → M` sends a
term to the join of its constants: `nu_isLUB` is "for every `t ∈ T`, the join of the
constants in `t` is well-defined in `M`", and `nu_surjective` is "every element of `M` can be
expressed as the join of constants in `t` for some `t ∈ T`". -/
structure Presentation (C : Type u) (M : Type v) [SemilatticeSup M] where
  /-- the set of terms -/
  T : TermSet C
  /-- the map `ν` -/
  nu : Free T → M
  /-- Def 2.6: `ν t` is the join of the constants of `t` in `M`. -/
  nu_isLUB : ∀ t : Free T,
    IsLUB ((fun c => nu (Free.const T c)) '' t.constants) (nu t)
  /-- Def 2.6: `ν` is surjective. -/
  nu_surjective : Function.Surjective nu

namespace Presentation

variable (P : Presentation C M)

/-- The value of a constant in `M`. -/
def constM (c : C) : M := P.nu (Free.const P.T c)

@[simp] theorem nu_const (c : C) : P.nu (Free.const P.T c) = P.constM c := rfl

theorem isLUB_constM_image (t : Free P.T) :
    IsLUB (P.constM '' t.constants) (P.nu t) :=
  P.nu_isLUB t

/-- `ν` is a homomorphism, by the uniqueness of least upper bounds (prose after Def 2.6:
"there is always a homomorphism `ν_{M;T} : F_{C;T}(∅) → M`"). -/
theorem nu_sup (t s : Free P.T) : P.nu (t ⊔ s) = P.nu t ⊔ P.nu s := by
  have h3 := P.isLUB_constM_image (t ⊔ s)
  have h4 : IsLUB (P.constM '' (t.constants ∪ s.constants)) (P.nu t ⊔ P.nu s) := by
    rw [Set.image_union]
    exact (P.isLUB_constM_image t).union (P.isLUB_constM_image s)
  rw [Free.constants_sup] at h3
  exact h3.unique h4

theorem nu_mono {t s : Free P.T} (h : t ≤ s) : P.nu t ≤ P.nu s :=
  (P.isLUB_constM_image t).mono (P.isLUB_constM_image s)
    (Set.image_mono h)

/-!
## The theories of a presented semilattice
-/

/-- **Def 3.8** for a presented semilattice: the positive theory `Th₀⁺(M)`, the duples
`(t, s)` of `M` with `ν_M(t) ≤ ν_M(s)`. A duple is a pair of sets of constants; that its
components are terms is stated existentially. -/
def posTh : Set (Duple C) :=
  {r | ∃ (h1 : P.T.mem r.1) (h2 : P.T.mem r.2), P.nu ⟨r.1, h1⟩ ≤ P.nu ⟨r.2, h2⟩}

/-- **Def 3.8** for a presented semilattice: the negative theory `Th₀⁻(M)`, the duples of
`M` not in `Th₀⁺(M)`. -/
def negTh : Set (Duple C) :=
  {r | IsDupleOf P.T r ∧ r ∉ P.posTh}

theorem mem_posTh {r : Duple C} :
    r ∈ P.posTh ↔
      ∃ (h1 : P.T.mem r.1) (h2 : P.T.mem r.2), P.nu ⟨r.1, h1⟩ ≤ P.nu ⟨r.2, h2⟩ :=
  Iff.rfl

theorem isDupleOf_of_mem_posTh {r : Duple C} (h : r ∈ P.posTh) :
    IsDupleOf P.T r := by
  obtain ⟨h1, h2, -⟩ := h
  exact ⟨h1, h2⟩

/-- `(t, s) ∈ Th₀⁺(M)` if and only if `ν_M(t) ≤ ν_M(s)`, for terms `t` and `s`. -/
theorem pair_mem_posTh (t s : Free P.T) :
    ((t : Set C), (s : Set C)) ∈ P.posTh ↔ P.nu t ≤ P.nu s := by
  constructor
  · rintro ⟨h1, h2, hle⟩
    have et : (⟨((t : Set C), (s : Set C)).1, h1⟩ : Free P.T) = t := Subtype.ext rfl
    have es : (⟨((t : Set C), (s : Set C)).2, h2⟩ : Free P.T) = s := Subtype.ext rfl
    rw [et, es] at hle
    exact hle
  · intro h
    exact ⟨t.2, s.2, h⟩

/-- `φ < x` for an element `x` of `M`: `φ < t` for some term `t` with `ν_M(t) = x`. For
the atoms of an atomization it does not depend on `t` (`Atomizes.lo_nu`). -/
def lo (φ : Atom C) (x : M) : Prop :=
  ∃ t : Free P.T, P.nu t = x ∧ φ.loSet t.constants

/-- **Def 2.16** · `\label{definition:compatible}` for a presented semilattice: `Ω(M)`,
the set of the atoms compatible with `M`. -/
def Omega : Set (Atom C) := {φ | Compatible P.posTh φ}

theorem mem_Omega {φ : Atom C} : φ ∈ P.Omega ↔ Compatible P.posTh φ := Iff.rfl

/-- **Def 2.1**: `M` is *finitely generated* over `C`: "every element of `M` can be
written as a join of a finite number of elements of `C`". For a set of terms:
`TermSet.IsFinitary` (IASBasic). -/
def FinitelyGenerated : Prop :=
  ∀ x : M, ∃ t : Free P.T, t.constants.Finite ∧ P.nu t = x

/-- **Def 2.2**: `M` is *complete*: "the join of any non-empty subset of elements of `C`
is an element in `M`". For a set of terms: `TermSet.IsComplete` (IASBasic). -/
def Complete : Prop :=
  ∀ X : Set C, X.Nonempty → ∃ x : M, IsLUB (P.constM '' X) x

/-- A semilattice whose terms are finite is finitely generated (Def 2.1): every element is
the value of a term. This connects Def 2.1 with the convention of §4, "whenever we say that
`M` is finitely generated, we are assuming that its set of terms `T` is the set of finite
subsets of `C`". -/
theorem finitelyGenerated_of_isFinitary (hT : P.T.IsFinitary) : P.FinitelyGenerated := by
  intro x
  obtain ⟨t, rfl⟩ := P.nu_surjective x
  exact ⟨t, hT _ t.2, rfl⟩

/-- A semilattice whose terms are all the non-empty sets of constants is complete (Def 2.2):
the join of `X` is the value of the term `X`. This connects Def 2.2 with the convention of
§4, "whenever we say that `M` is complete, we are assuming that its set of terms `T` is the
set of all non-empty subsets of `C`". -/
theorem complete_of_isComplete (hT : P.T.IsComplete) : P.Complete :=
  fun X hX => ⟨P.nu ⟨X, hT X hX⟩, P.isLUB_constM_image ⟨X, hT X hX⟩⟩

end Presentation

/-!
## The predicate `Atomizes` (Def 2.10, reduced form)
-/

/-- **Def 2.10** · `\label{definition:atomized_semilattice}`, reduced form: the set of
atoms `A` *atomizes* the semilattice presented by `P`:
* `as3` — the order of `M` is the order induced by `A` on the sets of constants of the terms
  (axiom (AS3), with `φ < ν_M(t)` read as `φ < t`, Def 2.15);
* `as6` — every term has an atom of `A` lower than it (axiom (AS6), IASTheories' `Spawns`).
(AS1), (AS2) and (AS5) hold by the construction of `Atom C`; (AS4) holds for the relation of
Def 2.15; that this relation does not depend on the term chosen for an element follows from
`as3` (`Atomizes.loSet_congr`). The equivalence with the six axioms as the paper writes them
is `atomizes_iff_exists_spelledAxioms`. -/
structure Atomizes (P : Presentation C M) (A : Set (Atom C)) : Prop where
  as3 : ∀ t s : Free P.T, P.nu t ≤ P.nu s ↔ atOrder A t.constants s.constants
  as6 : Spawns P.T A

namespace Atomizes

variable {P : Presentation C M} {A : Set (Atom C)}

theorem nu_eq_iff (h : Atomizes P A) (t s : Free P.T) :
    P.nu t = P.nu s ↔
      atOrder A t.constants s.constants ∧ atOrder A s.constants t.constants := by
  rw [le_antisymm_iff, h.as3, h.as3]

/-- For the atoms of an atomization, `φ < t` depends only on `ν_M(t)`: a consequence of
`as3`. -/
theorem loSet_congr (h : Atomizes P A) {t s : Free P.T}
    (hts : P.nu t = P.nu s) {φ : Atom C} (hφ : φ ∈ A) :
    φ.loSet t.constants ↔ φ.loSet s.constants := by
  constructor
  · intro hlo
    exact ((h.as3 t s).mp (le_of_eq hts)) φ hφ hlo
  · intro hlo
    exact ((h.as3 s t).mp (le_of_eq hts.symm)) φ hφ hlo

/-- Prop 2.14 (2) for the relation `P.lo`: for an atom `φ` of the atomization,
`φ < ν_M(t)` if and only if `C(t)` meets `Uᶜ(φ)`. Stated under its number in IASAxiomLemmas. -/
theorem lo_nu (h : Atomizes P A) {φ : Atom C} (hφ : φ ∈ A) (t : Free P.T) :
    P.lo φ (P.nu t) ↔ φ.loSet t.constants := by
  constructor
  · rintro ⟨s, hs, hlo⟩
    exact (h.loSet_congr hs hφ).mp hlo
  · intro hlo
    exact ⟨t, rfl, hlo⟩

theorem lo_constM (h : Atomizes P A) {φ : Atom C} (hφ : φ ∈ A) (c : C) :
    P.lo φ (P.constM c) ↔ c ∈ φ.Uc := by
  have h1 := h.lo_nu hφ (Free.const P.T c)
  simpa using h1

/-- `nu_isLUB` follows from `Atomizes` alone (this proof does not use `P.nu_isLUB`): in
an atomized semilattice the value of a term is the least upper bound of its constants. -/
theorem nu_isLUB' (h : Atomizes P A) (t : Free P.T) :
    IsLUB (P.constM '' t.constants) (P.nu t) := by
  constructor
  · rintro x ⟨c, hc, rfl⟩
    refine (h.as3 (Free.const P.T c) t).mpr ?_
    intro φ hφ hlo
    have hcU : c ∈ φ.Uc := by simpa using hlo
    exact ⟨c, hc, hcU⟩
  · rintro x hx
    obtain ⟨s, rfl⟩ := P.nu_surjective x
    refine (h.as3 t s).mpr ?_
    intro φ hφ hlo
    obtain ⟨c, hc, hcU⟩ := hlo
    have h2 : P.constM c ≤ P.nu s := hx ⟨c, hc, rfl⟩
    refine (h.as3 (Free.const P.T c) s).mp h2 φ hφ ?_
    simpa using hcU

/-!
### The theories of `M` and of its atomization
-/

/-- If `A` atomizes `M`, the positive theory of `M` is the positive theory of the set of
atoms `A`. This is the link between the statements for a presented semilattice and the
carrier-free ones. -/
theorem posTh_eq (h : Atomizes P A) : P.posTh = posTh P.T A := by
  ext r
  constructor
  · rintro ⟨h1, h2, hle⟩
    exact ⟨⟨h1, h2⟩, (h.as3 ⟨r.1, h1⟩ ⟨r.2, h2⟩).mp hle⟩
  · rintro ⟨⟨h1, h2⟩, ho⟩
    exact ⟨h1, h2, (h.as3 ⟨r.1, h1⟩ ⟨r.2, h2⟩).mpr ho⟩

theorem negTh_eq (h : Atomizes P A) : P.negTh = negTh P.T A := by
  ext r
  constructor
  · rintro ⟨hd, hn⟩
    refine ⟨hd, fun ho => hn ?_⟩
    rw [h.posTh_eq]
    exact ⟨hd, ho⟩
  · rintro ⟨hd, hn⟩
    refine ⟨hd, fun hp => hn ?_⟩
    rw [h.posTh_eq] at hp
    exact hp.2

theorem Omega_eq (h : Atomizes P A) : P.Omega = Omega P.T A := by
  unfold Presentation.Omega Omega
  rw [h.posTh_eq]

/-- Prose after Def 2.16: "if `M` is atomized by a set of atoms `A`, then `A ⊆ Ω(M)`". -/
theorem subset_Omega (h : Atomizes P A) : A ⊆ P.Omega := by
  rw [h.Omega_eq]
  exact _root_.subset_Omega P.T A

/-- Prose after Def 2.16: "if `A` atomizes `M` and `A ⊆ B ⊆ Ω(M)`, then `B` atomizes
`M`", in the form `A ∪ B`. -/
theorem union_of_subset_Omega (h : Atomizes P A) {B : Set (Atom C)}
    (hB : B ⊆ P.Omega) : Atomizes P (A ∪ B) where
  as3 t s := by
    constructor
    · intro hle
      rw [atOrder_union_atoms]
      refine ⟨(h.as3 t s).mp hle, ?_⟩
      intro φ hφ hlo
      have hr : ((t : Set C), (s : Set C)) ∈ P.posTh :=
        (P.pair_mem_posTh t s).mpr hle
      exact hB hφ _ hr hlo
    · intro ho
      exact (h.as3 t s).mpr (atOrder_anti_atoms Set.subset_union_left ho)
  as6 := h.as6.mono Set.subset_union_left

end Atomizes

/-- `A` atomizes `M` if and only if it has the positive theory of `M` and satisfies
(AS6). -/
theorem atomizes_iff_posTh_eq {P : Presentation C M} {A : Set (Atom C)} :
    Atomizes P A ↔ P.posTh = posTh P.T A ∧ Spawns P.T A := by
  constructor
  · intro h
    exact ⟨h.posTh_eq, h.as6⟩
  · rintro ⟨hth, hsp⟩
    refine ⟨fun t s => ?_, hsp⟩
    constructor
    · intro hle
      have h1 : ((t : Set C), (s : Set C)) ∈ P.posTh :=
        (P.pair_mem_posTh t s).mpr hle
      rw [hth] at h1
      exact h1.2
    · intro ho
      have h1 : ((t : Set C), (s : Set C)) ∈ posTh P.T A := ⟨⟨t.2, s.2⟩, ho⟩
      rw [← hth] at h1
      exact (P.pair_mem_posTh t s).mp h1

/-!
## Def 2.10 as the paper writes it
-/

/-- **Def 2.10** · `\label{definition:atomized_semilattice}`, as the paper writes it: the
six axioms for a relation `lo` between the atoms and the elements of the presented
semilattice, with the clause that defines the upper constant segment. (AS2) holds by typing,
atoms and regular elements being of different types, so it has no field. `extends_le` is the
clause before the axioms, "the partial order relation in `M` can be extended to include the
atoms". (AS4) is quantified over the terms of `T` (Rem 2.12). -/
structure SpelledAxioms (P : Presentation C M) (A : Set (Atom C))
    (lo : Atom C → M → Prop) : Prop where
  /-- Def 2.10: `Uᶜ(φ)` is the set of the constants `c` with `φ < c`. -/
  lo_const : ∀ φ ∈ A, ∀ c : C, lo φ (P.constM c) ↔ c ∈ φ.Uc
  /-- (AS1): every atom is lower than some constant. -/
  as1 : ∀ φ ∈ A, ∃ c : C, lo φ (P.constM c)
  /-- Def 2.10, before the axioms: the order of `M` is extended to include the atoms
  (`φ < a ≤ b` implies `φ < b`). (AS2), `a ≰ φ`, holds by typing and has no field. -/
  extends_le : ∀ φ ∈ A, ∀ x y : M, lo φ x → x ≤ y → lo φ y
  /-- (AS3): `x ≤ y` if and only if no atom is lower than `x` and not lower than `y`. -/
  as3 : ∀ x y : M, x ≤ y ↔ ∀ φ ∈ A, lo φ x → lo φ y
  /-- (AS4): `φ < ν_M(t)` if and only if `φ < c` for some constant `c` of `t`. -/
  as4 : ∀ φ ∈ A, ∀ t : Free P.T,
    lo φ (P.nu t) ↔ ∃ c ∈ t.constants, lo φ (P.constM c)
  /-- (AS5): atoms with the same upper constant segment are equal. -/
  as5 : ∀ φ ∈ A, ∀ ψ ∈ A,
    (∀ c : C, lo φ (P.constM c) ↔ lo ψ (P.constM c)) → φ = ψ
  /-- (AS6): every element has an atom lower than it. -/
  as6 : ∀ x : M, ∃ φ ∈ A, lo φ x

/-- An atomization satisfies the six axioms of Def 2.10, with `P.lo` as the relation
between atoms and elements. -/
theorem Atomizes.spelledAxioms {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) : SpelledAxioms P A P.lo where
  lo_const φ hφ c := h.lo_constM hφ c
  as1 φ hφ := by
    obtain ⟨c, hc⟩ := φ.Uc_nonempty
    exact ⟨c, (h.lo_constM hφ c).mpr hc⟩
  extends_le φ hφ x y hx hxy := by
    obtain ⟨t, rfl, hlo⟩ := hx
    obtain ⟨s, rfl⟩ := P.nu_surjective y
    rw [h.lo_nu hφ]
    exact ((h.as3 t s).mp hxy) φ hφ hlo
  as3 x y := by
    obtain ⟨t, rfl⟩ := P.nu_surjective x
    obtain ⟨s, rfl⟩ := P.nu_surjective y
    rw [h.as3 t s]
    constructor
    · intro ho φ hφ hx
      rw [h.lo_nu hφ] at hx ⊢
      exact ho φ hφ hx
    · intro hall φ hφ hlo
      have h1 := hall φ hφ ((h.lo_nu hφ t).mpr hlo)
      exact (h.lo_nu hφ s).mp h1
  as4 φ hφ t := by
    rw [h.lo_nu hφ, Atom.loSet_iff_exists]
    constructor
    · rintro ⟨c, hc, hcU⟩
      exact ⟨c, hc, (h.lo_constM hφ c).mpr hcU⟩
    · rintro ⟨c, hc, hcl⟩
      exact ⟨c, hc, (h.lo_constM hφ c).mp hcl⟩
  as5 φ hφ ψ hψ hUc := by
    refine Atom.ext ?_
    ext c
    rw [← h.lo_constM hφ c, ← h.lo_constM hψ c]
    exact hUc c
  as6 x := by
    obtain ⟨t, rfl⟩ := P.nu_surjective x
    obtain ⟨φ, hφ, hlo⟩ := h.as6 t.constants t.2
    exact ⟨φ, hφ, (h.lo_nu hφ t).mpr hlo⟩

/-- A relation satisfying the axioms of Def 2.10 gives an atomization in the reduced
form. -/
theorem SpelledAxioms.atomizes {P : Presentation C M} {A : Set (Atom C)}
    {lo : Atom C → M → Prop} (h : SpelledAxioms P A lo) : Atomizes P A where
  as3 t s := by
    rw [h.as3 (P.nu t) (P.nu s)]
    constructor
    · intro hall φ hφ hlo
      obtain ⟨c, hc, hcU⟩ := hlo
      have h1 : lo φ (P.nu t) :=
        (h.as4 φ hφ t).mpr ⟨c, hc, (h.lo_const φ hφ c).mpr hcU⟩
      obtain ⟨c', hc', hcl'⟩ := (h.as4 φ hφ s).mp (hall φ hφ h1)
      exact ⟨c', hc', (h.lo_const φ hφ c').mp hcl'⟩
    · intro ho φ hφ hx
      obtain ⟨c, hc, hcl⟩ := (h.as4 φ hφ t).mp hx
      have hlo : φ.loSet t.constants := ⟨c, hc, (h.lo_const φ hφ c).mp hcl⟩
      obtain ⟨c', hc', hcU'⟩ := ho φ hφ hlo
      exact (h.as4 φ hφ s).mpr ⟨c', hc', (h.lo_const φ hφ c').mpr hcU'⟩
  as6 := by
    intro X hX
    obtain ⟨φ, hφ, hlo⟩ := h.as6 (P.nu ⟨X, hX⟩)
    obtain ⟨c, hc, hcl⟩ := (h.as4 φ hφ ⟨X, hX⟩).mp hlo
    exact ⟨φ, hφ, c, hc, (h.lo_const φ hφ c).mp hcl⟩

/-- **Def 2.10** and its reduced form are equivalent: `Atomizes P A` if and only if some
relation between atoms and elements satisfies the six axioms. -/
theorem atomizes_iff_exists_spelledAxioms (P : Presentation C M)
    (A : Set (Atom C)) :
    Atomizes P A ↔ ∃ lo : Atom C → M → Prop, SpelledAxioms P A lo :=
  ⟨fun h => ⟨P.lo, h.spelledAxioms⟩, fun ⟨_, h⟩ => h.atomizes⟩

/-- On the atoms of the atomization, a relation satisfying the axioms is `P.lo`: under
(AS4), whether `φ < ν_M(t)` is determined by `Uᶜ(φ)` and `C(t)`. -/
theorem SpelledAxioms.lo_eq_intrinsic {P : Presentation C M}
    {A : Set (Atom C)} {lo : Atom C → M → Prop} (h : SpelledAxioms P A lo)
    {φ : Atom C} (hφ : φ ∈ A) (x : M) : lo φ x ↔ P.lo φ x := by
  obtain ⟨t, rfl⟩ := P.nu_surjective x
  rw [h.atomizes.lo_nu hφ, h.as4 φ hφ t, Atom.loSet_iff_exists]
  constructor
  · rintro ⟨c, hc, hcl⟩
    exact ⟨c, hc, (h.lo_const φ hφ c).mp hcl⟩
  · rintro ⟨c, hc, hcU⟩
    exact ⟨c, hc, (h.lo_const φ hφ c).mpr hcU⟩

/-!
## The freest semilattices as presented semilattices
-/

/-- Each term of `F_{C;T}(∅)` is the least upper bound of its constants. -/
theorem Free.isLUB_const_image {T : TermSet C} (t : Free T) :
    IsLUB (Free.const T '' t.constants) t := by
  constructor
  · rintro s ⟨c, hc, rfl⟩
    exact Set.singleton_subset_iff.mpr hc
  · intro u hu c hc
    have h1 : Free.const T c ≤ u := hu ⟨c, hc, rfl⟩
    exact h1 rfl

/-- `F_{C;T}(∅)` as a semilattice over `C` with terms `T` (`ν` the identity). Props 2.17
and 2.18 (IASCompatibleAtoms) are about `Atomizes (Pfree T)`. -/
def Pfree (T : TermSet C) : Presentation C (Free T) where
  T := T
  nu := id
  nu_isLUB := fun t => Free.isLUB_const_image t
  nu_surjective := Function.surjective_id

/-- `F_C(∅)` is finitely generated (Defs 2.1 and 2.3). -/
theorem Pfree_fin_finitelyGenerated :
    (Pfree (TermSet.fin C)).FinitelyGenerated :=
  fun x => ⟨x, x.2.1, rfl⟩

/-- **Def 2.4**: `F̃_C(∅)` is complete, "the freest complete semilattice over `C`". -/
theorem Pfree_all_complete : (Pfree (TermSet.all C)).Complete := by
  intro X hX
  refine ⟨⟨X, hX⟩, ?_⟩
  exact Free.isLUB_const_image (⟨X, hX⟩ : Free (TermSet.all C))
