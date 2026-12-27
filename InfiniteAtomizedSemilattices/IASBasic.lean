/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASBasic.lean — sets of terms and the freest semilattices (paper §2).

Formalizes Def 2.5 (sets of terms over `C`, `F_{C;T}(∅)`), Defs 2.3 and 2.4 (`F_C(∅)`,
`F̃_C(∅)`), the forms of Defs 2.1 and 2.2 for a set of terms, and Rem 2.11 (the order of
`F_{C;T}(∅)`).

Design choices:
* A term is handled through its set of constants, a subset of `C`; `Free T`, the type of the
  terms of `T`, is the carrier of `F_{C;T}(∅)` and the domain of `ν`.
* "Every term is finite" and "every non-empty subset of `C` is a term" are predicates on
  `TermSet C` (`IsFinitary`, `IsComplete`) rather than two fixed sets of terms, so every
  statement made under them holds for any set of terms with the property.
-/
module

-- Imports are targeted: the whole of Mathlib is never imported.  This file imports every
-- Mathlib module the library uses (apart from the three more of the IASMathlib files), so
-- that all the definitions of the library are elaborated with the same instances in scope.
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Quot
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Bounds.Lattice
public import Mathlib.Order.Lattice
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# IASLean §2 — sets of terms and the freest semilattices

Conventions (paper §2, opening paragraphs): a (join) semilattice is `SemilatticeSup`; the
paper's operation `⊙` is Lean's `⊔`; "`a ≤ b` if and only if `M ⊨ (b = a ⊙ b)`" is
`le_iff_join_eq_right`.

* `TermSet C` — **Def 2.5**: a set of non-empty subsets of `C` containing the singletons
  and closed under finite unions.
* `Free T` — **Def 2.5**: `F_{C;T}(∅)`, the freest semilattice over `C` with terms `T`: the
  terms, with the union as join.
* `Free.le_iff_constants_subset` — **Rem 2.11**: `t ≤ s` in `F_{C;T}(∅)` if and only if
  `C(t) ⊆ C(s)`.
* `TermSet.fin` — **Def 2.3**, `F_C(∅)`; `TermSet.all` — **Def 2.4**, `F̃_C(∅)`.
* `TermSet.IsFinitary`, `TermSet.IsComplete` — Defs 2.1 and 2.2 for a set of terms: every
  term is finite; every non-empty subset of `C` is a term.
* `TermSet.mem_of_finite_of_nonempty`, `Free.ofFin`, `Free.toAll` — prose after Def 2.6:
  `F_C(∅) ⊆ F_{C;T}(∅) ⊆ F̃_C(∅)`.
-/

@[expose] public section

universe u

variable {C : Type u}

/-- Paper §2, opening paragraphs: "`a ≤ b` in a semilattice `M` if and only if
`M ⊨ (b = a ⊙ b)`". -/
theorem le_iff_join_eq_right {M : Type*} [SemilatticeSup M] (a b : M) :
    a ≤ b ↔ a ⊔ b = b :=
  sup_eq_right.symm

/-- **Def 2.5**: a *set of terms* `T` over the constants `C`: a set of non-empty subsets
of `C` that contains every `{c}` and is closed under finite unions (stated for the union of
two terms). Def 2.6 says when `T` is a set of terms *for* a semilattice `M` (`Presentation`,
IASPresentation). -/
structure TermSet (C : Type u) where
  /-- Membership: `mem X` means "`X` is an admissible term". -/
  mem : Set C → Prop
  /-- Every singleton is a term. -/
  singleton_mem : ∀ c : C, mem {c}
  /-- Terms are closed under (finite) binary unions. -/
  union_mem : ∀ {X Y : Set C}, mem X → mem Y → mem (X ∪ Y)
  /-- Every admissible term is non-empty. -/
  nonempty_of_mem : ∀ {X : Set C}, mem X → X.Nonempty

namespace TermSet

/-- **Def 2.3**: `F_C(∅)` as a set of terms: the finite non-empty subsets of `C`. Prose
after Def 2.6: "whenever we are talking about finitely generated semilattices, we are
implicitly making this selection for `T`". -/
def fin (C : Type u) : TermSet C where
  mem X := X.Finite ∧ X.Nonempty
  singleton_mem c := ⟨Set.finite_singleton c, Set.singleton_nonempty c⟩
  union_mem h₁ h₂ := ⟨h₁.1.union h₂.1, h₁.2.inl⟩
  nonempty_of_mem h := h.2

/-- **Def 2.4**: `F̃_C(∅)` as a set of terms: all non-empty subsets of `C`. Prose after
Def 2.6: "if `M` is complete, we can choose `T` to be the power set of `C` (excluding the
empty set)". -/
def all (C : Type u) : TermSet C where
  mem X := X.Nonempty
  singleton_mem c := Set.singleton_nonempty c
  union_mem h₁ _ := h₁.inl
  nonempty_of_mem h := h

/-!
### Defs 2.1 and 2.2 for a set of terms

Prose after Def 2.6: for a finitely generated semilattice (Def 2.1) the set of terms is
implicitly the set of finite non-empty subsets of `C`, and for a complete one (Def 2.2) it
can be the set of all non-empty subsets. Here these are predicates on `TermSet C` rather
than equalities of sets of terms, so the statements made under them are more general.
`Presentation.FinitelyGenerated` and `Presentation.Complete` (IASPresentation) are
Defs 2.1 and 2.2 for a presented semilattice.
-/

/-- **Def 2.2**, for a set of terms: every non-empty subset of `C` is a term, as in
`TermSet.all C`. -/
def IsComplete (T : TermSet C) : Prop := ∀ X : Set C, X.Nonempty → T.mem X

/-- **Def 2.1**, for a set of terms: every term of `T` is finite, as in `TermSet.fin C`.
This is the hypothesis "every term of `T` is finite" of the text (Rem 2.12, prose before
Def 3.23). -/
def IsFinitary (T : TermSet C) : Prop := ∀ X : Set C, T.mem X → X.Finite

/-- In `F̃_C(∅)` every non-empty subset of `C` is a term. -/
theorem all_isComplete : (all C).IsComplete := fun _ h => h

/-- Every term of `F_C(∅)` is finite. -/
theorem fin_isFinitary : (fin C).IsFinitary := fun _ h => h.1

/-- A non-empty subset of `C` is a term of a complete set of terms. -/
theorem IsComplete.mem_of_nonempty {T : TermSet C} (hT : T.IsComplete)
    {X : Set C} (hne : X.Nonempty) : T.mem X :=
  hT X hne

variable (T : TermSet C)

/-- Every non-empty `Finset`, as a set, is a term of any set of terms (for
`mem_of_finite_of_nonempty`). -/
theorem mem_coe : ∀ f : Finset C, f.Nonempty → T.mem (↑f : Set C) := by
  intro f
  induction f using Finset.cons_induction with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | cons a s ha ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · -- `cons a ∅ _` is the singleton `{a}`
      simpa using T.singleton_mem a
    · have hcoe : (↑(Finset.cons a s ha) : Set C) = {a} ∪ (↑s : Set C) := by
        rw [Finset.coe_cons, Set.insert_eq]
      rw [hcoe]
      exact T.union_mem (T.singleton_mem a) (ih hs)

/-- Every set of terms contains every finite non-empty subset of `C`. Hence
`F_C(∅) ⊆ F_{C;T}(∅)` (prose after Def 2.6), and a finitely generated duple is a duple of
every semilattice over `C` (Def 2.7). -/
theorem mem_of_finite_of_nonempty {X : Set C} (hfin : X.Finite)
    (hne : X.Nonempty) : T.mem X := by
  obtain ⟨x, hx⟩ := hne
  have h1 : T.mem (↑hfin.toFinset : Set C) :=
    T.mem_coe _ ⟨x, hfin.mem_toFinset.mpr hx⟩
  rwa [Set.Finite.coe_toFinset] at h1

end TermSet

/-- **Def 2.5**: `F_{C;T}(∅)`, the *freest semilattice over `C` with terms `T`*: its
elements are the terms of `T` and the join is the union. `F_C(∅)` and `F̃_C(∅)` are
`Free (TermSet.fin C)` and `Free (TermSet.all C)`. -/
abbrev Free (T : TermSet C) : Type u := {X : Set C // T.mem X}

namespace Free

variable {T : TermSet C}

instance : SemilatticeSup (Free T) where
  le t s := (t : Set C) ⊆ (s : Set C)
  le_refl t := subset_rfl
  le_trans t s r hts hsr := hts.trans hsr
  le_antisymm t s h₁ h₂ := Subtype.ext (Set.Subset.antisymm h₁ h₂)
  sup t s := ⟨(t : Set C) ∪ (s : Set C), T.union_mem t.2 s.2⟩
  le_sup_left t s := Set.subset_union_left
  le_sup_right t s := Set.subset_union_right
  sup_le t s r h₁ h₂ := Set.union_subset h₁ h₂

/-- **Def 2.5**: `C(t)`, the set of constants mentioned in the term `t`. -/
def constants (t : Free T) : Set C := t.1

/-- `C(t)` is non-empty. -/
theorem constants_nonempty (t : Free T) : t.constants.Nonempty :=
  T.nonempty_of_mem t.2

/-- The constant `c` as the term `{c}` of `F_{C;T}(∅)`. -/
def const (T : TermSet C) (c : C) : Free T := ⟨{c}, T.singleton_mem c⟩

@[simp] theorem constants_const (c : C) : (const T c).constants = {c} := rfl

@[simp] theorem constants_sup (t s : Free T) :
    (t ⊔ s).constants = t.constants ∪ s.constants := rfl

/-- The order of `Free T`: inclusion of the sets of constants. -/
theorem le_def {t s : Free T} : t ≤ s ↔ (t : Set C) ⊆ (s : Set C) := Iff.rfl

/-- **Rem 2.11**: `F_{C;T}(∅) ⊨ t ≤ s` if and only if `C(t) ⊆ C(s)`. -/
theorem le_iff_constants_subset {t s : Free T} :
    t ≤ s ↔ t.constants ⊆ s.constants := Iff.rfl

/-- Prose after Def 2.6: "no matter the choice of `T`, there is an injective homomorphism
`F_{C;T}(∅) → F̃_C(∅)`, which lets us consider the terms of `M` as terms in the freest
complete semilattice". -/
def toAll (t : Free T) : Free (TermSet.all C) :=
  ⟨t.1, T.nonempty_of_mem t.2⟩

theorem toAll_injective : Function.Injective (toAll (T := T)) := by
  intro t s h
  have h1 : (toAll t).val = (toAll s).val := congrArg Subtype.val h
  exact Subtype.ext h1

/-- `toAll` is a homomorphism; with `toAll_injective`, the injective homomorphism of the
prose after Def 2.6. -/
theorem toAll_sup (t s : Free T) : (t ⊔ s).toAll = t.toAll ⊔ s.toAll := rfl

@[simp] theorem toAll_constants (t : Free T) :
    (t.toAll).constants = t.constants := rfl

theorem toAll_const (c : C) : (const T c).toAll = const (TermSet.all C) c := rfl

/-- The inclusion `F_C(∅) → F_{C;T}(∅)` (prose after Def 2.6): every set of terms contains
the finite non-empty subsets of `C`. -/
def ofFin (T : TermSet C) (t : Free (TermSet.fin C)) : Free T :=
  ⟨t.1, T.mem_of_finite_of_nonempty t.2.1 t.2.2⟩

theorem ofFin_injective : Function.Injective (ofFin T) := by
  intro t s h
  have h1 : (ofFin T t).val = (ofFin T s).val := congrArg Subtype.val h
  exact Subtype.ext h1

theorem ofFin_sup (t s : Free (TermSet.fin C)) :
    ofFin T (t ⊔ s) = ofFin T t ⊔ ofFin T s := rfl

theorem ofFin_const (c : C) :
    ofFin T (const (TermSet.fin C) c) = const T c := rfl

end Free
