/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASTheories.lean — the theories of a set of atoms (paper §2 and §3).

The carrier-free statements of the library: they are about a set of terms `T` and a set of
atoms `A` alone, with no semilattice. `A` determines an order on sets of constants, which is
(AS3) read as a definition, positive and negative theories (Def 3.8), lower atomic segments,
the compatible atoms `Ω` (Def 2.16) and the condition (AS6) of Prop 2.21. These are the
order, the theories and the `Ω` of the semilattice that `A` spawns (Prop 2.21, IASSpawned).
From IASPresentation on there is a presented semilattice `P : Presentation C M`; the two are
tied by `Atomizes.posTh_eq` and `Atomizes.Omega_eq`.

Design choices:
* The theories consist of duples of `M`, so that the components are terms of `T` is part of
  being in a theory.
* There is one compatibility predicate, `Compatible`, taking a positive theory; it is used
  here for sets of atoms and in IASPresentation for presented semilattices.

No numbered result is stated here; Props 2.17, 2.21, 3.9 and Thm 3.19 are short consequences
of these lemmas in their own files.
-/
module

public import InfiniteAtomizedSemilattices.IASDuples

/-!
# IASLean — the theories of a set of atoms (carrier-free)

For a set of atoms `A : Set (Atom C)`:

* `atOrder A X Y` — the order induced by `A` on sets of constants: no atom of `A` is lower
  than `X` and not lower than `Y`. This is (AS3) taken as a definition. It is reflexive,
  transitive and antitone in `A`, and `atOrder_union_left_iff` holds because `φ < t`
  distributes over unions (`Atom.loSet_union`).
* `posTh T A`, `negTh T A` — **Def 3.8**: the positive and negative theories, sets of duples
  of `M`; they partition the duples of `M` (`disjoint_posTh_negTh`, `posTh_union_negTh`).
* `La A X` — the lower atomic segment (Def 2.10) of a set of constants, with
  `atOrder_iff_La_subset` and `La_union` (Prop 2.14 (5) and (4) on sets of constants).
* `Compatible Th φ` — `φ` discriminates no duple of `Th`; `Omega T A` — **Def 2.16**, the
  atoms compatible with the semilattice of `A`. From the prose after Def 2.16:
  `subset_Omega`, `mem_Omega_iff_posTh_insert` ("`A ∪ {φ}` atomizes `M` if and only if
  `φ ∈ Ω(M)`"), `posTh_union_of_subset_Omega`, `posTh_Omega` ("`Ω(M)` atomizes `M`"). Also
  `zero_mem_Omega` (prose after Prop 2.20), `Omega_idem`, `Omega_eq_of_posTh_eq`.
* `Spawns T A` — (AS6) for the semilattice of `A`, the condition of Prop 2.21.
-/

@[expose] public section

universe u

variable {C : Type u}

/-!
## The order induced on sets of constants
-/

/-- The order induced by a set of atoms `A` on sets of constants, (AS3) as a definition:
`atOrder A X Y` if no atom of `A` discriminates `(X, Y)`. -/
def atOrder (A : Set (Atom C)) (X Y : Set C) : Prop :=
  ∀ φ ∈ A, φ.loSet X → φ.loSet Y

theorem atOrder_refl (A : Set (Atom C)) (X : Set C) : atOrder A X X :=
  fun _ _ h => h

theorem atOrder_trans {A : Set (Atom C)} {X Y Z : Set C}
    (h₁ : atOrder A X Y) (h₂ : atOrder A Y Z) : atOrder A X Z :=
  fun φ hφ hX => h₂ φ hφ (h₁ φ hφ hX)

/-- `X ⊆ Y` implies `X ≤ Y` in the order induced by any set of atoms. -/
theorem atOrder_of_subset (A : Set (Atom C)) {X Y : Set C} (h : X ⊆ Y) :
    atOrder A X Y :=
  fun _ _ hX => Atom.loSet_mono h hX

/-- The induced order is antitone in the set of atoms: more atoms, fewer inequalities. -/
theorem atOrder_anti_atoms {A B : Set (Atom C)} (hAB : A ⊆ B) {X Y : Set C}
    (h : atOrder B X Y) : atOrder A X Y :=
  fun φ hφ => h φ (hAB hφ)

theorem atOrder_union_left (A : Set (Atom C)) (X Y : Set C) :
    atOrder A X (X ∪ Y) :=
  atOrder_of_subset A Set.subset_union_left

theorem atOrder_union_right (A : Set (Atom C)) (X Y : Set C) :
    atOrder A Y (X ∪ Y) :=
  atOrder_of_subset A Set.subset_union_right

/-- `X ∪ Y ≤ Z` if and only if `X ≤ Z` and `Y ≤ Z`, in the order induced by `A`. -/
theorem atOrder_union_left_iff (A : Set (Atom C)) (X Y Z : Set C) :
    atOrder A (X ∪ Y) Z ↔ atOrder A X Z ∧ atOrder A Y Z := by
  constructor
  · intro h
    exact ⟨fun φ hφ hX => h φ hφ ((Atom.loSet_union φ X Y).mpr (Or.inl hX)),
           fun φ hφ hY => h φ hφ ((Atom.loSet_union φ X Y).mpr (Or.inr hY))⟩
  · rintro ⟨h₁, h₂⟩ φ hφ hXY
    rcases (Atom.loSet_union φ X Y).mp hXY with hX | hY
    · exact h₁ φ hφ hX
    · exact h₂ φ hφ hY

/-- The order induced by `A ∪ B` is the conjunction of the orders induced by `A` and by
`B` (the step of Prop 3.9). -/
theorem atOrder_union_atoms (A B : Set (Atom C)) (X Y : Set C) :
    atOrder (A ∪ B) X Y ↔ atOrder A X Y ∧ atOrder B X Y := by
  constructor
  · intro h
    exact ⟨fun φ hφ => h φ (Or.inl hφ), fun φ hφ => h φ (Or.inr hφ)⟩
  · rintro ⟨h₁, h₂⟩ φ hφ
    rcases hφ with hφ | hφ
    · exact h₁ φ hφ
    · exact h₂ φ hφ

/-!
## Positive and negative theories (Def 3.8)
-/

/-- **Def 3.8**, carrier-free: the positive theory `Th₀⁺(M)` of the semilattice of `A` with
terms `T`, the set of the duples of `M` that are positive. That both components are terms of
`T` is part of membership. -/
def posTh (T : TermSet C) (A : Set (Atom C)) : Set (Duple C) :=
  {r | IsDupleOf T r ∧ atOrder A r.1 r.2}

/-- **Def 3.8**, carrier-free: the negative theory `Th₀⁻(M)`. -/
def negTh (T : TermSet C) (A : Set (Atom C)) : Set (Duple C) :=
  {r | IsDupleOf T r ∧ ¬ atOrder A r.1 r.2}

theorem mem_posTh {T : TermSet C} {A : Set (Atom C)} {r : Duple C} :
    r ∈ posTh T A ↔ IsDupleOf T r ∧ atOrder A r.1 r.2 := Iff.rfl

theorem mem_negTh {T : TermSet C} {A : Set (Atom C)} {r : Duple C} :
    r ∈ negTh T A ↔ IsDupleOf T r ∧ ¬ atOrder A r.1 r.2 := Iff.rfl

theorem disjoint_posTh_negTh (T : TermSet C) (A : Set (Atom C)) :
    Disjoint (posTh T A) (negTh T A) :=
  Set.disjoint_left.mpr fun _ hr hn => hn.2 hr.2

/-- Every duple of `M` is positive or negative: `Th₀⁺(M) ∪ Th₀⁻(M)` is the set of duples
of `M` (Def 3.8). -/
theorem posTh_union_negTh (T : TermSet C) (A : Set (Atom C)) :
    posTh T A ∪ negTh T A = {r : Duple C | IsDupleOf T r} := by
  ext r
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases ho : atOrder A r.1 r.2
    · exact Or.inl ⟨h, ho⟩
    · exact Or.inr ⟨h, ho⟩

/-- `A ⊆ B` implies `Th₀⁺(B) ⊆ Th₀⁺(A)`: more atoms, fewer positive duples. -/
theorem posTh_anti {A B : Set (Atom C)} (hAB : A ⊆ B) (T : TermSet C) :
    posTh T B ⊆ posTh T A :=
  fun _ hr => ⟨hr.1, atOrder_anti_atoms hAB hr.2⟩

/-- **Prop 3.9**, carrier-free, positive theories: the positive theory of `A ∪ B` is the
intersection of those of `A` and of `B`. IASFreedom states Prop 3.9 with `M + N`. -/
theorem posTh_union_atoms (T : TermSet C) (A B : Set (Atom C)) :
    posTh T (A ∪ B) = posTh T A ∩ posTh T B := by
  ext r
  constructor
  · intro hr
    have h := (atOrder_union_atoms A B r.1 r.2).mp hr.2
    exact ⟨⟨hr.1, h.1⟩, ⟨hr.1, h.2⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.1, (atOrder_union_atoms A B r.1 r.2).mpr ⟨h₁.2, h₂.2⟩⟩

/-- **Prop 3.9**, carrier-free, negative theories: the negative theory of `A ∪ B` is the
union of those of `A` and of `B`. -/
theorem negTh_union_atoms (T : TermSet C) (A B : Set (Atom C)) :
    negTh T (A ∪ B) = negTh T A ∪ negTh T B := by
  ext r
  constructor
  · intro hr
    by_cases h : atOrder A r.1 r.2
    · refine Or.inr ⟨hr.1, fun hB => hr.2 ?_⟩
      exact (atOrder_union_atoms A B r.1 r.2).mpr ⟨h, hB⟩
    · exact Or.inl ⟨hr.1, h⟩
  · rintro (h | h)
    · exact ⟨h.1, fun hu => h.2 ((atOrder_union_atoms A B r.1 r.2).mp hu).1⟩
    · exact ⟨h.1, fun hu => h.2 ((atOrder_union_atoms A B r.1 r.2).mp hu).2⟩

/-!
## Lower atomic segments
-/

/-- **Def 2.10**: the lower atomic segment `L^a_M`, on a set of constants `X`: the atoms of
`A` lower than `X`. -/
def La (A : Set (Atom C)) (X : Set C) : Set (Atom C) :=
  {φ | φ ∈ A ∧ φ.loSet X}

theorem mem_La {A : Set (Atom C)} {X : Set C} {φ : Atom C} :
    φ ∈ La A X ↔ φ ∈ A ∧ φ.loSet X := Iff.rfl

theorem La_subset (A : Set (Atom C)) (X : Set C) : La A X ⊆ A :=
  fun _ h => h.1

theorem La_mono (A : Set (Atom C)) {X Y : Set C} (h : X ⊆ Y) :
    La A X ⊆ La A Y :=
  fun _ hφ => ⟨hφ.1, Atom.loSet_mono h hφ.2⟩

/-- Prop 2.14 (4) on sets of constants: `La` of a union is the union of the `La`. -/
theorem La_union (A : Set (Atom C)) (X Y : Set C) :
    La A (X ∪ Y) = La A X ∪ La A Y := by
  ext φ
  constructor
  · rintro ⟨hφ, hlo⟩
    rcases (Atom.loSet_union φ X Y).mp hlo with h | h
    · exact Or.inl ⟨hφ, h⟩
    · exact Or.inr ⟨hφ, h⟩
  · rintro (⟨hφ, h⟩ | ⟨hφ, h⟩)
    · exact ⟨hφ, (Atom.loSet_union φ X Y).mpr (Or.inl h)⟩
    · exact ⟨hφ, (Atom.loSet_union φ X Y).mpr (Or.inr h)⟩

/-- Prop 2.14 (5) on sets of constants: the induced order is the inclusion of the `La`. -/
theorem atOrder_iff_La_subset (A : Set (Atom C)) (X Y : Set C) :
    atOrder A X Y ↔ La A X ⊆ La A Y := by
  constructor
  · intro h φ hφ
    exact ⟨hφ.1, h φ hφ.1 hφ.2⟩
  · intro h φ hφA hlo
    exact (h ⟨hφA, hlo⟩).2

/-!
## Compatibility and the full atomization `Ω` (Def 2.16)
-/

/-- **Def 2.16** · `\label{definition:compatible}`: `φ` is compatible with a positive
theory `Th` if it discriminates no duple of `Th`: "every duple of `M` discriminated by `φ` is
negative in `M`". Used below for sets of atoms (`Omega`) and in IASPresentation for presented
semilattices (`Presentation.Omega`). -/
def Compatible (Th : Set (Duple C)) (φ : Atom C) : Prop :=
  ∀ r ∈ Th, φ.loSet r.1 → φ.loSet r.2

theorem compatible_iff_not_discriminates {Th : Set (Duple C)} {φ : Atom C} :
    Compatible Th φ ↔ ∀ r ∈ Th, ¬ Discriminates φ r := by
  constructor
  · intro h r hr hd
    exact hd.2 (h r hr hd.1)
  · intro h r hr hlo
    by_contra hn
    exact h r hr ⟨hlo, hn⟩

/-- Compatibility is antitone in the theory. -/
theorem Compatible.anti {Th Th' : Set (Duple C)} {φ : Atom C}
    (hsub : Th' ⊆ Th) (h : Compatible Th φ) : Compatible Th' φ :=
  fun r hr => h r (hsub hr)

/-- **Def 2.16** · `\label{definition:compatible}`, carrier-free: `Ω(M)`, "the set of all
atoms compatible with `M`", for the semilattice of the set of atoms `A` with terms `T`. -/
def Omega (T : TermSet C) (A : Set (Atom C)) : Set (Atom C) :=
  {φ | Compatible (posTh T A) φ}

theorem mem_Omega {T : TermSet C} {A : Set (Atom C)} {φ : Atom C} :
    φ ∈ Omega T A ↔ Compatible (posTh T A) φ := Iff.rfl

/-- Prose after Def 2.16: "if `M` is atomized by a set of atoms `A`, then `A ⊆ Ω(M)`". -/
theorem subset_Omega (T : TermSet C) (A : Set (Atom C)) : A ⊆ Omega T A :=
  fun φ hφ _ hr hlo => hr.2 φ hφ hlo

/-- Def 2.16 unfolded: `φ ∈ Ω(M)` if and only if every duple of `M` discriminated by `φ`
is negative in `M`. -/
theorem mem_Omega_iff_discriminates_neg {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} :
    φ ∈ Omega T A ↔
      ∀ r : Duple C, IsDupleOf T r → Discriminates φ r → r ∈ negTh T A := by
  constructor
  · intro h r hr hd
    refine ⟨hr, fun ho => ?_⟩
    exact hd.2 (h r ⟨hr, ho⟩ hd.1)
  · intro h r hr hlo
    by_contra hn
    exact (h r hr.1 ⟨hlo, hn⟩).2 hr.2

/-- Adding compatible atoms does not change the positive theory (prose after Def 2.16:
"if `A` atomizes `M` and `A ⊆ B ⊆ Ω(M)`, then `B` atomizes `M`"). -/
theorem posTh_union_of_subset_Omega {T : TermSet C} {A B : Set (Atom C)}
    (hB : B ⊆ Omega T A) : posTh T (A ∪ B) = posTh T A := by
  apply Set.Subset.antisymm
  · exact posTh_anti Set.subset_union_left T
  · intro r hr
    refine ⟨hr.1, ?_⟩
    intro φ hφ hlo
    rcases hφ with hφ | hφ
    · exact hr.2 φ hφ hlo
    · exact hB hφ r hr hlo

/-- Prose after Def 2.16: "`A ∪ {φ}` atomizes `M` if and only if `φ ∈ Ω(M)`",
carrier-free: `φ` is compatible with `M` if and only if `A ∪ {φ}` has the positive theory of
`A`. -/
theorem mem_Omega_iff_posTh_insert {T : TermSet C} {A : Set (Atom C)}
    (φ : Atom C) :
    φ ∈ Omega T A ↔ posTh T (insert φ A) = posTh T A := by
  constructor
  · intro hφ
    rw [← Set.union_singleton]
    refine posTh_union_of_subset_Omega ?_
    intro ψ hψ
    rcases hψ with rfl
    exact hφ
  · intro h r hr hlo
    have hr' : r ∈ posTh T (insert φ A) := by rw [h]; exact hr
    exact hr'.2 φ (Set.mem_insert φ A) hlo

/-- Prose after Def 2.16: "`Ω(M)` atomizes `M`", carrier-free: `Ω(M)` has the positive
theory of `A`. -/
theorem posTh_Omega (T : TermSet C) (A : Set (Atom C)) :
    posTh T (Omega T A) = posTh T A := by
  apply Set.Subset.antisymm
  · exact posTh_anti (subset_Omega T A) T
  · intro r hr
    exact ⟨hr.1, fun φ hφ hlo => hφ r hr hlo⟩

/-- `Ω` depends on the set of atoms only through its positive theory. -/
theorem Omega_eq_of_posTh_eq {T : TermSet C} {A B : Set (Atom C)}
    (h : posTh T A = posTh T B) : Omega T A = Omega T B := by
  unfold Omega
  rw [h]

theorem Omega_idem (T : TermSet C) (A : Set (Atom C)) :
    Omega T (Omega T A) = Omega T A :=
  Omega_eq_of_posTh_eq (posTh_Omega T A)

/-- Prose after Prop 2.20: the zero atom "discriminates no duple, so it is compatible with
every semilattice over `C`". -/
theorem zero_mem_Omega [Nonempty C] (T : TermSet C) (A : Set (Atom C)) :
    Atom.zero C ∈ Omega T A :=
  fun r hr _ => (Atom.zero_loSet r.2).mpr (T.nonempty_of_mem hr.1.2)

/-!
## (AS6)
-/

/-- (AS6) for the semilattice of `A`: every term of `T` has an atom of `A` lower than it.
By Prop 2.21 this is the condition for `A` to atomize ("spawn", prose after Prop 2.20) a
semilattice with terms `T`: the upper constant segments of its atoms cover `C`. -/
def Spawns (T : TermSet C) (A : Set (Atom C)) : Prop :=
  ∀ X : Set C, T.mem X → ∃ φ ∈ A, φ.loSet X

theorem Spawns.mono {T : TermSet C} {A B : Set (Atom C)} (hAB : A ⊆ B)
    (h : Spawns T A) : Spawns T B := by
  intro X hX
  obtain ⟨φ, hφ, hlo⟩ := h X hX
  exact ⟨φ, hAB hφ, hlo⟩

theorem spawns_iff_La_nonempty (T : TermSet C) (A : Set (Atom C)) :
    Spawns T A ↔ ∀ X : Set C, T.mem X → (La A X).Nonempty := by
  constructor
  · intro h X hX
    obtain ⟨φ, hφ, hlo⟩ := h X hX
    exact ⟨φ, hφ, hlo⟩
  · intro h X hX
    obtain ⟨φ, hφ, hlo⟩ := h X hX
    exact ⟨φ, hφ, hlo⟩

/-- A set of atoms containing `⊖_C` satisfies (AS6): `⊖_C` is lower than every term
(Prop 2.21). -/
theorem spawns_of_zero_mem [Nonempty C] {T : TermSet C} {A : Set (Atom C)}
    (h : Atom.zero C ∈ A) : Spawns T A :=
  fun X hX => ⟨Atom.zero C, h, (Atom.zero_loSet X).mpr (T.nonempty_of_mem hX)⟩

/-- **Prop 2.21**, carrier-free, first part: `A ∪ {⊖_C}` satisfies (AS6). The semilattice
`M_A` is constructed in IASSpawned. -/
theorem spawns_insert_zero [Nonempty C] (T : TermSet C) (A : Set (Atom C)) :
    Spawns T (insert (Atom.zero C) A) :=
  spawns_of_zero_mem (Set.mem_insert _ _)
