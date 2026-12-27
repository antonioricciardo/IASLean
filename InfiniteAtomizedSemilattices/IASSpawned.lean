/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASSpawned.lean — the semilattice spawned by a set of atoms (paper §2, Proposition 2.21).

Formalizes Prop 2.21 (`proposition:spawned`): "`A ∪ {⊖_C}` atomizes a semilattice `M_A` over
`C` with terms `T`, unique up to an interpretation-preserving isomorphism. Moreover, `A`
itself atomizes `M_A` if and only if the upper constant segments of the atoms of `A` cover
`C`." The construction is also used for `M + N` (prose before Prop 3.9: the semilattice
spawned by `A ∪ B`) and for Def 3.17 (`Ω(M) ∖ dis_M(R)` atomizes a semilattice by Prop 2.21).

Design choices:
* The carrier is the `M_A = {L_A(t) : t ∈ T}` of the paper's proof: the subtype
  `Spawned T A` of `Set (Atom C)`, with union as join and inclusion as order, and
  `ν(t) = L_A(t)` (`Spawned.ofTerm`). The order `atOrder` and the segments `La` of
  IASTheories are therefore the order and the elements of `M_A`.
* Uniqueness for a semilattice atomized by `A` is the paper's map `x ↦ L^a_N(x)`
  (`Atomizes.toSpawned`), a bijective interpretation-preserving homomorphism. For a
  semilattice atomized by `A ∪ {⊖_C}` it is obtained from the positive theories through
  Prop 3.6, so this file imports IASFreedom.

Choice: the inverse of a bijective homomorphism (`InterpIso.of_bijective`), and in
`interpIso_of_posTh_eq` a term for each element (`FreerHom.ofSubsetFun`).
-/
module

public import InfiniteAtomizedSemilattices.IASFreedom
public import InfiniteAtomizedSemilattices.IASCompatibleAtoms

/-!
# IASLean §2 — the spawned semilattice `M_A` (Prop 2.21)

* `Spawned T A` — the carrier `{L_A(t) : t ∈ T}` with union and inclusion;
  `Spawned.ofTerm A t = L_A(t)`.
* `spawned T A : Presentation C (Spawned T A)` — `T` is a set of terms for `M_A`.
* `prop_2_21_1` — `A ∪ {⊖_C}` atomizes `M_A`; `prop_2_21_2` — `A` atomizes `M_A` if and
  only if the upper constant segments of its atoms cover `C` (`atomizes_spawned_of_spawns`
  with (AS6) as `Spawns`).
* `spawned_posTh` — the positive theory of `M_A` is the positive theory of `A`.
* `prop_2_21_3`, `prop_2_21_3'` — uniqueness: a semilattice over `C` with terms `T`
  atomized by `A`, or by `A ∪ {⊖_C}`, is isomorphic to `M_A` by an interpretation-preserving
  isomorphism.
* `Atomizes.toSpawned` — the map `x ↦ L^a_N(x)` of the proof, an interpretation-preserving
  bijection onto `M_A`.
* `spawned_lo_iff` — in `M_A`, `φ < x` for `φ ∈ A` is `φ ∈ x`.
-/

@[expose] public section

universe u v

variable {C : Type u}

/-!
## The carrier
-/

/-- **Prop 2.21** · `\label{proposition:spawned}`: the carrier of the semilattice `M_A` spawned
by `A` with terms `T`. Proof of Prop 2.21: "let `M_A = {L_A(t) : t ∈ T}`", with
`L_A(t) = {φ ∈ A : Uᶜ(φ) ∩ C(t) ≠ ∅}`, "a semilattice with union as join and inclusion as
order". -/
def Spawned (T : TermSet C) (A : Set (Atom C)) : Type u :=
  {S : Set (Atom C) // ∃ t : Free T, S = La A t.constants}

namespace Spawned

variable {T : TermSet C} {A : Set (Atom C)}

/-- The element `L_A(t)` of `M_A`. -/
def ofTerm (A : Set (Atom C)) (t : Free T) : Spawned T A :=
  ⟨La A t.constants, t, rfl⟩

@[simp] theorem ofTerm_val (t : Free T) : (ofTerm A t).1 = La A t.constants := rfl

/-- `M_A` with union as join and inclusion as order (proof of Prop 2.21: `M_A` "is closed under
union, so it is a semilattice with union as join and inclusion as order"). -/
instance : SemilatticeSup (Spawned T A) where
  le x y := x.1 ⊆ y.1
  le_refl _ := subset_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := Subtype.ext (Set.Subset.antisymm h1 h2)
  sup x y := ⟨x.1 ∪ y.1, by
    obtain ⟨t, ht⟩ := x.2
    obtain ⟨s, hs⟩ := y.2
    exact ⟨t ⊔ s, by rw [Free.constants_sup, La_union, ht, hs]⟩⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h1 h2 := Set.union_subset h1 h2

theorem le_def {x y : Spawned T A} : x ≤ y ↔ x.1 ⊆ y.1 := Iff.rfl

@[simp] theorem sup_val (x y : Spawned T A) : (x ⊔ y).1 = x.1 ∪ y.1 := rfl

end Spawned

/-!
## `T` is a set of terms for `M_A`
-/

/-- **Prop 2.21**, proof: "`T` is a set of terms for `M_A`, Definition 2.6", with
`ν(t) = L_A(t)`: "`ν(t)` is the least upper bound in `M_A` of the constants of `t`, also when
`t` is infinite", and `ν` is surjective by construction. -/
def spawned (T : TermSet C) (A : Set (Atom C)) : Presentation C (Spawned T A) where
  T := T
  nu := Spawned.ofTerm A
  nu_isLUB t := by
    constructor
    · rintro x ⟨c, hc, rfl⟩
      show La A (Free.const T c).constants ⊆ La A t.constants
      rw [Free.constants_const]
      exact La_mono A (Set.singleton_subset_iff.mpr hc)
    · intro u hu
      show La A t.constants ⊆ u.1
      intro φ hφ
      obtain ⟨hφA, hlo⟩ := hφ
      obtain ⟨c, hc, hcU⟩ := hlo
      have h1 : La A (Free.const T c).constants ⊆ u.1 := hu ⟨c, hc, rfl⟩
      exact h1 ⟨hφA, (Atom.loSet_singleton φ c).mpr hcU⟩
  nu_surjective := by
    intro x
    obtain ⟨t, ht⟩ := x.2
    exact ⟨t, Subtype.ext ht.symm⟩

@[simp] theorem spawned_T (T : TermSet C) (A : Set (Atom C)) : (spawned T A).T = T := rfl

@[simp] theorem spawned_nu (T : TermSet C) (A : Set (Atom C)) (t : Free T) :
    (spawned T A).nu t = Spawned.ofTerm A t := rfl

/-!
## Prop 2.21: the atomizations of `M_A`
-/

/-- **Prop 2.21** · `\label{proposition:spawned}`, first part: "`A ∪ {⊖_C}` atomizes a
semilattice `M_A` over `C` with terms `T`". (AS3): the order of `M_A` is the inclusion of the
`L_A(t)`, which is the order induced by `A`, and `⊖_C` discriminates no duple. (AS6): `⊖_C`
is lower than every element. -/
theorem prop_2_21_1 [Nonempty C] (T : TermSet C) (A : Set (Atom C)) :
    Atomizes (spawned T A) (insert (Atom.zero C) A) where
  as3 t s := by
    show La A t.constants ⊆ La A s.constants ↔
      atOrder (insert (Atom.zero C) A) t.constants s.constants
    rw [← atOrder_iff_La_subset]
    constructor
    · intro h φ hφ hlo
      rcases hφ with rfl | hφA
      · exact (Atom.zero_loSet _).mpr s.constants_nonempty
      · exact h φ hφA hlo
    · intro h φ hφ hlo
      exact h φ (Set.mem_insert_of_mem _ hφ) hlo
  as6 := spawns_insert_zero T A

/-- If `A` satisfies (AS6) for `T`, `A` atomizes `M_A` (Prop 2.21, with (AS6) as
`Spawns`). -/
theorem atomizes_spawned_of_spawns {T : TermSet C} {A : Set (Atom C)}
    (hA : Spawns T A) : Atomizes (spawned T A) A where
  as3 t s := by
    show La A t.constants ⊆ La A s.constants ↔ atOrder A t.constants s.constants
    exact (atOrder_iff_La_subset A _ _).symm
  as6 := hA

/-- **Prop 2.21** · `\label{proposition:spawned}`, second part: "moreover, `A` itself atomizes
`M_A` if and only if the upper constant segments of the atoms of `A` cover `C`". -/
theorem prop_2_21_2 (T : TermSet C) (A : Set (Atom C)) :
    Atomizes (spawned T A) A ↔ ∀ c : C, ∃ φ ∈ A, c ∈ φ.Uc :=
  ⟨fun h => (spawns_iff_cover T A).mp h.as6,
    fun hcov => atomizes_spawned_of_spawns ((spawns_iff_cover T A).mpr hcov)⟩

/-!
## The theory of `M_A`
-/

/-- The positive theory of `M_A` is the positive theory of the set of atoms `A`
(IASTheories), with no hypothesis on `A`: the carrier-free statements are statements about
`M_A`. -/
theorem spawned_posTh (T : TermSet C) (A : Set (Atom C)) :
    (spawned T A).posTh = posTh T A := by
  ext r
  constructor
  · rintro ⟨h1, h2, hle⟩
    exact ⟨⟨h1, h2⟩, (atOrder_iff_La_subset A r.1 r.2).mpr hle⟩
  · rintro ⟨⟨h1, h2⟩, ho⟩
    exact ⟨h1, h2, (atOrder_iff_La_subset A r.1 r.2).mp ho⟩

/-!
## The map `x ↦ L^a_N(x)`
-/

namespace Atomizes

variable {M : Type v} [SemilatticeSup M] {P : Presentation C M} {A : Set (Atom C)}

/-- Proof of Prop 2.21, uniqueness: the map `x ↦ L^a_N(x)` from a semilattice atomized by
`A` to `M_A`; it preserves the interpretation of terms (`La_nu`). -/
def toSpawned (h : Atomizes P A) : InterpHom P (spawned P.T A) where
  toFun x := ⟨P.La A x, by
    obtain ⟨t, rfl⟩ := P.nu_surjective x
    exact ⟨t, h.La_nu t⟩⟩
  map_sup x y := by
    apply Subtype.ext
    show P.La A (x ⊔ y) = P.La A x ∪ P.La A y
    obtain ⟨t, rfl⟩ := P.nu_surjective x
    obtain ⟨s, rfl⟩ := P.nu_surjective y
    rw [← P.nu_sup, h.La_nu, h.La_nu, h.La_nu, Free.constants_sup, La_union]
  map_nu X h1 h2 := by
    apply Subtype.ext
    show P.La A (P.nu ⟨X, h1⟩) = La A X
    exact h.La_nu ⟨X, h1⟩

@[simp] theorem toSpawned_toFun_val (h : Atomizes P A) (x : M) :
    (h.toSpawned.toFun x).1 = P.La A x := rfl

/-- `x ↦ L^a_N(x)` is injective, by Prop 2.14 (5). -/
theorem toSpawned_injective (h : Atomizes P A) :
    Function.Injective h.toSpawned.toFun := by
  intro x y hxy
  have h1 : P.La A x = P.La A y := congrArg Subtype.val hxy
  exact le_antisymm ((h.prop_2_14_5 x y).mpr h1.subset)
    ((h.prop_2_14_5 y x).mpr h1.symm.subset)

/-- `x ↦ L^a_N(x)` is surjective: every `L_A(t)` is the image of `ν_N(t)` (`La_nu`). -/
theorem toSpawned_surjective (h : Atomizes P A) :
    Function.Surjective h.toSpawned.toFun := by
  intro y
  obtain ⟨t, ht⟩ := y.2
  refine ⟨P.nu t, Subtype.ext ?_⟩
  show P.La A (P.nu t) = y.1
  rw [h.La_nu t, ht]

end Atomizes

/-! ## Uniqueness -/

/-- **Prop 2.21** · `\label{proposition:spawned}`, uniqueness: `M_A` is "unique up to an
interpretation-preserving isomorphism": a semilattice `N` over `C` with terms `T` atomized
by `A` is isomorphic to `M_A`. As in the paper, "`ν_N(t) ↦ L_A(t)` is a well-defined order
isomorphism `N → M_A`, and it is interpretation-preserving": the map is `Atomizes.toSpawned`. -/
theorem prop_2_21_3 {M : Type v} [SemilatticeSup M] {P : Presentation C M}
    {A : Set (Atom C)} (h : Atomizes P A) :
    Presentation.InterpIso P (spawned P.T A) :=
  Presentation.InterpIso.of_bijective h.toSpawned
    ⟨h.toSpawned_injective, h.toSpawned_surjective⟩

/-- **Prop 2.21**, uniqueness, for the atomization by `A ∪ {⊖_C}`: a semilattice over `C`
with terms `T` atomized by `A ∪ {⊖_C}` is isomorphic to `M_A`, "the zero atom being lower than
both or than neither" of the terms of a duple: the two semilattices have the same positive
theory (`posTh_insert_zero`), and Prop 3.6 applies in both directions. -/
theorem prop_2_21_3' [Nonempty C] {M : Type v} [SemilatticeSup M]
    {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P (insert (Atom.zero C) A)) :
    Presentation.InterpIso P (spawned P.T A) :=
  interpIso_of_posTh_eq rfl
    (h.posTh_eq.trans ((posTh_insert_zero P.T A).trans (spawned_posTh P.T A).symm))

/-!
## The relation `φ < x` in `M_A`
-/

/-- In `M_A`, `φ < x` for an atom `φ ∈ A` is `φ ∈ x`: the elements of `M_A` are sets of
atoms. -/
theorem spawned_lo_iff [Nonempty C] {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (hφ : φ ∈ A) (x : Spawned T A) :
    (spawned T A).lo φ x ↔ φ ∈ x.1 := by
  obtain ⟨t, rfl⟩ := (spawned T A).nu_surjective x
  rw [(prop_2_21_1 T A).lo_nu (Set.mem_insert_of_mem _ hφ) t]
  show φ.loSet t.constants ↔ φ ∈ La A t.constants
  exact ⟨fun hlo => ⟨hφ, hlo⟩, fun hm => hm.2⟩
