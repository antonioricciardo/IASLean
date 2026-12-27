/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASMathlibCompletelyIrreducible.lean — general lattice theory, on Mathlib only: nothing from
this library is imported, and the file follows Mathlib's conventions.

Content: completely inf-irreducible elements of a complete lattice (`sInfIrred`) and the
Birkhoff–Frink decomposition — in a compactly generated complete lattice every element is
the infimum of completely inf-irreducible elements (`sInf_sInfIrred_ge_eq`,
`exists_sInfIrred_decomposition`).  Neither is in the version of Mathlib this library uses.
The file is used for Rem 4.32 (IASBirkhoffFrinkLattice).
-/
module

public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.Irreducible
public import Mathlib.Order.Zorn

/-!
# Completely inf-irreducible elements and the Birkhoff–Frink decomposition

An element `a` of a complete lattice is *completely inf-irreducible* (completely
meet-irreducible) if it belongs to every set whose infimum it is.  Equivalently, `a` is
strictly below the infimum of the elements strictly above it, so `a` has a unique upper
cover.

## Main definitions

* `sInfIrred a`: `a` is completely inf-irreducible.

## Main results

* `sInfIrred_iff_lt_sInf_Ioi`: `a` is completely inf-irreducible iff `a < sInf (Set.Ioi a)`.
* `IsCompactElement.exists_sInfIrred_of_not_le`: if `k` is compact and `¬ k ≤ a`, there is a
  completely inf-irreducible `m ≥ a` with `¬ k ≤ m` (an element maximal among those not
  above `k`).
* `sInf_sInfIrred_ge_eq`, `exists_sInfIrred_decomposition`: in a compactly generated complete
  lattice every element is the infimum of the completely inf-irreducible elements above it
  (Birkhoff–Frink).

## References

* G. Birkhoff, O. Frink, *Representations of lattices by sets*, Trans. Amer. Math. Soc. 64
  (1948), 299–316 (Theorems 5 and 7).

## Tags

completely meet-irreducible, completely inf-irreducible, algebraic lattice, compactly
generated lattice, Birkhoff–Frink
-/

@[expose] public section

variable {α : Type*}

section InfSet

variable [InfSet α]

/-- An element of a complete lattice is *completely inf-irreducible* (completely
meet-irreducible) if it belongs to every set of which it is the infimum.  The infimum of the
empty set is `⊤`, so `⊤` is not completely inf-irreducible (`sInfIrred.ne_top`). -/
def sInfIrred (a : α) : Prop :=
  ∀ ⦃s : Set α⦄, sInf s = a → a ∈ s

end InfSet

section CompleteLattice

variable [CompleteLattice α] {a k : α}

theorem sInfIrred.ne_top (ha : sInfIrred a) : a ≠ ⊤ := by
  intro h
  have hmem : a ∈ (∅ : Set α) := ha (s := ∅) (sInf_empty.trans h.symm)
  exact Set.notMem_empty a hmem

/-- A completely inf-irreducible element is inf-irreducible. -/
theorem sInfIrred.infIrred (ha : sInfIrred a) : InfIrred a := by
  refine ⟨fun hmax => ha.ne_top (isMax_iff_eq_top.mp hmax), fun b c hbc => ?_⟩
  have hmem : a ∈ ({b, c} : Set α) := ha (s := {b, c}) (sInf_pair.trans hbc)
  rcases hmem with h | h
  · exact Or.inl h.symm
  · exact Or.inr (Set.mem_singleton_iff.mp h).symm

/-- An element is completely inf-irreducible iff it is strictly below the infimum of the
elements strictly above it. -/
theorem sInfIrred_iff_lt_sInf_Ioi : sInfIrred a ↔ a < sInf (Set.Ioi a) := by
  constructor
  · intro ha
    have hle : a ≤ sInf (Set.Ioi a) := le_sInf fun b hb => le_of_lt (Set.mem_Ioi.mp hb)
    refine lt_of_le_of_ne hle fun h => ?_
    have hmem : a ∈ Set.Ioi a := ha h.symm
    exact lt_irrefl a (Set.mem_Ioi.mp hmem)
  · intro h s hs
    by_contra has
    have hle : sInf (Set.Ioi a) ≤ sInf s := by
      refine le_sInf fun x hx => sInf_le ?_
      have hax : a ≤ x := by
        rw [← hs]
        exact sInf_le hx
      have hne : a ≠ x := by
        intro hEq
        apply has
        rw [hEq]
        exact hx
      exact Set.mem_Ioi.mpr (lt_of_le_of_ne hax hne)
    rw [hs] at hle
    exact lt_irrefl a (lt_of_lt_of_le h hle)

/-- An element maximal among those not above a compact element `k` is completely
inf-irreducible, and such an element exists above every `a` with `¬ k ≤ a` (Zorn's lemma).
This is the key step of the Birkhoff–Frink decomposition. -/
theorem IsCompactElement.exists_sInfIrred_of_not_le (hk : IsCompactElement k)
    (hka : ¬ k ≤ a) : ∃ m, a ≤ m ∧ ¬ k ≤ m ∧ sInfIrred m := by
  -- chains of elements not above `k` are bounded by their supremum, by compactness
  have hchain : ∀ c ⊆ {x : α | ¬ k ≤ x}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {x : α | ¬ k ≤ x}, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro hk_le
    obtain ⟨x, hx, hkx⟩ := hk c (sSup c) ⟨y, hy⟩ hc.directedOn (isLUB_sSup c) hk_le
    have hx' : ¬ k ≤ x := hcS hx
    exact hx' hkx
  obtain ⟨m, ham, hm⟩ := zorn_le_nonempty₀ {x : α | ¬ k ≤ x} hchain a hka
  have hkm : ¬ k ≤ m := hm.prop
  refine ⟨m, ham, hkm, ?_⟩
  -- if `m = sInf s` with `m ∉ s`, every element of `s` is strictly above `m`, hence above `k`
  intro s hs
  by_contra hms
  apply hkm
  rw [← hs]
  refine le_sInf fun x hx => ?_
  by_contra hkx
  have hmx : m ≤ x := by
    rw [← hs]
    exact sInf_le hx
  have hxS : x ∈ {x : α | ¬ k ≤ x} := hkx
  have hxm : x ≤ m := hm.le_of_ge hxS hmx
  have hEq : x = m := le_antisymm hxm hmx
  rw [hEq] at hx
  exact hms hx

/-- **Birkhoff–Frink.**  In a compactly generated complete lattice every element is the
infimum of the completely inf-irreducible elements above it. -/
theorem sInf_sInfIrred_ge_eq [IsCompactlyGenerated α] (a : α) :
    sInf {m : α | sInfIrred m ∧ a ≤ m} = a := by
  apply le_antisymm
  · refine le_iff_forall_isCompactElement.mpr fun k hk hkle => ?_
    by_contra hka
    obtain ⟨m, ham, hkm, hm⟩ := hk.exists_sInfIrred_of_not_le hka
    have hmem : m ∈ {m : α | sInfIrred m ∧ a ≤ m} := ⟨hm, ham⟩
    exact hkm (hkle.trans (sInf_le hmem))
  · exact le_sInf fun m hm => hm.2

/-- **Birkhoff–Frink**, existential form: in a compactly generated complete lattice every
element is the infimum of a set of completely inf-irreducible elements (the infinite analogue
of `exists_infIrred_decomposition`). -/
theorem exists_sInfIrred_decomposition [IsCompactlyGenerated α] (a : α) :
    ∃ s : Set α, sInf s = a ∧ ∀ ⦃b⦄, b ∈ s → sInfIrred b :=
  ⟨{m : α | sInfIrred m ∧ a ≤ m}, sInf_sInfIrred_ge_eq a, fun _ hb => hb.1⟩

end CompleteLattice
