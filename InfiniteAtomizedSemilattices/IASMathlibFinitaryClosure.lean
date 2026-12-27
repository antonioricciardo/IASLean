/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASMathlibFinitaryClosure.lean — general lattice theory, on Mathlib only: nothing from this
library is imported, and the file follows Mathlib's conventions.

Content: finitary (algebraic) closure operators on a complete lattice.  The closed elements
of a closure operator form a complete lattice (instance, lifted along Mathlib's Galois
insertion `ClosureOperator.gi`); if the operator is finitary and the ambient lattice is
compactly generated, so is the lattice of closed elements — "the closed sets of a closure
property of finite character form an algebraic lattice".  None of this is in the version of
Mathlib this library uses.  The file is used for Rem 4.32 (IASBirkhoffFrinkLattice).
-/
module

public import Mathlib.Order.Closure
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finitary closure operators

A closure operator `c` on a complete lattice is *finitary* (or *algebraic*) if the supremum of
every nonempty directed set of closed elements is closed.  For a closure operator on sets this
holds as soon as the closure of a set is the union of the closures of its finite subsets
(`ClosureOperator.isFinitary_of_forall_finite`).

## Main definitions

* `ClosureOperator.instCompleteLatticeCloseds`: the closed elements of a closure operator on a
  complete lattice form a complete lattice; infima are computed in the ambient lattice
  (`ClosureOperator.coe_sInf_closeds`).
* `ClosureOperator.IsFinitary`: finitary closure operators.

## Main results

* `ClosureOperator.IsFinitary.coe_sSup_closeds`: for a finitary closure operator, suprema of
  nonempty directed sets of closed elements are computed in the ambient lattice.
* `ClosureOperator.IsFinitary.isCompactElement_toCloseds`: the closure of a compact element is
  a compact element of the lattice of closed elements.
* `ClosureOperator.IsFinitary.isCompactlyGenerated_closeds`: the closed elements of a finitary
  closure operator on a compactly generated complete lattice form a compactly generated
  complete lattice.

## References

* G. Birkhoff, O. Frink, *Representations of lattices by sets*, Trans. Amer. Math. Soc. 64
  (1948), 299–316 (Theorem 1).

## Tags

closure operator, finitary, algebraic closure operator, algebraic lattice, compactly generated
-/

@[expose] public section

variable {α : Type*}

namespace ClosureOperator

section CompleteLattice

variable [CompleteLattice α] {c : ClosureOperator α}

/-- A closure operator on a complete lattice is *finitary* (or *algebraic*) if the supremum of
every nonempty directed set of closed elements is closed. -/
def IsFinitary (c : ClosureOperator α) : Prop :=
  ∀ ⦃D : Set α⦄, D.Nonempty → DirectedOn (· ≤ ·) D → (∀ x ∈ D, c.IsClosed x) →
    c.IsClosed (sSup D)

/-- The image in the ambient order of a directed set of closed elements is directed. -/
theorem directedOn_coe_image {D : Set c.Closeds} (hdir : DirectedOn (· ≤ ·) D) :
    DirectedOn (· ≤ ·) (Subtype.val '' D) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
  have hxz' : (x : α) ≤ (z : α) := hxz
  have hyz' : (y : α) ≤ (z : α) := hyz
  exact ⟨z.1, ⟨z, hz, rfl⟩, hxz', hyz'⟩

theorem IsFinitary.isClosed_sSup_coe_image (hc : c.IsFinitary) {D : Set c.Closeds}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    c.IsClosed (sSup (Subtype.val '' D)) := by
  refine hc (hne.image Subtype.val) (directedOn_coe_image hdir) ?_
  rintro _ ⟨x, -, rfl⟩
  exact x.2

/-- For a finitary closure operator, the closure of a compact element is a compact element of
the partial order of closed elements. -/
theorem IsFinitary.isCompactElement_toCloseds (hc : c.IsFinitary) {k : α}
    (hk : IsCompactElement k) : IsCompactElement (c.toCloseds k) := by
  intro D u hne hdir hu hku
  have hcl : c.IsClosed (sSup (Subtype.val '' D)) := hc.isClosed_sSup_coe_image hne hdir
  -- the supremum in `α` of the members of `D` is closed, hence an upper bound of `D` above `u`
  have hub : (⟨sSup (Subtype.val '' D), hcl⟩ : c.Closeds) ∈ upperBounds D := by
    intro x hx
    have hx' : (x : α) ≤ sSup (Subtype.val '' D) := le_sSup ⟨x, hx, rfl⟩
    exact hx'
  have hu1 : u ≤ (⟨sSup (Subtype.val '' D), hcl⟩ : c.Closeds) := hu.2 hub
  have hu2 : (u : α) ≤ sSup (Subtype.val '' D) := hu1
  have hku' : c k ≤ (u : α) := hku
  have hk' : k ≤ sSup (Subtype.val '' D) := (c.le_closure k).trans (hku'.trans hu2)
  obtain ⟨y, hy, hky⟩ := hk (Subtype.val '' D) (sSup (Subtype.val '' D))
    (hne.image Subtype.val) (directedOn_coe_image hdir) (isLUB_sSup _) hk'
  obtain ⟨x, hx, rfl⟩ := hy
  have hxcl : c.IsClosed (x : α) := x.2
  have hle : c k ≤ (x : α) := closure_min hky hxcl
  exact ⟨x, hx, hle⟩

/-- The closed elements of a closure operator on a complete lattice form a complete lattice:
infima are computed in the ambient lattice, suprema are the closures of the ambient suprema. -/
instance instCompleteLatticeCloseds (c : ClosureOperator α) : CompleteLattice c.Closeds :=
  c.gi.liftCompleteLattice

/-- Infima of closed elements are computed in the ambient lattice. -/
theorem coe_sInf_closeds (S : Set c.Closeds) :
    ((sInf S : c.Closeds) : α) = sInf (Subtype.val '' S) := by
  have hcl : c.IsClosed (sInf (Subtype.val '' S)) := by
    refine sInf_isClosed ?_
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    have h : sInf S ≤ x := sInf_le hx
    exact h
  · have hlb : (⟨sInf (Subtype.val '' S), hcl⟩ : c.Closeds) ≤ sInf S := by
      refine le_sInf ?_
      intro x hx
      have h : sInf (Subtype.val '' S) ≤ (x : α) := sInf_le ⟨x, hx, rfl⟩
      exact h
    exact hlb

/-- For a finitary closure operator, suprema of nonempty directed sets of closed elements are
computed in the ambient lattice. -/
theorem IsFinitary.coe_sSup_closeds (hc : c.IsFinitary) {D : Set c.Closeds}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ((sSup D : c.Closeds) : α) = sSup (Subtype.val '' D) := by
  have hcl : c.IsClosed (sSup (Subtype.val '' D)) := hc.isClosed_sSup_coe_image hne hdir
  apply le_antisymm
  · have hub : sSup D ≤ (⟨sSup (Subtype.val '' D), hcl⟩ : c.Closeds) := by
      refine sSup_le ?_
      intro x hx
      have h : (x : α) ≤ sSup (Subtype.val '' D) := le_sSup ⟨x, hx, rfl⟩
      exact h
    exact hub
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have h : x ≤ sSup D := le_sSup hx
    exact h

/-- Every closed element is the supremum, in the lattice of closed elements, of the closures
of the compact elements below it. -/
theorem sSup_toCloseds_compact_le_eq [IsCompactlyGenerated α] (c : ClosureOperator α)
    (x : c.Closeds) :
    sSup (c.toCloseds '' {k : α | IsCompactElement k ∧ k ≤ (x : α)}) = x := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨k, hk, rfl⟩
    have hxcl : c.IsClosed (x : α) := x.2
    have h : c k ≤ (x : α) := closure_min hk.2 hxcl
    exact h
  · have h0 : (x : α) ≤ sSup {k : α | IsCompactElement k ∧ k ≤ (x : α)} :=
      le_of_eq (sSup_compact_le_eq (x : α)).symm
    have h1 : sSup {k : α | IsCompactElement k ∧ k ≤ (x : α)} ≤
        ((sSup (c.toCloseds '' {k : α | IsCompactElement k ∧ k ≤ (x : α)}) : c.Closeds) : α) := by
      refine sSup_le ?_
      intro k hk
      have hmem : c.toCloseds k ∈
          c.toCloseds '' {k : α | IsCompactElement k ∧ k ≤ (x : α)} := ⟨k, hk, rfl⟩
      have h2 : c.toCloseds k ≤
          sSup (c.toCloseds '' {k : α | IsCompactElement k ∧ k ≤ (x : α)}) := le_sSup hmem
      have h3 : c k ≤
          ((sSup (c.toCloseds '' {k : α | IsCompactElement k ∧ k ≤ (x : α)}) : c.Closeds) : α) :=
        h2
      exact (c.le_closure k).trans h3
    have h4 : (x : α) ≤
        ((sSup (c.toCloseds '' {k : α | IsCompactElement k ∧ k ≤ (x : α)}) : c.Closeds) : α) :=
      h0.trans h1
    exact h4

/-- The closed elements of a finitary closure operator on a compactly generated complete
lattice form a compactly generated complete lattice. -/
theorem IsFinitary.isCompactlyGenerated_closeds [IsCompactlyGenerated α] (hc : c.IsFinitary) :
    IsCompactlyGenerated c.Closeds := by
  refine ⟨fun x => ⟨c.toCloseds '' {k : α | IsCompactElement k ∧ k ≤ (x : α)}, ?_,
    isLUB_iff_sSup_eq.mpr (sSup_toCloseds_compact_le_eq c x)⟩⟩
  rintro _ ⟨k, hk, rfl⟩
  exact hc.isCompactElement_toCloseds hk.1

end CompleteLattice

/-- A closure operator on sets of finite character — the closure of a set is the union of the
closures of its finite subsets — is finitary. -/
theorem isFinitary_of_forall_finite {X : Type*} {c : ClosureOperator (Set X)}
    (h : ∀ (s : Set X) (x : X), x ∈ c s → ∃ t : Set X, t ⊆ s ∧ t.Finite ∧ x ∈ c t) :
    c.IsFinitary := by
  intro D hne hdir hcl
  rw [isClosed_iff_closure_le]
  intro x hx
  obtain ⟨t, hts, htfin, hxt⟩ := h (sSup D) x hx
  have hts' : t ⊆ ⋃₀ D := hts
  have hdir' : DirectedOn (· ⊆ ·) D := hdir
  obtain ⟨F, hFD, htF⟩ := hdir'.exists_mem_subset_of_finite_of_subset_sUnion hne htfin hts'
  have hF : c F = F := (hcl F hFD).closure_eq
  have htF' : t ≤ F := htF
  have hmono : c t ⊆ c F := c.monotone htF'
  have hxF : x ∈ c F := hmono hxt
  rw [hF] at hxF
  have hx' : x ∈ ⋃₀ D := Set.mem_sUnion.mpr ⟨F, hFD, hxF⟩
  exact hx'

end ClosureOperator

/-! ### Sets are compactly generated (needed with this version of Mathlib) -/

/-- A singleton is a compact element of the lattice of sets. -/
theorem Set.isCompactElement_singleton {X : Type*} (x : X) :
    IsCompactElement ({x} : Set X) := by
  intro D u _ _ hu hxu
  have hxu' : x ∈ u := Set.singleton_subset_iff.mp hxu
  have hub : ⋃₀ D ∈ upperBounds D := by
    intro F hF
    exact Set.subset_sUnion_of_mem hF
  have hle : u ⊆ ⋃₀ D := hu.2 hub
  obtain ⟨F, hFD, hxF⟩ := Set.mem_sUnion.mp (hle hxu')
  exact ⟨F, hFD, Set.singleton_subset_iff.mpr hxF⟩

/-- The lattice of sets is compactly generated (by the singletons).  On Mathlib master this is
an instance of `IsAtomistic → IsCompactlyGenerated`; stated as a theorem, not an instance. -/
theorem Set.isCompactlyGenerated (X : Type*) : IsCompactlyGenerated (Set X) := by
  refine ⟨fun s => ⟨(fun x : X => ({x} : Set X)) '' s, ?_, isLUB_iff_sSup_eq.mpr ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact Set.isCompactElement_singleton x
  · ext y
    constructor
    · intro hy
      have hy' : y ∈ ⋃₀ ((fun x : X => ({x} : Set X)) '' s) := hy
      obtain ⟨F, hF, hyF⟩ := Set.mem_sUnion.mp hy'
      obtain ⟨x, hx, rfl⟩ := hF
      have hyx : y = x := Set.mem_singleton_iff.mp hyF
      rw [hyx]
      exact hx
    · intro hy
      have h : y ∈ ⋃₀ ((fun x : X => ({x} : Set X)) '' s) :=
        Set.mem_sUnion.mpr ⟨{y}, ⟨y, hy, rfl⟩, Set.mem_singleton y⟩
      exact h
