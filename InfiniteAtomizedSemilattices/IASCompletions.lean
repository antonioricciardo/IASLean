/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASCompletions.lean — completions, carrier-free (paper §4, Prop 4.19 – Cor 4.23).

Proves the restriction lemma (the theory of an atom set over `T` is the restriction to the
duples of `T` of its theory over all terms), defines Def 4.20, and proves the carrier-free
forms of Prop 4.19 (2), Prop 4.21, Thm 4.22 and Cor 4.23. The statements about presented
semilattices are in IASFreestCompletion.

Design choices:
* Carrier-free, "the complete semilattice spawned by `A`" is the atom set `A` read with all
  non-empty subsets of `C` as terms, `posTh (TermSet.all C) A`, and "the freest completion
  of the semilattice atomized by `A`" is the freest model of `posTh T A` over all terms,
  `IsFreest (TermSet.all C) (posTh T A) ·`.
* `prop_4_21_theory` asks (AS6) of both atom sets, for the case `⊖_C`, and does not assume
  `posTh T A₁ = posTh T A₂`, which follows from complete equivalence
  (`posTh_eq_of_posTh_all_eq`).
-/
module

public import InfiniteAtomizedSemilattices.IASAtomCardinality

/-!
# IASLean §4 — Completions, carrier-free (Prop 4.19 – Cor 4.23)

Contents:

* **The restriction lemma**: `mem_posTh_iff_restrict_all`, `posTh_eq_restrict_all`,
  `mem_negTh_iff_restrict_all`, `posTh_subset_posTh_all`, `omega_all_subset_omega`.
* **Prop 4.19 (2)**, carrier-free: `prop_4_19_2_atoms`, `posTh_eq_of_posTh_all_eq`.
* **Def 4.20** `CompletelyEquivalent` and **Prop 4.21**, carrier-free: `prop_4_21_theory`.
* **Thm 4.22**, carrier-free: `thm_4_22_isFreest`. **Cor 4.23**, carrier-free:
  `cor_4_23_theory`.
* `Free.lift` — a term of `T` read as a term of a larger set of terms.
-/

@[expose] public section

universe u

variable {C : Type u}

/-! ## The restriction lemma

The order of atoms and terms does not mention `T`, and a duple of `T` has non-empty
components, hence is a duple over all terms. So the theory over `T` of a set of atoms is
the restriction to the duples of `T` of its theory over all terms: this is how the paper
passes between `S` and its completions. -/

theorem mem_posTh_iff_restrict_all {T : TermSet C} {A : Set (Atom C)}
    {r : Duple C} :
    r ∈ posTh T A ↔ IsDupleOf T r ∧ r ∈ posTh (TermSet.all C) A := by
  constructor
  · rintro ⟨hdup, hord⟩
    exact ⟨hdup, ⟨T.nonempty_of_mem hdup.1, T.nonempty_of_mem hdup.2⟩, hord⟩
  · rintro ⟨hdup, -, hord⟩
    exact ⟨hdup, hord⟩

theorem posTh_eq_restrict_all (T : TermSet C) (A : Set (Atom C)) :
    posTh T A = {r : Duple C | IsDupleOf T r} ∩ posTh (TermSet.all C) A := by
  ext r
  exact mem_posTh_iff_restrict_all

theorem mem_negTh_iff_restrict_all {T : TermSet C} {A : Set (Atom C)}
    {r : Duple C} :
    r ∈ negTh T A ↔ IsDupleOf T r ∧ r ∈ negTh (TermSet.all C) A := by
  constructor
  · rintro ⟨hdup, hord⟩
    exact ⟨hdup, ⟨T.nonempty_of_mem hdup.1, T.nonempty_of_mem hdup.2⟩, hord⟩
  · rintro ⟨hdup, -, hord⟩
    exact ⟨hdup, hord⟩

theorem posTh_subset_posTh_all (T : TermSet C) (A : Set (Atom C)) :
    posTh T A ⊆ posTh (TermSet.all C) A :=
  fun _ hr => (mem_posTh_iff_restrict_all.mp hr).2

/-- Compatibility with the all-terms theory is the stronger condition:
`Ω_all(A) ⊆ Ω_T(A)` (`Compatible.anti` along the restriction). -/
theorem omega_all_subset_omega (T : TermSet C) (A : Set (Atom C)) :
    Omega (TermSet.all C) A ⊆ Omega T A := by
  intro φ hφ
  exact mem_Omega.mpr
    (Compatible.anti (posTh_subset_posTh_all T A) (mem_Omega.mp hφ))

/-! ## Prop 4.19 (2), carrier-free -/

/-- **Prop 4.19 (2)** · `\label{proposition:completion_atomization_base}`, carrier-free:
if the theory of `B` over all terms restricts on the duples of `T` to the theory of `A`,
then `B` has the theory of `A` over `T`. This is "any atomization of a completion `M` of
`S` is also an atomization of `S`", with the completion given by its theory (Prop 4.19
(1): same positive duples over `T`). The statement for presented semilattices is
`Presentation.prop_4_19_2` (IASFreestCompletion). -/
theorem prop_4_19_2_atoms {T : TermSet C} {A B : Set (Atom C)}
    (h : {r : Duple C | IsDupleOf T r} ∩ posTh (TermSet.all C) B
      = posTh T A) :
    posTh T B = posTh T A := by
  rw [posTh_eq_restrict_all T B]
  exact h

/-- Equal theories over all terms restrict to equal theories over `T` (Prop 4.19 (2) for
two atom sets that spawn the same complete semilattice; used by `prop_4_21_theory`). -/
theorem posTh_eq_of_posTh_all_eq {T : TermSet C} {A B : Set (Atom C)}
    (h : posTh (TermSet.all C) B = posTh (TermSet.all C) A) :
    posTh T B = posTh T A := by
  rw [posTh_eq_restrict_all T B, h, ← posTh_eq_restrict_all T A]

/-! ## Def 4.20 and Prop 4.21 -/

/-- **Def 4.20**. Two sets of atoms are **completely equivalent** if "the complete
semilattices they spawn have the same positive theories over the set of every duple over
`C`, with finite or infinite terms". -/
def CompletelyEquivalent (A₁ A₂ : Set (Atom C)) : Prop :=
  posTh (TermSet.all C) A₁ = posTh (TermSet.all C) A₂

theorem CompletelyEquivalent.symm {A₁ A₂ : Set (Atom C)}
    (h : CompletelyEquivalent A₁ A₂) : CompletelyEquivalent A₂ A₁ :=
  Eq.symm h

/-- The step of **Prop 4.21**: an atom of `A₁` non-redundant with `S` lies in every
completely equivalent `A₂`. Paper proof: `φ` is non-redundant with the complete semilattice
`M` spawned by `A₁`, because every atom compatible with `M` is compatible with `S`
(`omega_all_subset_omega`); `M` is complete, so `φ` is non-weakly-redundant with `M`
(`nonRedundantM_iff_nonWRDiscrM_of_isComplete`), and it belongs to every atomization of `M`
(Cor 4.10), in particular to `A₂`. For `φ = ⊖_C` the argument is
`zero_mem_of_spawns_of_nonRedundantM`, which uses (AS6) for `A₂`. -/
theorem mem_of_mem_nonRedundantM_of_completelyEquivalent {T : TermSet C}
    {A₁ A₂ : Set (Atom C)} (hsp₂ : Spawns T A₂)
    (heq : CompletelyEquivalent A₁ A₂) {φ : Atom C} (hφ₁ : φ ∈ A₁)
    (hNR : NonRedundantM T A₁ φ) : φ ∈ A₂ := by
  by_cases hne : φ.Ucᶜ.Nonempty
  · -- lift non-redundancy to the all level
    have hNRall : NonRedundantM (TermSet.all C) A₁ φ := by
      refine ⟨subset_Omega (TermSet.all C) A₁ hφ₁, fun hred => hNR.2 ?_⟩
      exact hred.mono (omega_all_subset_omega T A₁)
    have hNWRall : NonWRDiscrM (TermSet.all C) A₁ φ :=
      (nonRedundantM_iff_nonWRDiscrM_of_isComplete
        TermSet.all_isComplete hne).mp hNRall
    exact nwrdSetM_subset_of_posTh_eq heq.symm (mem_NWRDSetM.mpr hNWRall)
  · -- `φ = ⊖_C` (`C` is non-empty since `φ` exists)
    obtain ⟨c0, -⟩ := φ.Uc_nonempty
    have hCne : Nonempty C := ⟨c0⟩
    have hEq : φ = Atom.zero C := by
      apply Atom.ext
      rw [Atom.zero_Uc]
      apply Set.Subset.antisymm (Set.subset_univ _)
      intro d _
      by_contra hd
      exact hne ⟨d, hd⟩
    rw [hEq] at hNR ⊢
    exact zero_mem_of_spawns_of_nonRedundantM hNR
      (posTh_eq_of_posTh_all_eq heq.symm) hsp₂

/-- **Prop 4.21**, carrier-free: for completely equivalent atomizations `A₁`, `A₂` of `S`,
`A₁ ∩ NR(S) = A₂ ∩ NR(S)`, and the same holds for the set `NWRDSetM` of the compatible
atoms that are the only compatible atom discriminating some duple (the first alternative
of Prop 4.9), which is contained in `NR(S)`. `NR(S)` is written with `A₁`
(`NRSetM T A₁`); `A₂` gives the same set, since `posTh T A₁ = posTh T A₂`
(`nonRedundantM_congr_posTh`). -/
theorem prop_4_21_theory {T : TermSet C} {A₁ A₂ : Set (Atom C)}
    (hsp₁ : Spawns T A₁) (hsp₂ : Spawns T A₂)
    (heq : CompletelyEquivalent A₁ A₂) :
    A₁ ∩ NRSetM T A₁ = A₂ ∩ NRSetM T A₁ ∧
      A₁ ∩ NWRDSetM T A₁ = A₂ ∩ NWRDSetM T A₁ := by
  have hpos : posTh T A₁ = posTh T A₂ :=
    posTh_eq_of_posTh_all_eq heq.symm |>.symm
  have key₁₂ : ∀ φ ∈ A₁, NonRedundantM T A₁ φ → φ ∈ A₂ := fun φ hφ hNR =>
    mem_of_mem_nonRedundantM_of_completelyEquivalent hsp₂ heq hφ hNR
  have key₂₁ : ∀ φ ∈ A₂, NonRedundantM T A₁ φ → φ ∈ A₁ := fun φ hφ hNR =>
    mem_of_mem_nonRedundantM_of_completelyEquivalent hsp₁ heq.symm hφ
      ((nonRedundantM_congr_posTh hpos φ).mp hNR)
  constructor
  · apply Set.Subset.antisymm
    · rintro φ ⟨hφ₁, hNR⟩
      exact ⟨key₁₂ φ hφ₁ hNR, hNR⟩
    · rintro φ ⟨hφ₂, hNR⟩
      exact ⟨key₂₁ φ hφ₂ hNR, hNR⟩
  · apply Set.Subset.antisymm
    · rintro φ ⟨hφ₁, hNWR⟩
      exact ⟨key₁₂ φ hφ₁ (nwrdSetM_subset_nrSetM T A₁ hNWR), hNWR⟩
    · rintro φ ⟨hφ₂, hNWR⟩
      exact ⟨key₂₁ φ hφ₂ (nwrdSetM_subset_nrSetM T A₁ hNWR), hNWR⟩

/-! ## Thm 4.22 and Cor 4.23, carrier-free -/

/-- **Thm 4.22** · `\label{theorem:freest_completion}`, carrier-free: `Ω(S)`, read with all
non-empty subsets of `C` as terms, is the freest model of the positive theory of `S`:
`IsFreest (TermSet.all C) (posTh T A) (Omega T A)`. Paper proof: a duple negative in a
competitor is discriminated by one of its atoms, which is compatible with `S`, hence in
`Ω(S)`. The statement for presented semilattices is `Presentation.thm_4_22`. -/
theorem thm_4_22_isFreest (T : TermSet C) (A : Set (Atom C)) :
    IsFreest (TermSet.all C) (posTh T A) (Omega T A) := by
  refine ⟨?_, ?_⟩
  · -- posTh T A holds in the all-theory of Ω(S)
    intro r hr
    have hr' : r ∈ posTh T (Omega T A) := by
      rw [posTh_Omega]
      exact hr
    exact ⟨⟨T.nonempty_of_mem hr.1.1, T.nonempty_of_mem hr.1.2⟩, hr'.2⟩
  · -- minimality: competitors' discriminators are compatible, hence in Ω
    intro B hB r hr
    refine ⟨hr.1, ?_⟩
    intro ψ hψB hlo
    have hψΩ : ψ ∈ Omega T A := by
      intro s hs hslo
      exact (hB hs).2 ψ hψB hslo
    exact hr.2 ψ hψΩ hlo

/-- **Cor 4.23** · `\label{corollary:freest_completion_same_atoms}`, carrier-free:
`Ω(M) = Ω(S)` for the freest completion `M` of `S`, as
`Omega (TermSet.all C) (Omega T A) = Omega T A`. The statement for presented semilattices
is `Presentation.cor_4_23`. -/
theorem cor_4_23_theory (T : TermSet C) (A : Set (Atom C)) :
    Omega (TermSet.all C) (Omega T A) = Omega T A := by
  apply Set.Subset.antisymm
  · intro φ hφ s hs hslo
    exact hφ _ ((thm_4_22_isFreest T A).models hs) hslo
  · exact subset_Omega (TermSet.all C) (Omega T A)

/-! ## Terms of `T` as terms of a larger set of terms -/

namespace Free

/-- Transport of terms along a term-set inclusion. -/
def lift {T T' : TermSet C} (h : ∀ X : Set C, T.mem X → T'.mem X)
    (t : Free T) : Free T' :=
  ⟨t.1, h t.1 t.2⟩

@[simp] theorem constants_lift {T T' : TermSet C}
    (h : ∀ X : Set C, T.mem X → T'.mem X) (t : Free T) :
    (lift h t).constants = t.constants := rfl

end Free
