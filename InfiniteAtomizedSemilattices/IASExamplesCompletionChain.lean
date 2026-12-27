/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASExamplesCompletionChain.lean — Example 4.24 and the descending chain of Example 4.36
(paper §4).

Formalizes Ex 4.24 (the atomizations `A` and `B` of `F_C(∅)` and their completions), Ex 4.36
(the descending chain `c₀ > c₁ > c₂ > ⋯`) and the remark after Def 4.2 that uses the same
chain. `C = ℕ`, the constant `c_k` is `k`.

Design choices:
* In Ex 4.24 the finitely generated `S` is `F_C(∅)`, presented by `Pfree (TermSet.fin ℕ)`;
  `B = {φ_c :< {c}}` is `singletonAtoms ℕ`, and `A = {φ_i} ∪ {φ_{0i}}`, `i ≥ 1`, is `A24`
  (indices shifted by one: `phiA1_24 i :< {c_{i+1}}`, `phiA0_24 i :< {c₀, c_{i+1}}`). The
  complete semilattice spawned by `A` is `MA24 := spawned (TermSet.all ℕ) A24` (Prop 2.21),
  and the freest completion of `S` is the one spawned by `Ω(S)` (Thm 4.22).
* In Ex 4.36 the descending chain is given by its atomization `A = {φ_i :< {c₀, …, c_i}}`
  (`A36`), with the finite terms: the claims are carrier-free, on `(TermSet.fin ℕ, A36)`.
-/
module

public import InfiniteAtomizedSemilattices.IASClassification
public import InfiniteAtomizedSemilattices.IASFreestCompletion

/-!
# IASLean §4 — Example 4.24 and Example 4.36

* **Ex 4.24**: `ex_4_24_r_not_fg`, `ex_4_24_A_atomizes_MA`, `ex_4_24_r_pos_MA`,
  `ex_4_24_A_atomizes_S`, `ex_4_24_single_nonRedundant`, `ex_4_24_single_weaklyRedundant`,
  `ex_4_24_B_nonRedundant_weaklyRedundant`, `ex_4_24_phi0_notMem_A`,
  `ex_4_24_phi0_not_isJoinOf_A`, `ex_4_24_MA_not_freest`, `ex_4_24_isJoinOf_B`,
  `ex_4_24_B_atomizes_freest`, `ex_4_24_freest_eq_Ftilde`.
* **Remark after Def 4.2**: `ex_4_36_fullPin_not_term`, `ex_4_36_pins`.
* **Ex 4.36**: `ex_4_36_Omega_eq`, `ex_4_36_zero_redundant`, `ex_4_36_nonWeaklyRedundant`,
  `ex_4_36_coinfinite`, `ex_4_36_pin`.
-/

@[expose] public section

namespace IASExamples

/-- An atom `φ_c :< {c}` is a union of no other atoms: a component would have an empty upper
constant segment. -/
theorem single_not_reducible {C : Type _} (c : C) (W : Set (Atom C)) :
    ¬ Reducible (Atom.single c) W := by
  intro h
  obtain ⟨ψ, _, _, hss, hcψ⟩ :=
    h.exists_component (show c ∈ (Atom.single c).Uc by
      rw [Atom.single_Uc]; exact Set.mem_singleton_iff.mpr rfl)
  rw [Atom.single_Uc] at hss                       -- hss : ψ.Uc ⊂ {c}
  obtain ⟨hsub, hne⟩ := Set.ssubset_iff_subset_ne.mp hss
  exact hne (Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hcψ))

/-- The complement of the upper constant segment of `φ_c :< {c}` is non-empty: `φ_c ≠ ⊖_C`. -/
private theorem single_compl_nonempty (c : ℕ) : (Atom.single c).Ucᶜ.Nonempty :=
  ⟨c + 1, fun h => by
    rw [Atom.single_Uc] at h
    exact absurd (Set.mem_singleton_iff.mp h) (Nat.succ_ne_self c)⟩

/-! ## Ex 4.24 — the atoms, `A` and `B` -/

/-- The atom `φ_{0i} :< {c₀, c_i}`, `i ≥ 1` (here `phiA0_24 i :< {c₀, c_{i+1}}`). -/
def phiA0_24 (i : ℕ) : Atom ℕ :=
  Atom.ofUc ({0, i + 1} : Set ℕ) ⟨0, Set.mem_insert 0 _⟩

@[simp] theorem phiA0_24_Uc (i : ℕ) : (phiA0_24 i).Uc = {0, i + 1} := rfl

/-- The atom `φ_i :< {c_i}`, `i ≥ 1` (here `phiA1_24 i :< {c_{i+1}}`). -/
def phiA1_24 (i : ℕ) : Atom ℕ := Atom.single (i + 1)

@[simp] theorem phiA1_24_Uc (i : ℕ) : (phiA1_24 i).Uc = {i + 1} := rfl

/-- **Ex 4.24**: `A = {φ₁, φ₂, …} ∪ {φ₀₁, φ₀₂, …}`. -/
def A24 : Set (Atom ℕ) :=
  Set.range phiA1_24 ∪ Set.range phiA0_24

/-- Every atom over `C` is compatible with `S = F_C(∅)` (Prop 2.17). -/
theorem ex_4_24_Omega_B_univ :
    Omega (TermSet.fin ℕ) (singletonAtoms ℕ) = Set.univ := by
  refine Set.eq_univ_of_forall (fun ψ => ?_)
  rw [mem_Omega]
  intro r hr hlo
  exact Atom.loSet_mono ((atOrder_singletonAtoms_iff r.1 r.2).mp hr.2) hlo

/-! ## Ex 4.24 — in `S`, the atoms of `B` are non-redundant and weakly redundant -/

/-- **Ex 4.24**: "in `S`, `φ₀` is non-redundant … that is to say, `φ₀` cannot be written as a
join of other atoms" (every atom of `B`). -/
theorem ex_4_24_single_nonRedundant (c : ℕ) :
    NonRedundantM (TermSet.fin ℕ) (singletonAtoms ℕ) (Atom.single c) :=
  ⟨by rw [ex_4_24_Omega_B_univ]; exact Set.mem_univ _,
   single_not_reducible c _⟩

/-- **Ex 4.24**: "every finitely generated duple discriminated by `φ₀` is also discriminated
by at least one atom in the set `{φ₀₁, φ₀₂, …}`" (every atom `φ_c` of `B`): a duple
`(c, t)` discriminated by `φ_c` has `c ∉ C(t)`, and for a constant `d ∉ C(t)`, `d ≠ c`, the
atom with upper constant segment `{c, d}` discriminates it too. This is the first condition
of weak redundancy. -/
theorem single_wrDiscrM_fin (c : ℕ) :
    WRDiscrM (TermSet.fin ℕ) (singletonAtoms ℕ) (Atom.single c) := by
  intro c' X hXmem hdisc
  -- single c discriminates ({c'},X) ⟹ c' = c and c ∉ X
  have hc'c : c' = c := by
    have h := hdisc.1
    rw [Atom.loSet_singleton, Atom.single_Uc, Set.mem_singleton_iff] at h
    exact h
  subst c'
  have hcX : c ∉ X := fun hcXmem => hdisc.2 ((Atom.single_loSet c X).mpr hcXmem)
  have hXfin : X.Finite := hXmem.1
  -- fresh d ∉ X, d ≠ c
  obtain ⟨d, hd⟩ : ((X ∪ {c})ᶜ).Nonempty :=
    (Set.Finite.infinite_compl (hXfin.union (Set.finite_singleton c))).nonempty
  rw [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hd
  -- hd : d ∉ X ∧ d ≠ c
  refine ⟨Atom.ofUc ({c, d} : Set ℕ) (Set.nonempty_of_mem (Set.mem_insert c _)), ?_, ?_, ?_⟩
  · rw [ex_4_24_Omega_B_univ]; exact Set.mem_univ _
  · -- ⟨{c,d}⟩ ≠ single c  (d ∈ {c,d}, d ≠ c)
    intro hEq
    have h1 : ({c, d} : Set ℕ) = {c} := by
      have := congrArg Atom.Uc hEq
      rw [Atom.ofUc_Uc, Atom.single_Uc] at this; exact this
    have hd_in : d ∈ ({c, d} : Set ℕ) :=
      Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
    rw [h1, Set.mem_singleton_iff] at hd_in
    exact hd.2 hd_in
  · -- ⟨{c,d}⟩ discriminates ({c},X)
    refine ⟨?_, ?_⟩
    · rw [Atom.loSet_singleton, Atom.ofUc_Uc]
      exact Set.mem_insert c _
    · -- ¬ ⟨{c,d}⟩.loSet X : no x ∈ X lies in {c,d} (c ∉ X, d ∉ X)
      intro hcon
      rw [Atom.loSet_iff_exists, Atom.ofUc_Uc] at hcon
      obtain ⟨x, hxX, hx2⟩ := hcon
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx2
      rcases hx2 with rfl | rfl
      · exact hcX hxX
      · exact hd.1 hxX

/-- **Ex 4.24**: "in `S`, `φ₀` is non-redundant but weakly redundant … in fact, the atoms
in `B` are weakly redundant in `S`". -/
theorem ex_4_24_single_weaklyRedundant (c : ℕ) :
    WeaklyRedundantM (TermSet.fin ℕ) (singletonAtoms ℕ) (Atom.single c) :=
  (weaklyRedundantM_iff_wrDiscrM_of_ne_zero (single_compl_nonempty c)).mpr
    (single_wrDiscrM_fin c)

/-- **Ex 4.24**: "thus, `S` admits an atomization where all the atoms are non-redundant and
weakly-redundant": the atomization `B` of Prop 2.18. -/
theorem ex_4_24_B_nonRedundant_weaklyRedundant :
    Atomizes (Pfree (TermSet.fin ℕ)) (singletonAtoms ℕ) ∧
      ∀ φ ∈ singletonAtoms ℕ,
        φ ∈ (Pfree (TermSet.fin ℕ)).NRM ∧ φ ∈ (Pfree (TermSet.fin ℕ)).WRM := by
  have h : Atomizes (Pfree (TermSet.fin ℕ)) (singletonAtoms ℕ) := prop_2_18 (TermSet.fin ℕ)
  refine ⟨h, ?_⟩
  rintro φ ⟨c, rfl⟩
  constructor
  · rw [Presentation.nrM_eq h]
    exact mem_NRSetM.mpr (ex_4_24_single_nonRedundant c)
  · rw [Presentation.wrM_eq h]
    exact ex_4_24_single_weaklyRedundant c

/-! ## Ex 4.24 — `φ₀` and the atomization `A` -/

/-- **Ex 4.24**: `φ₀` "is not in the set `A`". -/
theorem ex_4_24_phi0_notMem_A : Atom.single 0 ∉ A24 := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩)
  · have h := congrArg Atom.Uc hi
    rw [phiA1_24_Uc, Atom.single_Uc, Set.singleton_eq_singleton_iff] at h
    exact Nat.succ_ne_zero i h
  · have h := congrArg Atom.Uc hi
    rw [phiA0_24_Uc, Atom.single_Uc] at h                     -- h : {0, i+1} = {0}
    have hmem : (i + 1) ∈ ({0, i + 1} : Set ℕ) :=
      Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
    rw [h, Set.mem_singleton_iff] at hmem
    exact Nat.succ_ne_zero i hmem

/-- **Ex 4.24**: `φ₀` "nor can it be formed as a union of atoms of `A`", so "the atomization
`A` is missing some non-redundant atoms of `Ω(S)`". -/
theorem ex_4_24_phi0_not_isJoinOf_A : ¬ IsJoinOfAtoms (Atom.single 0) A24 := by
  intro h
  obtain ⟨ψ, hψA, hsub, h0⟩ :=
    h.exists_component (show (0 : ℕ) ∈ (Atom.single 0).Uc by
      rw [Atom.single_Uc]; exact Set.mem_singleton_iff.mpr rfl)
  rw [Atom.single_Uc] at hsub                                 -- hsub : ψ.Uc ⊆ {0}
  have hEq : ψ.Uc = {0} :=
    Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h0)
  have : ψ = Atom.single 0 := Atom.ext (by rw [hEq, Atom.single_Uc])
  rw [this] at hψA
  exact ex_4_24_phi0_notMem_A hψA

/-- **Ex 4.24**: "every atom of `Ω(S)` is either in `B` or it can be formed as a union of atoms
of `B`". -/
theorem ex_4_24_isJoinOf_B (ψ : Atom ℕ) : IsJoinOfAtoms ψ (singletonAtoms ℕ) := by
  refine ⟨Atom.single '' ψ.Uc, ?_, ?_⟩
  · rintro χ ⟨c, -, rfl⟩; exact Set.mem_range_self c
  · ext c
    constructor
    · intro hc
      rw [Set.mem_iUnion₂]
      exact ⟨Atom.single c, Set.mem_image_of_mem _ hc, by
        rw [Atom.single_Uc]; exact Set.mem_singleton_iff.mpr rfl⟩
    · intro hc
      rw [Set.mem_iUnion₂] at hc
      obtain ⟨χ, ⟨c', hc', rfl⟩, hcχ⟩ := hc
      rw [Atom.single_Uc, Set.mem_singleton_iff] at hcχ
      subst hcχ; exact hc'

/-- `B` and `Ω(S)` spawn the same complete semilattice ("`B` and `Ω(S)` atomize the same
model"): they are completely equivalent, Def 4.20. -/
theorem ex_4_24_completelyEquivalent :
    CompletelyEquivalent (singletonAtoms ℕ)
      (Omega (TermSet.fin ℕ) (singletonAtoms ℕ)) := by
  rw [ex_4_24_Omega_B_univ]
  -- goal : posTh (all) (singletonAtoms) = posTh (all) univ
  apply Set.Subset.antisymm
  · intro r hr
    exact ⟨hr.1, fun φ _ hlo =>
      Atom.loSet_mono ((atOrder_singletonAtoms_iff r.1 r.2).mp hr.2) hlo⟩
  · exact posTh_anti (Set.subset_univ _) (TermSet.all ℕ)

/-! ## Ex 4.24 — the duple `r` and the complete semilattice spawned by `A` -/

/-- **Ex 4.24**: the duple `r = (c₀, ⊙_{i≥1} c_i)`. -/
def r24 : Duple ℕ := ({0}, {i : ℕ | 1 ≤ i})

/-- **Ex 4.24**: "this duple cannot be considered on a finitely generated semilattice": its
right term is infinite. -/
theorem ex_4_24_r_not_fg : ¬ IsFGDuple r24 := by
  intro h
  have hfin : ({i : ℕ | 1 ≤ i} : Set ℕ).Finite := h.2.1
  exact Set.infinite_of_injective_forall_mem Nat.succ_injective
    (fun n => (Nat.succ_le_succ (Nat.zero_le n) : Nat.succ n ∈ {i : ℕ | 1 ≤ i})) hfin

/-- `A` has the positive theory of `B` over the finite terms: a finitely generated duple
discriminated by `φ_c` is discriminated by an atom of `A`. -/
theorem ex_4_24_A_posTh :
    posTh (TermSet.fin ℕ) A24 = posTh (TermSet.fin ℕ) (singletonAtoms ℕ) := by
  apply Set.Subset.antisymm
  · intro r hr
    refine ⟨hr.1, (atOrder_singletonAtoms_iff r.1 r.2).mpr ?_⟩
    intro c hc
    by_contra hcr
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · subst hc0
      have hfin : r.2.Finite := hr.1.2.1
      obtain ⟨d, hd⟩ : ((r.2 ∪ {0})ᶜ).Nonempty :=
        (Set.Finite.infinite_compl (hfin.union (Set.finite_singleton 0))).nonempty
      rw [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or] at hd
      obtain ⟨i, rfl⟩ : ∃ i, d = i + 1 := Nat.exists_eq_succ_of_ne_zero hd.2
      have hfire : (phiA0_24 i).loSet r.1 := ⟨0, hc, Set.mem_insert 0 _⟩
      obtain ⟨y, hyr, hy⟩ := hr.2 (phiA0_24 i) (Or.inr ⟨i, rfl⟩) hfire
      rw [phiA0_24_Uc, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hcr hyr
      · exact hd.1 hyr
    · obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hcpos)
      have hfire : (phiA1_24 i).loSet r.1 := ⟨i + 1, hc, Set.mem_singleton _⟩
      obtain ⟨y, hyr, hy⟩ := hr.2 (phiA1_24 i) (Or.inl ⟨i, rfl⟩) hfire
      rw [phiA1_24_Uc, Set.mem_singleton_iff] at hy
      rw [hy] at hyr
      exact hcr hyr
  · intro r hr
    exact ⟨hr.1, fun φ _ hlo =>
      Atom.loSet_mono ((atOrder_singletonAtoms_iff r.1 r.2).mp hr.2) hlo⟩

/-- The upper constant segments of the atoms of `A` cover the constants of every term. -/
theorem ex_4_24_A_spawns : Spawns (TermSet.fin ℕ) A24 := by
  refine (spawns_iff_cover _ _).mpr ?_
  intro c
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    exact ⟨phiA0_24 0, Or.inr ⟨0, rfl⟩, Set.mem_insert 0 _⟩
  · obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hcpos)
    exact ⟨phiA1_24 i, Or.inl ⟨i, rfl⟩, Set.mem_singleton _⟩

/-- **Ex 4.24**: "in the case of a finitely generated semilattice `S` over `C`, `A` is an
atomization for the freest model". -/
theorem ex_4_24_A_atomizes_S : Atomizes (Pfree (TermSet.fin ℕ)) A24 :=
  atomizes_iff_posTh_eq.mpr
    ⟨(prop_2_18 (TermSet.fin ℕ)).posTh_eq.trans ex_4_24_A_posTh.symm, ex_4_24_A_spawns⟩

/-- **Ex 4.24**: the complete semilattice atomized by `A`, spawned by `A` with all non-empty
subsets of `C` as terms (Prop 2.21). -/
noncomputable def MA24 : Presentation ℕ (Spawned (TermSet.all ℕ) A24) :=
  spawned (TermSet.all ℕ) A24

/-- `A` atomizes the complete semilattice it spawns: its atoms cover `C` (Prop 2.21). -/
theorem ex_4_24_A_atomizes_MA : Atomizes MA24 A24 :=
  (prop_2_21_2 (TermSet.all ℕ) A24).mpr ((spawns_iff_cover _ _).mp ex_4_24_A_spawns)

/-- **Ex 4.24**: "we can atomize a complete semilattice where that duple is positive by using
`A`": every atom of `A` lower than `c₀` is some `φ_{0i}`, lower than `c_i`. -/
theorem ex_4_24_r_pos_MA : r24 ∈ MA24.posTh := by
  show r24 ∈ (spawned (TermSet.all ℕ) A24).posTh
  rw [spawned_posTh]
  refine ⟨⟨Set.singleton_nonempty 0, ⟨1, Nat.le_refl 1⟩⟩, ?_⟩
  rintro φ (⟨i, rfl⟩ | ⟨i, rfl⟩) hlo
  · obtain ⟨c, hc0, hcφ⟩ := hlo
    have hc0' : c = 0 := hc0
    rw [hc0', phiA1_24_Uc, Set.mem_singleton_iff] at hcφ
    exact absurd hcφ (Nat.succ_ne_zero i).symm
  · exact ⟨i + 1, Nat.succ_le_succ (Nat.zero_le i),
      Set.mem_insert_of_mem 0 (Set.mem_singleton _)⟩

/-- **Ex 4.24**: "by Cor 4.23, `φ₀` is also non-redundant with the freest completion of `S`,
which is complete, so `φ₀` belongs to every atomization of it. Hence, the complete model
generated by `A` is not the freest completion of `S`." -/
theorem ex_4_24_MA_not_freest :
    ¬ Presentation.IsFreestCompletion (Pfree (TermSet.fin ℕ)) MA24 := by
  intro h
  have hS : Atomizes (Pfree (TermSet.fin ℕ)) (singletonAtoms ℕ) := prop_2_18 (TermSet.fin ℕ)
  have hnr : Atom.single 0 ∈ MA24.NRM := by
    rw [h.nrM_eq, Presentation.nrM_eq hS]
    exact mem_NRSetM.mpr (ex_4_24_single_nonRedundant 0)
  exact ex_4_24_phi0_notMem_A
    (Presentation.nrM_subset_of_atomizes_of_isComplete TermSet.all_isComplete
      ex_4_24_A_atomizes_MA hnr)

/-- **Ex 4.24**: "by Prop 4.1, `B` and `Ω(S)` atomize the same model, and in agreement with
Thm 4.22, `B` atomizes the freest complete semilattice over `C`": `B` atomizes the freest
completion of `S`, the complete semilattice spawned by `Ω(S)`. -/
theorem ex_4_24_B_atomizes_freest :
    Atomizes (spawned (TermSet.all ℕ) (Pfree (TermSet.fin ℕ)).Omega) (singletonAtoms ℕ) :=
  Presentation.prop_4_1_general (Pfree (TermSet.fin ℕ)).thm_4_22_Omega_atomizes
    (fun φ _ => (Pfree (TermSet.fin ℕ)).thm_4_22_Omega_atomizes.subset_Omega
      (mem_Omega_Pfree _ φ))
    (fun φ _ => ex_4_24_isJoinOf_B φ)

/-- **Ex 4.24**: the freest completion of `S = F_C(∅)` is "the freest complete semilattice over
`C`", `F̃_C(∅)`, up to an interpretation-preserving isomorphism. -/
theorem ex_4_24_freest_eq_Ftilde :
    Presentation.InterpIso (spawned (TermSet.all ℕ) (Pfree (TermSet.fin ℕ)).Omega)
      (Pfree (TermSet.all ℕ)) := by
  refine interpIso_of_posTh_eq rfl ?_
  rw [spawned_posTh, (prop_2_18 (TermSet.all ℕ)).posTh_eq]
  have hΩ : (Pfree (TermSet.fin ℕ)).Omega = Set.univ :=
    Set.eq_univ_of_forall (mem_Omega_Pfree _)
  rw [hΩ]
  have h : posTh (TermSet.all ℕ) (singletonAtoms ℕ) = posTh (TermSet.all ℕ) Set.univ := by
    have h' := ex_4_24_completelyEquivalent
    rw [ex_4_24_Omega_B_univ] at h'
    exact h'
  exact h.symm

/-! ## The descending chain `c₀ > c₁ > c₂ > ⋯` (remark after Def 4.2, Ex 4.36) -/

/-- The atom `φ_i :< {c₀, …, c_i}`. -/
def φ36 (i : ℕ) : Atom ℕ :=
  Atom.ofUc (Set.Iic i) ⟨0, Set.mem_Iic.mpr (Nat.zero_le i)⟩

@[simp] theorem φ36_Uc (i : ℕ) : (φ36 i).Uc = Set.Iic i := rfl

/-- **Ex 4.36**: `A = {φ_i | i ∈ ℕ}`, the atomization that defines the descending chain. -/
abbrev A36 : Set (Atom ℕ) := Set.range φ36

/-- `φ_i < c_n` if and only if `n ≤ i`. -/
theorem chain36_loSet_single (i n : ℕ) : (φ36 i).loSet {n} ↔ n ≤ i := by
  rw [Atom.loSet_singleton, φ36_Uc, Set.mem_Iic]

/-- No atom of `A` discriminates `(c_x, c_y)` if and only if `y ≤ x`. -/
theorem chain36_atOrder_single (x y : ℕ) :
    atOrder A36 ({x} : Set ℕ) {y} ↔ y ≤ x := by
  constructor
  · intro h
    exact (chain36_loSet_single x y).mp
      (h (φ36 x) ⟨x, rfl⟩ ((chain36_loSet_single x x).mpr le_rfl))
  · intro hyx φ hφ hlo
    obtain ⟨k, rfl⟩ := hφ
    exact (chain36_loSet_single k y).mpr
      (le_trans hyx ((chain36_loSet_single k x).mp hlo))

/-- The order of the constants: `c_x ≤ c_y` if and only if `y ≤ x` (the chain descends). -/
theorem chain36_mem_posTh_single (x y : ℕ) :
    (({x}, {y}) : Duple ℕ) ∈ posTh (TermSet.fin ℕ) A36 ↔ y ≤ x := by
  rw [mem_posTh]
  constructor
  · rintro ⟨_, h⟩; exact (chain36_atOrder_single x y).mp h
  · intro hyx
    exact ⟨⟨(TermSet.fin ℕ).singleton_mem x, (TermSet.fin ℕ).singleton_mem y⟩,
      (chain36_atOrder_single x y).mpr hyx⟩

/-- **Ex 4.36**: "these are, in fact, the only atoms compatible with the model other than
`⊖_C` … `Ω(M) = A ∪ {⊖_C}`": if `c_i ∈ Uᶜ(φ)` and `j < i`, then `c_j ∈ Uᶜ(φ)`, since
`M ⊨ c_j > c_i`. -/
theorem ex_4_36_Omega_eq :
    Omega (TermSet.fin ℕ) A36 = A36 ∪ {Atom.zero ℕ} := by
  apply Set.Subset.antisymm
  · -- ⊆
    intro ψ hψ
    rw [mem_Omega] at hψ                       -- hψ : Compatible (posTh (fin) Adc) ψ
    -- (1) Uᶜ(ψ) is downward closed.
    have hdc : ∀ {a b : ℕ}, a ≤ b → b ∈ ψ.Uc → a ∈ ψ.Uc := by
      intro a b hab hb
      by_contra ha
      have hpos : (({b}, {a}) : Duple ℕ) ∈ posTh (TermSet.fin ℕ) A36 :=
        (chain36_mem_posTh_single b a).mpr hab
      have hlob : ψ.loSet {b} := (Atom.loSet_singleton ψ b).mpr hb
      have hloa : ψ.loSet {a} := hψ (({b}, {a}) : Duple ℕ) hpos hlob
      exact ha ((Atom.loSet_singleton ψ a).mp hloa)
    -- (2) 0 ∈ Uᶜ(ψ)  (Uᶜ nonempty + downward closed).
    obtain ⟨a0, ha0⟩ := ψ.Uc_nonempty
    have h0mem : (0 : ℕ) ∈ ψ.Uc := hdc (Nat.zero_le a0) ha0
    -- (3) split: all of ℕ (⟹ ⊖) or a proper initial segment (⟹ some φ_{m'}).
    by_cases hall : ψ.Uc = Set.univ
    · right
      rw [Set.mem_singleton_iff]
      exact Atom.ext (by rw [hall, Atom.zero_Uc])
    · left
      classical
      have hcompl : ∃ n, n ∉ ψ.Uc := by
        by_contra hcon
        exact hall (Set.eq_univ_of_forall
          (fun n => not_not.mp (fun hn => hcon ⟨n, hn⟩)))
      have hm_spec : Nat.find hcompl ∉ ψ.Uc := Nat.find_spec hcompl
      have hm_min : ∀ k, k < Nat.find hcompl → k ∈ ψ.Uc :=
        fun k hk => not_not.mp (Nat.find_min hcompl hk)
      have hm_pos : 0 < Nat.find hcompl := by
        rcases Nat.eq_zero_or_pos (Nat.find hcompl) with h | h
        · exact absurd (h.symm ▸ h0mem) hm_spec
        · exact h
      obtain ⟨m', hm'⟩ : ∃ k, Nat.find hcompl = k + 1 :=
        ⟨Nat.find hcompl - 1, (Nat.succ_pred_eq_of_pos hm_pos).symm⟩
      have hUc_eq : ψ.Uc = Set.Iic m' := by
        apply Set.Subset.antisymm
        · intro n hn
          rw [Set.mem_Iic]
          by_contra hlt
          have hmle : Nat.find hcompl ≤ n := by
            rw [hm']; exact Nat.succ_le_of_lt (not_le.mp hlt)
          exact hm_spec (hdc hmle hn)
        · intro n hn
          rw [Set.mem_Iic] at hn
          exact hm_min n (by rw [hm']; exact Nat.lt_succ_of_le hn)
      exact ⟨m', Atom.ext (by rw [φ36_Uc, hUc_eq])⟩
  · -- ⊇
    refine Set.union_subset (subset_Omega (TermSet.fin ℕ) A36) ?_
    rw [Set.singleton_subset_iff]
    exact zero_mem_Omega (TermSet.fin ℕ) A36

/-- **Ex 4.36**: "since `M` has no least element, `⊖_C = ▽_i φ_i` is redundant". -/
theorem ex_4_36_zero_redundant : RedundantM (TermSet.fin ℕ) A36 (Atom.zero ℕ) := by
  refine ⟨A36, ?_, ?_⟩
  · rintro φ ⟨i, rfl⟩
    refine ⟨subset_Omega _ _ ⟨i, rfl⟩, fun h => ?_⟩
    have hEq : φ36 i = Atom.zero ℕ := Set.mem_singleton_iff.mp h
    have hmem : i + 1 ∈ (φ36 i).Uc := by
      rw [hEq, Atom.zero_Uc]
      exact Set.mem_univ _
    rw [φ36_Uc, Set.mem_Iic] at hmem
    omega
  · rw [Atom.zero_Uc]
    refine (Set.eq_univ_of_forall fun k => ?_).symm
    exact Set.mem_biUnion (⟨k, rfl⟩ : φ36 k ∈ A36)
      (by rw [φ36_Uc]; exact Set.mem_Iic.mpr le_rfl)

/-- **Ex 4.36**: "`φ_i` is the only atom in `Ω(M)` discriminating `(c_i, c_{i+1})`", so the
first condition of weak redundancy fails for `φ_i`. -/
theorem phi36_nonWRDiscrM (i : ℕ) : NonWRDiscrM (TermSet.fin ℕ) A36 (φ36 i) := by
  have hΩ : φ36 i ∈ Omega (TermSet.fin ℕ) A36 :=
    subset_Omega (TermSet.fin ℕ) A36 ⟨i, rfl⟩
  rw [nonWRDiscrM_iff_exists_unique_discriminator hΩ]
  refine ⟨(({i}, {i + 1}) : Duple ℕ),
    ⟨(TermSet.fin ℕ).singleton_mem i, (TermSet.fin ℕ).singleton_mem (i + 1)⟩,
    ?_, ?_, ?_⟩
  · -- (cᵢ, c_{i+1}) is negative
    rw [mem_negTh]
    refine ⟨⟨(TermSet.fin ℕ).singleton_mem i,
      (TermSet.fin ℕ).singleton_mem (i + 1)⟩, ?_⟩
    rw [chain36_atOrder_single i (i + 1)]
    exact Nat.not_succ_le_self i
  · -- uniqueness among Ω = A ∪ {⊖}
    intro ψ hψΩ hψd
    rw [ex_4_36_Omega_eq] at hψΩ
    rcases hψΩ with hψA | hψ0
    · obtain ⟨k, rfl⟩ := hψA
      have h1 : i ≤ k := (chain36_loSet_single k i).mp hψd.1
      have h2 : ¬ (i + 1 ≤ k) :=
        fun h => hψd.2 ((chain36_loSet_single k (i + 1)).mpr h)
      have h3 : k ≤ i := Nat.lt_succ_iff.mp (not_le.mp h2)
      rw [Nat.le_antisymm h3 h1]
    · -- ψ = ⊖ discriminates nothing (fires on every nonempty set) — vacuous
      rw [Set.mem_singleton_iff] at hψ0; subst hψ0
      exact absurd
        ((Atom.zero_loSet {i + 1}).mpr ⟨i + 1, Set.mem_singleton_iff.mpr rfl⟩) hψd.2
  · -- φᵢ itself discriminates (cᵢ, c_{i+1})
    refine ⟨(chain36_loSet_single i i).mpr le_rfl, ?_⟩
    rw [chain36_loSet_single i (i + 1)]
    exact Nat.not_succ_le_self i

/-- **Ex 4.36**: "nonetheless, `φ_i` is also coinfinite". -/
theorem ex_4_36_coinfinite (i : ℕ) : (φ36 i).Ucᶜ.Infinite := by
  rw [φ36_Uc]
  have hfin : (Set.Iic i).Finite := by
    refine Set.Finite.subset (Finset.range (i + 1)).finite_toSet ?_
    intro k hk
    exact Finset.mem_coe.mpr
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Set.mem_Iic.mp hk)))
  exact hfin.infinite_compl

/-- **Ex 4.36**: "each of the `φ_i` is non-weakly-redundant with `M`". -/
theorem ex_4_36_nonWeaklyRedundant (i : ℕ) :
    NonWeaklyRedundantM (TermSet.fin ℕ) A36 (φ36 i) :=
  (nonWeaklyRedundantM_iff_nonWRDiscrM_of_ne_zero (ex_4_36_coinfinite i).nonempty).mpr
    (phi36_nonWRDiscrM i)

/-- **Ex 4.36**: "`c_{i+1}` is a finite term such that `c ≤ c_{i+1}`, for every
`c ∈ C ∖ Uᶜ(φ_i)`. Thus, `φ_i` being non-weakly-redundant with `M` is consistent with
Prop 4.34": the second alternative of that proposition holds. -/
theorem ex_4_36_pin (i : ℕ) :
    ∃ X : Set ℕ, (TermSet.fin ℕ).mem X ∧
      ∀ c ∈ (φ36 i).Ucᶜ, (({c}, X) : Duple ℕ) ∈ posTh (TermSet.fin ℕ) A36 := by
  refine ⟨{i + 1}, ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩, ?_⟩
  intro c hc
  rw [φ36_Uc, Set.mem_compl_iff, Set.mem_Iic] at hc            -- hc : ¬ c ≤ i
  exact (chain36_mem_posTh_single c (i + 1)).mpr
    (Nat.succ_le_of_lt (not_le.mp hc))

/-- **Remark after Def 4.2**: for the descending chain, "`T_{φ_i}` is not a term": its
constants `c_j`, `j > i`, are infinitely many. -/
theorem ex_4_36_fullPin_not_term (i : ℕ) : ¬ FullPinMem (TermSet.fin ℕ) (φ36 i) :=
  fun h => ex_4_36_coinfinite i h.1

/-- **Remark after Def 4.2**: "but `c_{i+1}` pins `φ_i`": no constant of the term `c_{i+1}`
is in `Uᶜ(φ_i)`, and `M ⊨ c ≤ c_{i+1}` for every `c ∈ C ∖ Uᶜ(φ_i)`. -/
theorem ex_4_36_pins (i : ℕ) :
    (∀ c ∈ ({i + 1} : Set ℕ), c ∉ (φ36 i).Uc) ∧
      ∀ c, c ∉ (φ36 i).Uc →
        (({c}, {i + 1}) : Duple ℕ) ∈ posTh (TermSet.fin ℕ) A36 := by
  refine ⟨fun c hc hcU => ?_, fun c hc => ?_⟩
  · rw [Set.mem_singleton_iff.mp hc, φ36_Uc, Set.mem_Iic] at hcU
    omega
  · rw [φ36_Uc, Set.mem_Iic] at hc
    exact (chain36_mem_posTh_single c (i + 1)).mpr (Nat.succ_le_of_lt (not_le.mp hc))

end IASExamples
