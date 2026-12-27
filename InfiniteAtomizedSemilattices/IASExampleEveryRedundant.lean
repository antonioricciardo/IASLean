/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASExampleEveryRedundant.lean — Example 4.13 (paper §4).

Formalizes Ex 4.13 (`example:every_atom_redundant`), the remark after Prop 4.5 that uses
it, and the remark after Prop 4.29 on its limit atoms.

  `C = ℕ` (the constant `c_k` is `k`),
  `φ_{ij} :< {c_k | k ≡ j (mod 2^i)}`, `i ∈ ℕ`, `0 ≤ j < 2^i`,   `A = {φ_{ij}}`.

Design choices:
* The finitely generated `M` of the example is `F_C(∅)`, presented by
  `Pfree (TermSet.fin ℕ)`; the claims on it are stated for that presentation, and their
  carrier-free forms, on `(TermSet.fin ℕ, A)`, are kept where a proof uses them.
* The complete semilattice spawned by `A` is `Mc13 := spawned (TermSet.all ℕ) A13`
  (Prop 2.21).
-/
module

public import InfiniteAtomizedSemilattices.IASClassification

/-!
# IASLean §4 — Example 4.13: an atomization made of redundant atoms

* `ex_4_13_atomizes_freest`, `ex_4_13_atomizes` — `A` atomizes `F_C(∅)`.
* `ex_4_13_redundant`, `ex_4_13_weaklyRedundant` — every atom of `A` is redundant, and thus
  weakly redundant.
* `ex_4_13_NWR_empty`, `ex_4_13_no_least_atomization` — `NWR(F_C(∅)) = ∅`, so `F_C(∅)` has
  no least atomization.
* `ex_4_13_nr_atomizes` — `F_C(∅)` is atomized by `NR(F_C(∅))`.
* `Mc13`, `ex_4_13_duple_pos_Mc`, `ex_4_13_Mc_ne_freest`, `ex_4_13_NWR_Mc_empty`,
  `ex_4_13_NR_Mc_empty`, `ex_4_13_every_compatible_redundant_Mc` — the complete semilattice
  spawned by `A`.
* `eta13`, `ex_4_13_eta_rM`, `ex_4_13_eta_not_reducible_A`, `ex_4_13_prop_4_5_fails` — the
  remark after Prop 4.5.
* `chain13`, `ex_4_13_single_weaklyRedundant` — the remark after Prop 4.29.
-/

@[expose] public section

namespace IASExamples

/-! ## Arithmetic and the atoms `φ_{ij}` -/

/-- `n < 2ⁿ`. -/
private theorem two_pow_gt (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
      omega

/-- An atom `ψ_c :< {c}` is a union of no other atoms: a component would have an empty upper
constant segment. -/
private theorem single_not_reducible {C : Type _} (c : C) (W : Set (Atom C)) :
    ¬ Reducible (Atom.single c) W := by
  intro h
  obtain ⟨ψ, _, _, hss, hcψ⟩ :=
    h.exists_component (show c ∈ (Atom.single c).Uc by
      rw [Atom.single_Uc]; exact Set.mem_singleton_iff.mpr rfl)
  rw [Atom.single_Uc] at hss
  obtain ⟨hsub, hne⟩ := Set.ssubset_iff_subset_ne.mp hss
  exact hne (Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hcψ))

/-- The atom `φ_{ij} :< {c_k | k ≡ j (mod 2^i)}`, for `j < 2^i`. -/
def resAtom (i j : ℕ) (hj : j < 2 ^ i) : Atom ℕ :=
  Atom.ofUc {k : ℕ | k % 2 ^ i = j} ⟨j, Nat.mod_eq_of_lt hj⟩

@[simp] theorem resAtom_Uc (i j : ℕ) (hj : j < 2 ^ i) :
    (resAtom i j hj).Uc = {k : ℕ | k % 2 ^ i = j} := rfl

/-- **Ex 4.13**: the set of atoms `A = {φ_{ij}}`. -/
def A13 : Set (Atom ℕ) :=
  {φ : Atom ℕ | ∃ i j : ℕ, j < 2 ^ i ∧ φ.Uc = {k : ℕ | k % 2 ^ i = j}}

theorem resAtom_mem_A13 (i j : ℕ) (hj : j < 2 ^ i) : resAtom i j hj ∈ A13 :=
  ⟨i, j, hj, resAtom_Uc i j hj⟩

/-- The residue class of `j` modulo `2^i` is the union of the classes of `j` and of `j + 2^i`
modulo `2^(i+1)`. -/
theorem res_split (i j : ℕ) (hj : j < 2 ^ i) :
    {k : ℕ | k % 2 ^ i = j} =
      {k : ℕ | k % 2 ^ (i + 1) = j} ∪ {k : ℕ | k % 2 ^ (i + 1) = j + 2 ^ i} := by
  have hdvd : (2 : ℕ) ^ i ∣ 2 ^ (i + 1) := pow_dvd_pow 2 (Nat.le_succ i)
  have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ, Nat.mul_two]
  have h2 : (0 : ℕ) < 2 := by decide
  have hpos : 0 < 2 ^ (i + 1) := pow_pos h2 (i + 1)
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro hk
    -- reduce mod 2^{i+1} first: (k % 2^{i+1}) % 2ⁱ = k % 2ⁱ = j
    have hmm : k % 2 ^ (i + 1) % 2 ^ i = j := by
      rw [Nat.mod_mod_of_dvd k hdvd]; exact hk
    have hrlt : k % 2 ^ (i + 1) < 2 ^ i + 2 ^ i := by rw [← hp]; exact Nat.mod_lt k hpos
    rcases lt_or_ge (k % 2 ^ (i + 1)) (2 ^ i) with hlt | hge
    · left; rw [Nat.mod_eq_of_lt hlt] at hmm; exact hmm
    · right
      have hsub : k % 2 ^ (i + 1) - 2 ^ i < 2 ^ i := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub] at hmm
      omega
  · intro hk
    rcases hk with h | h
    · rw [← Nat.mod_mod_of_dvd k hdvd, h, Nat.mod_eq_of_lt hj]
    · rw [← Nat.mod_mod_of_dvd k hdvd, h, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-! ## `A` atomizes `F_C(∅)` -/

/-- **Ex 4.13** · `\label{example:every_atom_redundant}`. "If we consider `M` a finitely
generated model over `C` with this atomization, it is the freest model", carrier-free: `A`
has the positive theory of the atoms `ψ_c :< {c}` (Prop 2.18). Paper proof: for a finitely
generated duple `r` with `c_j ∈ C(r_L) ∖ C(r_R)`, take `i` with `j < 2^i` and `2^i` above
every index of `C(r_R)`; then `φ_{ij}` discriminates `r`. -/
theorem ex_4_13_atomizes_freest :
    posTh (TermSet.fin ℕ) A13 = posTh (TermSet.fin ℕ) (singletonAtoms ℕ) := by
  apply Set.Subset.antisymm
  · -- posTh A17 ⊆ posTh singletonAtoms  (discriminator direction)
    intro r hr
    refine ⟨hr.1, (atOrder_singletonAtoms_iff r.1 r.2).mpr ?_⟩
    intro c hc
    by_contra hcr
    -- pick i with 2ⁱ above c and above every index in the finite r.2
    obtain ⟨i, hci, hyi⟩ : ∃ i : ℕ, c < 2 ^ i ∧ ∀ y ∈ r.2, y < 2 ^ i := by
      have hfin : r.2.Finite := hr.1.2.1
      refine ⟨hfin.toFinset.sup id ⊔ c, ?_, ?_⟩
      · exact lt_of_le_of_lt le_sup_right (two_pow_gt _)
      · intro y hy
        refine lt_of_le_of_lt (le_trans ?_ le_sup_left) (two_pow_gt _)
        exact Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hy)
    -- φ_{i,c} fires on r.1 (via c) but not on r.2
    have hfireX : (resAtom i c hci).loSet r.1 :=
      (Atom.loSet_iff_exists _ _).mpr
        ⟨c, hc, by rw [resAtom_Uc, Set.mem_ofPred_eq]; exact Nat.mod_eq_of_lt hci⟩
    obtain ⟨y, hyY, hy2⟩ :=
      (Atom.loSet_iff_exists _ _).mp (hr.2 _ (resAtom_mem_A13 i c hci) hfireX)
    rw [resAtom_Uc, Set.mem_ofPred_eq] at hy2               -- hy2 : y % 2ⁱ = c
    have hyc : y = c := by rw [← Nat.mod_eq_of_lt (hyi y hyY)]; exact hy2
    rw [hyc] at hyY
    exact hcr hyY
  · -- posTh singletonAtoms ⊆ posTh A17  (monotonicity)
    intro r hr
    exact ⟨hr.1, fun φ _ hlo =>
      Atom.loSet_mono ((atOrder_singletonAtoms_iff r.1 r.2).mp hr.2) hlo⟩

/-- `φ_{00} = ⊖_C` is in `A`. -/
theorem zero_mem_A13 : Atom.zero ℕ ∈ A13 := by
  refine ⟨0, 0, Nat.one_pos, ?_⟩
  rw [Atom.zero_Uc]
  exact (Set.eq_univ_of_forall fun k => (by rw [pow_zero, Nat.mod_one] : k % 2 ^ 0 = 0)).symm

/-- **Ex 4.13** · `\label{example:every_atom_redundant}`: `A` atomizes `F_C(∅)`. -/
theorem ex_4_13_atomizes : Atomizes (Pfree (TermSet.fin ℕ)) A13 :=
  atomizes_iff_posTh_eq.mpr
    ⟨(prop_2_18 (TermSet.fin ℕ)).posTh_eq.trans ex_4_13_atomizes_freest.symm,
      spawns_of_zero_mem zero_mem_A13⟩

/-- Every atom over `C` is compatible with `F_C(∅)` (Prop 2.17). -/
theorem ex_4_13_Omega_univ : Omega (TermSet.fin ℕ) A13 = Set.univ := by
  refine Set.eq_univ_of_forall (fun φ => ?_)
  rw [mem_Omega]
  intro r hr hlo
  rw [ex_4_13_atomizes_freest] at hr
  exact Atom.loSet_mono ((atOrder_singletonAtoms_iff r.1 r.2).mp hr.2) hlo

/-! ## Every atom of `A` is redundant; `NWR(F_C(∅)) = ∅` -/

/-- **Ex 4.13**: "this atomization consists exclusively of redundant atoms, as
`φ_{ij} = φ_{i+1,j} ▽ φ_{i+1,j+2^i}`". -/
theorem ex_4_13_redundant (φ : Atom ℕ) (hφ : φ ∈ A13) :
    RedundantM (TermSet.fin ℕ) A13 φ := by
  obtain ⟨i, j, hj, hUc⟩ := hφ
  have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ, Nat.mul_two]
  have hj1 : j < 2 ^ (i + 1) := by omega
  have hj2 : j + 2 ^ i < 2 ^ (i + 1) := by omega
  -- the two components are distinct from φ (their Uᶜ differ by a stray residue)
  have haφ : resAtom (i + 1) j hj1 ≠ φ := by
    intro he
    have hjmem : (j + 2 ^ i) ∈ φ.Uc := by
      rw [hUc, Set.mem_ofPred_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [← he, resAtom_Uc, Set.mem_ofPred_eq, Nat.mod_eq_of_lt hj2] at hjmem
    omega
  have hbφ : resAtom (i + 1) (j + 2 ^ i) hj2 ≠ φ := by
    intro he
    have hjmem : j ∈ φ.Uc := by
      rw [hUc, Set.mem_ofPred_eq, Nat.mod_eq_of_lt hj]
    rw [← he, resAtom_Uc, Set.mem_ofPred_eq, Nat.mod_eq_of_lt hj1] at hjmem
    omega
  refine ⟨{resAtom (i + 1) j hj1, resAtom (i + 1) (j + 2 ^ i) hj2}, ?_, ?_⟩
  · -- {a, b} ⊆ Ω(M) \ {φ}
    intro ψ hψ
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
    rcases hψ with rfl | rfl
    · exact ⟨subset_Omega _ _ (resAtom_mem_A13 (i + 1) j hj1),
        fun h => haφ (Set.mem_singleton_iff.mp h)⟩
    · exact ⟨subset_Omega _ _ (resAtom_mem_A13 (i + 1) (j + 2 ^ i) hj2),
        fun h => hbφ (Set.mem_singleton_iff.mp h)⟩
  · -- φ.Uc = a.Uc ∪ b.Uc via the refinement identity
    rw [hUc, Set.insert_eq, Set.biUnion_union, Set.biUnion_singleton,
      Set.biUnion_singleton, resAtom_Uc, resAtom_Uc]
    exact res_split i j hj

/-- **Ex 4.13**: "(and thus weakly redundant)", by Prop 4.11 (1). -/
theorem ex_4_13_weaklyRedundant (φ : Atom ℕ) (hφ : φ ∈ A13) :
    WeaklyRedundantM (TermSet.fin ℕ) A13 φ :=
  prop_4_11_1_theory (ex_4_13_redundant φ hφ)

/-- **Ex 4.13**: "since every atomization must contain every non-weakly-redundant atom
(Cor 4.10), `NWR(F_C(∅)) = ∅`": a non-weakly-redundant atom would be in `A`, whose atoms
are weakly redundant. -/
theorem ex_4_13_NWR_empty : (Pfree (TermSet.fin ℕ)).NWRM = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro φ hφ
  have hφA : φ ∈ A13 := Presentation.cor_4_10_subset ex_4_13_atomizes hφ
  have hwr : φ ∈ (Pfree (TermSet.fin ℕ)).WRM := by
    rw [Presentation.wrM_eq ex_4_13_atomizes]
    exact ex_4_13_weaklyRedundant φ hφA
  exact (Presentation.mem_NWRM.mp hφ).2 hwr

/-- **Ex 4.13**: "so, by the same corollary, `F_C(∅)` has no least atomization": a least
atomization would be `NWR(F_C(∅)) = ∅`, which atomizes nothing. -/
theorem ex_4_13_no_least_atomization :
    ¬ ∃ A : Set (Atom ℕ), (Pfree (TermSet.fin ℕ)).IsLeastAtomization A := by
  intro h
  have hat : Atomizes (Pfree (TermSet.fin ℕ)) (Pfree (TermSet.fin ℕ)).NWRM :=
    (Presentation.cor_4_10_least _).mp h
  rw [ex_4_13_NWR_empty] at hat
  obtain ⟨φ, hφ, -⟩ := hat.as6 {0} ((TermSet.fin ℕ).singleton_mem 0)
  exact absurd hφ (Set.notMem_empty φ)

/-! ## `NR(F_C(∅))` atomizes `F_C(∅)` -/

/-- The atoms `ψ_c :< {c}` of the atomization of Prop 2.18 are non-redundant with `F_C(∅)`. -/
theorem ex_4_13_single_irredundant (c : ℕ) :
    NonRedundantM (TermSet.fin ℕ) A13 (Atom.single c) :=
  ⟨by rw [ex_4_13_Omega_univ]; exact Set.mem_univ _,
   single_not_reducible c _⟩

/-- **Ex 4.13**: "nonetheless, `F_C(∅)` is atomized by `NR(F_C(∅))`, as the atomization
provided in Prop 2.18 consists exclusively of non-redundant atoms". -/
theorem ex_4_13_nr_atomizes :
    Atomizes (Pfree (TermSet.fin ℕ)) (Pfree (TermSet.fin ℕ)).NRM := by
  refine (prop_2_18 (TermSet.fin ℕ)).of_subset_of_subset_Omega ?_ (irrSet_subset _)
  rintro φ ⟨c, rfl⟩
  rw [Presentation.nrM_eq ex_4_13_atomizes]
  exact mem_NRSetM.mpr (ex_4_13_single_irredundant c)

/-! ## The remark after Prop 4.5 -/

/-- The atoms `φ_{ij}` are redundant relative to every set of atoms containing `A`:
`φ_{ij} = φ_{i+1,j} ▽ φ_{i+1,j+2^i}`. -/
theorem reducible_of_mem_A13 {W : Set (Atom ℕ)} (hW : A13 ⊆ W) (φ : Atom ℕ)
    (hφ : φ ∈ A13) : Reducible φ W := by
  obtain ⟨i, j, hj, hUc⟩ := hφ
  have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ, Nat.mul_two]
  have hj1 : j < 2 ^ (i + 1) := by omega
  have hj2 : j + 2 ^ i < 2 ^ (i + 1) := by omega
  have haφ : resAtom (i + 1) j hj1 ≠ φ := by
    intro he
    have hjmem : (j + 2 ^ i) ∈ φ.Uc := by
      rw [hUc, Set.mem_ofPred_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rw [← he, resAtom_Uc, Set.mem_ofPred_eq, Nat.mod_eq_of_lt hj2] at hjmem
    omega
  have hbφ : resAtom (i + 1) (j + 2 ^ i) hj2 ≠ φ := by
    intro he
    have hjmem : j ∈ φ.Uc := by
      rw [hUc, Set.mem_ofPred_eq, Nat.mod_eq_of_lt hj]
    rw [← he, resAtom_Uc, Set.mem_ofPred_eq, Nat.mod_eq_of_lt hj1] at hjmem
    omega
  refine ⟨{resAtom (i + 1) j hj1, resAtom (i + 1) (j + 2 ^ i) hj2}, ?_, ?_⟩
  · intro ψ hψ
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
    rcases hψ with rfl | rfl
    · exact ⟨hW (resAtom_mem_A13 (i + 1) j hj1),
        fun h => haφ (Set.mem_singleton_iff.mp h)⟩
    · exact ⟨hW (resAtom_mem_A13 (i + 1) (j + 2 ^ i) hj2),
        fun h => hbφ (Set.mem_singleton_iff.mp h)⟩
  · rw [hUc, Set.insert_eq, Set.biUnion_union, Set.biUnion_singleton,
      Set.biUnion_singleton, resAtom_Uc, resAtom_Uc]
    exact res_split i j hj

/-- Every atom of `A` has an infinite upper constant segment. -/
theorem Uc_infinite_of_mem_A13 (φ : Atom ℕ) (hφ : φ ∈ A13) : φ.Uc.Infinite := by
  obtain ⟨i, j, hj, hUc⟩ := hφ
  rw [hUc]
  have hpos : 0 < 2 ^ i := pow_pos (by decide) i
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => j + n * 2 ^ i) ?_ ?_
  · intro n m hnm
    have h' : j + n * 2 ^ i = j + m * 2 ^ i := hnm
    exact Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel h')
  · intro n
    show (j + n * 2 ^ i) % 2 ^ i = j
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- The atom `φ :< {c₀, c₁}` of the remark after Prop 4.5. -/
def eta13 : Atom ℕ := Atom.ofUc {0, 1} ⟨0, Set.mem_insert 0 {1}⟩

@[simp] theorem eta13_Uc : eta13.Uc = {0, 1} := rfl

/-- **Remark after Prop 4.5**: "every atom over `C` is compatible with `M`, Prop 2.17, so
`φ = ψ_{c₀} ▽ ψ_{c₁}` is a union of atoms of `Ω(M)` different from `φ`". -/
theorem ex_4_13_eta_rM : RedundantM (TermSet.fin ℕ) A13 eta13 := by
  have hne0 : Atom.single 0 ≠ eta13 := by
    intro hEq
    have h1 : (1 : ℕ) ∈ (Atom.single 0).Uc := by
      rw [hEq, eta13_Uc]
      exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    rw [Atom.single_Uc] at h1
    exact absurd (Set.mem_singleton_iff.mp h1) (by decide)
  have hne1 : Atom.single 1 ≠ eta13 := by
    intro hEq
    have h0 : (0 : ℕ) ∈ (Atom.single 1).Uc := by
      rw [hEq, eta13_Uc]
      exact Set.mem_insert 0 {1}
    rw [Atom.single_Uc] at h0
    exact absurd (Set.mem_singleton_iff.mp h0) (by decide)
  refine ⟨{Atom.single 0, Atom.single 1}, ?_, ?_⟩
  · intro ψ hψ
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
    rcases hψ with rfl | rfl
    · exact ⟨by rw [ex_4_13_Omega_univ]; exact Set.mem_univ _,
        fun h => hne0 (Set.mem_singleton_iff.mp h)⟩
    · exact ⟨by rw [ex_4_13_Omega_univ]; exact Set.mem_univ _,
        fun h => hne1 (Set.mem_singleton_iff.mp h)⟩
  · rw [eta13_Uc, Set.insert_eq (Atom.single 0) {Atom.single 1}, Set.biUnion_union,
      Set.biUnion_singleton, Set.biUnion_singleton, Atom.single_Uc, Atom.single_Uc]
    exact Set.insert_eq 0 {1}

/-- **Remark after Prop 4.5**: "however, `φ` is not a union of atoms of `A`, since every atom
of `A` has an infinite upper constant segment". -/
theorem ex_4_13_eta_not_reducible_A : ¬ Reducible eta13 A13 := by
  intro h
  obtain ⟨ψ, hψA, -, hψss, -⟩ :=
    h.exists_component (show (0 : ℕ) ∈ eta13.Uc from Set.mem_insert 0 {1})
  have hfin : ψ.Uc.Finite :=
    (Set.toFinite ({0, 1} : Set ℕ)).subset (Set.ssubset_iff_subset_ne.mp hψss).1
  exact Uc_infinite_of_mem_A13 ψ hψA hfin

/-- **Remark after Prop 4.5**: the equivalence of Prop 4.5 "may fail to hold in non-complete
semilattices": for the atomization `A` of `F_C(∅)`, the unions of atoms of `A` and the
unions of atoms of `Ω(M)` differ. -/
theorem ex_4_13_prop_4_5_fails : RdcSet A13 ≠ RSetM (TermSet.fin ℕ) A13 := by
  intro hEq
  have h : eta13 ∈ RSetM (TermSet.fin ℕ) A13 := ex_4_13_eta_rM
  rw [← hEq] at h
  exact ex_4_13_eta_not_reducible_A h

/-! ## The complete semilattice spawned by `A` -/

/-- **Ex 4.13**: "the complete model `M` over `C` spawned by the same atoms" (Prop 2.21, with
all non-empty subsets of `C` as terms). -/
noncomputable def Mc13 : Presentation ℕ (Spawned (TermSet.all ℕ) A13) :=
  spawned (TermSet.all ℕ) A13

/-- `A` atomizes `M` (`⊖_C ∈ A`, Prop 2.21). -/
theorem ex_4_13_atomizes_Mc : Atomizes Mc13 A13 :=
  atomizes_spawned_of_spawns (spawns_of_zero_mem zero_mem_A13)

/-- **Ex 4.13**: "the duple `(c₀, ⊙_{i>0} c_i)` is clearly positive": an atom `φ_{i0}` lower
than `c₀` is lower than `c_{2^i}`. -/
theorem ex_4_13_duple_pos_Mc : (({0}, {i : ℕ | 0 < i}) : Duple ℕ) ∈ Mc13.posTh := by
  show (({0}, {i : ℕ | 0 < i}) : Duple ℕ) ∈ (spawned (TermSet.all ℕ) A13).posTh
  rw [spawned_posTh]
  refine ⟨⟨Set.singleton_nonempty 0, ⟨1, Nat.one_pos⟩⟩, ?_⟩
  intro φ hφ hlo
  obtain ⟨i, j, hj, hUc⟩ := hφ
  obtain ⟨c, hc0, hcφ⟩ := hlo
  have hc : c = 0 := Set.mem_singleton_iff.mp hc0
  rw [hc, hUc, Set.mem_ofPred_eq, Nat.zero_mod] at hcφ
  -- hcφ : 0 = j
  refine ⟨2 ^ i, pow_pos (show (0 : ℕ) < 2 by decide) i, ?_⟩
  rw [hUc, Set.mem_ofPred_eq, Nat.mod_self]
  exact hcφ

/-- **Ex 4.13**: "this model is not the freest complete semilattice over `C`": that duple is
negative in `F̃_C(∅)`, which the atoms `ψ_c` atomize. -/
theorem ex_4_13_Mc_ne_freest :
    Mc13.posTh ≠ (spawned (TermSet.all ℕ) (singletonAtoms ℕ)).posTh := by
  intro hEq
  have h := ex_4_13_duple_pos_Mc
  rw [hEq, spawned_posTh] at h
  have hsub : ({0} : Set ℕ) ⊆ {i : ℕ | 0 < i} := (atOrder_singletonAtoms_iff _ _).mp h.2
  have h0 : (0 : ℕ) < 0 := hsub (Set.mem_singleton 0)
  exact absurd h0 (lt_irrefl 0)

/-- Every atom of `A` is redundant with `M`. -/
theorem ex_4_13_redundant_Mc (φ : Atom ℕ) (hφ : φ ∈ A13) : φ ∈ Mc13.RM :=
  reducible_of_mem_A13 ex_4_13_atomizes_Mc.subset_Omega φ hφ

/-- **Ex 4.13**: "due to a similar reasoning, it is still the case that `NWR(M) = ∅`":
a non-weakly-redundant atom would be in `A` (Cor 4.10), whose atoms are redundant, hence
weakly redundant (Prop 4.11 (1)). -/
theorem ex_4_13_NWR_Mc_empty : Mc13.NWRM = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro φ hφ
  have hφA : φ ∈ A13 := Presentation.cor_4_10_subset ex_4_13_atomizes_Mc hφ
  exact (Presentation.mem_NWRM.mp hφ).2
    (Mc13.prop_4_11_1 (ex_4_13_redundant_Mc φ hφA))

/-- **Ex 4.13**: "given that in complete models an atom is non-weakly-redundant if and only
if it is non-redundant, `NR(M) = ∅`". -/
theorem ex_4_13_NR_Mc_empty : Mc13.NRM = ∅ := by
  rw [Presentation.nrM_eq_nwrM_of_isComplete TermSet.all_isComplete]
  exact ex_4_13_NWR_Mc_empty

/-- **Ex 4.13**: "a pathological example of a complete model in which every atom is
redundant". -/
theorem ex_4_13_every_compatible_redundant_Mc (φ : Atom ℕ) (hφ : φ ∈ Mc13.Omega) :
    Reducible φ Mc13.Omega := by
  by_contra hnot
  have hirr : φ ∈ Mc13.NRM := ⟨hφ, hnot⟩
  rw [ex_4_13_NR_Mc_empty] at hirr
  exact hirr

/-! ## The remark after Prop 4.29 -/

/-- The chain `φ_{0,c} < φ_{1,c} < φ_{2,c} < ⋯` of atoms of `A` above `c` (indices of the
second kind modulo `2^i`): "for any constant `c ∈ C`, we can gather infinite ascending
chains of atoms so that the intersection of their upper constant segments is `{c}`". -/
def chain13 (c i : ℕ) : Atom ℕ :=
  resAtom i (c % 2 ^ i) (Nat.mod_lt c (pow_pos (by decide) i))

theorem chain13_Uc (c i : ℕ) : (chain13 c i).Uc = {k : ℕ | k % 2 ^ i = c % 2 ^ i} :=
  resAtom_Uc _ _ _

theorem chain13_ascending (c : ℕ) : AscendingChain (chain13 c) := by
  intro i
  rw [chain13_Uc, chain13_Uc]
  have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ, Nat.mul_two]
  have hpos : 0 < 2 ^ i := pow_pos (by decide) i
  have hdvd : 2 ^ i ∣ 2 ^ (i + 1) := ⟨2, pow_succ 2 i⟩
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun k hk => ?_, fun hEq => ?_⟩
  · have hk' : k % 2 ^ (i + 1) = c % 2 ^ (i + 1) := hk
    show k % 2 ^ i = c % 2 ^ i
    rw [← Nat.mod_mod_of_dvd k hdvd, ← Nat.mod_mod_of_dvd c hdvd, hk']
  · have hmem : c + 2 ^ i ∈ {k : ℕ | k % 2 ^ i = c % 2 ^ i} := by
      show (c + 2 ^ i) % 2 ^ i = c % 2 ^ i
      exact Nat.add_mod_right c (2 ^ i)
    rw [← hEq] at hmem
    have h1 : (c + 2 ^ i) % 2 ^ (i + 1) = c % 2 ^ (i + 1) := hmem
    have hd : (c + 2 ^ i - c) % 2 ^ (i + 1) = 0 := Nat.sub_mod_eq_zero_of_mod_eq h1
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)] at hd
    omega

theorem chain13_iInter (c : ℕ) : ⋂ i, (chain13 c i).Uc = {c} := by
  ext k
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro h
    have hk := h (max k c)
    rw [chain13_Uc] at hk
    have hk' : k % 2 ^ max k c = c % 2 ^ max k c := hk
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (le_max_left k c) (two_pow_gt _)),
      Nat.mod_eq_of_lt (lt_of_le_of_lt (le_max_right k c) (two_pow_gt _))] at hk'
    exact hk'
  · intro hkc i
    rw [chain13_Uc, hkc]
    rfl

/-- **Remark after Prop 4.29**: "by Prop 4.29, we deduce that, in the finitely generated
case, `φ :< {c}` is an atom weakly redundant with the model". -/
theorem ex_4_13_single_weaklyRedundant (c : ℕ) :
    WeaklyRedundantM (TermSet.fin ℕ) A13 (Atom.single c) := by
  have hU : (⋂ i, (chain13 c i).Uc).Nonempty := by
    rw [chain13_iInter]
    exact Set.singleton_nonempty c
  have h := (prop_4_29_ascending TermSet.fin_isFinitary (chain13_ascending c)
    (fun i => subset_Omega _ _ (resAtom_mem_A13 _ _ _)) hU).2
  have hEq : Atom.ofUc (⋂ i, (chain13 c i).Uc) hU = Atom.single c :=
    Atom.ext (by rw [Atom.ofUc_Uc, chain13_iInter, Atom.single_Uc])
  rw [hEq] at h
  exact h

end IASExamples
