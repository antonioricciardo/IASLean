/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASExampleInfiniteChain.lean — the ascending chain `c₀ < c₁ < ⋯ < c_∞` and its atoms
(paper §2 and §4, Example 4.4).

Formalizes Ex 4.4 (`example:infinite_chain`) and the remarks that use the same chain:
Rem 2.12, the paragraph after Prop 2.13, the paragraph after Thm 2.22, and the paragraph
after Prop 4.12.

  `C = {c₀, c₁, …, c_∞}` (`sm i` is `c_i`, `q` is `c_∞`; IASExampleChain),
  `φ_i :< {c_∞} ∪ {c_j | j ≥ i}` (`phiC i`),  `A = {φ₀, φ₁, …}` (`A4`),
  `φ_∞ :< {c_∞}` (`phiInf`).

Design choices:
* `M` is the chain `ℕ∞`, with `c_i ↦ i` and `c_∞ ↦ ⊤`. Its finitely generated reading (the
  finite terms) is `PF`; its complete reading (all non-empty subsets of `C` as terms, the
  term `t` with `C(t) = {c_i | i ∈ ℕ}` having value `c_∞`) is `PM`, from
  IASExampleChain.
* `upset_classify` uses `Nat.find` for "the least `i` with `c_i ∈ Uᶜ(φ)`".
-/
module

public import InfiniteAtomizedSemilattices.IASExampleChain
public import InfiniteAtomizedSemilattices.IASPinned

/-!
# IASLean — Example 4.4: the ascending chain `c₀ < c₁ < ⋯ < c_∞`

* **Rem 2.12**: `isLUB_sm_PF`, `phiInf_lower`, `phiInf_mem_Omega_PF`.
* **After Prop 2.13** and **Ex 4.4**: `A4_atomizes_PF`, `insert_phiInf_atomizes_PF`,
  `top_duple_pos_PM`, `A4_atomizes_PM`, `insert_phiInf_different`,
  `not_atomizes_PM_insert_phiInf`, `phiInf_not_reducible_A4`.
* **After Thm 2.22**: `phiInf_not_mem_Omega_PM`.
* **After Prop 4.12**: `phiInf_mem_WRM`, `phiInf_mem_NRM`, `Omega_PF`, `NR_PF_eq_Omega`,
  `phiC_succ_unique_discriminator`, `phiC_succ_mem_NWRM`, `phiC_zero`,
  `phiC_zero_mem_NWRM`, `A4_eq_NWRM`, `A4_least`, `NR_PF_not_subset_A4`.
-/

@[expose] public section

namespace IASExamples

namespace InfiniteChain

open Chain

/-! ## The finitely generated reading `PF` -/

/-- The value of a finite term: the supremum in `ℕ∞` of the values of its constants. -/
noncomputable def nuFin (t : Free (TermSet.fin Const)) : ℕ∞ :=
  sSup (γ '' t.constants)

/-- The value of the term `c` is the value of the constant `c`. -/
theorem nuFin_const (c : Const) :
    nuFin (Free.const (TermSet.fin Const) c) = γ c := by
  unfold nuFin
  rw [Free.constants_const, Set.image_singleton, sSup_singleton]

/-- The value of a finite term is the least upper bound of the values of its constants. -/
theorem nuFin_isLUB (t : Free (TermSet.fin Const)) :
    IsLUB ((fun c => nuFin (Free.const (TermSet.fin Const) c)) '' t.constants)
      (nuFin t) := by
  have himg :
      (fun c => nuFin (Free.const (TermSet.fin Const) c)) '' t.constants
        = γ '' t.constants := by
    apply Set.image_congr
    intro c _
    exact nuFin_const c
  rw [himg]
  unfold nuFin
  exact isLUB_sSup _

/-- Every element of `M` is the value of a constant. -/
theorem nuFin_surjective : Function.Surjective nuFin := by
  intro x
  induction x using WithTop.recTopCoe with
  | top => exact ⟨Free.const (TermSet.fin Const) q, by rw [nuFin_const]; rfl⟩
  | coe n => exact ⟨Free.const (TermSet.fin Const) (sm n), by rw [nuFin_const]; rfl⟩

/-- **Ex 4.4**: the chain with the finite terms, "if the model is finitely generated". -/
noncomputable def PF : Presentation Const ℕ∞ where
  T := TermSet.fin Const
  nu := nuFin
  nu_isLUB := nuFin_isLUB
  nu_surjective := nuFin_surjective

@[simp] theorem PF_constM (c : Const) : PF.constM c = γ c := nuFin_const c

theorem nuFin_mk (c : Const) (h : (TermSet.fin Const).mem {c}) :
    nuFin ⟨{c}, h⟩ = γ c :=
  nuFin_const c

/-! ## The atoms `φ_∞` and `φ_i` -/

/-- **Ex 4.4**: the atom `φ_∞`, "whose upper constant segment is `Uᶜ(φ_∞) = {c_∞}`". -/
def phiInf : Atom Const := Atom.single q

/-- `Uᶜ(φ_i) = {c_∞} ∪ {c_j | j ≥ i}`, as the set of constants of value at least `i`. -/
def Kc (i : ℕ) : Set Const := {c : Const | (i : ℕ∞) ≤ γ c}

theorem q_mem_Kc (i : ℕ) : q ∈ Kc i := by
  show (i : ℕ∞) ≤ γ q
  rw [γ_q]
  exact le_top

theorem sm_mem_Kc_iff (i j : ℕ) : sm j ∈ Kc i ↔ i ≤ j := by
  show (i : ℕ∞) ≤ γ (sm j) ↔ i ≤ j
  rw [γ_sm]
  exact ENat.natCast_le_natCast

theorem sm_mem_Kc_self (i : ℕ) : sm i ∈ Kc i := (sm_mem_Kc_iff i i).mpr le_rfl

/-- **Ex 4.4**: the atom `φ_i :< {c_∞} ∪ {c_j | j ≥ i}`. -/
def phiC (i : ℕ) : Atom Const := Atom.ofUc (Kc i) ⟨q, q_mem_Kc i⟩

@[simp] theorem phiC_Uc (i : ℕ) : (phiC i).Uc = Kc i := rfl

/-- **Ex 4.4**: the set of atoms `A = {φ₀, φ₁, …}`. -/
def A4 : Set (Atom Const) := Set.range phiC

/-- In `ℕ∞`, `i + 1 ≤ x` if and only if `x ≰ i`. -/
theorem coe_succ_le_iff (i : ℕ) (x : ℕ∞) :
    ((i + 1 : ℕ) : ℕ∞) ≤ x ↔ ¬ x ≤ (i : ℕ∞) := by
  induction x using WithTop.recTopCoe with
  | top => exact ⟨fun _ => not_le.mpr (ENat.natCast_lt_top i), fun _ => le_top⟩
  | coe m =>
      show ((i + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) ↔ ¬ (m : ℕ∞) ≤ (i : ℕ∞)
      rw [ENat.natCast_le_natCast, ENat.natCast_le_natCast]
      omega

/-- `φ₀ = ⊖_C`. -/
theorem phiC_zero : phiC 0 = Atom.zero Const := by
  apply Atom.ext
  rw [phiC_Uc, Atom.zero_Uc]
  apply Set.eq_univ_of_forall
  intro c
  show ((0 : ℕ) : ℕ∞) ≤ γ c
  rw [Nat.cast_zero]
  exact zero_le

/-- `φ_{i+1}` is the atom with upper constant segment `{c | c ≰ c_i}`, in the finitely
generated reading. -/
theorem phiC_succ_eq_pinAtom_PF (i : ℕ) :
    phiC (i + 1) = PF.pinAtom (i : ℕ∞) ⟨q, by
      rw [PF_constM, γ_q]
      exact not_le.mpr (ENat.natCast_lt_top i)⟩ := by
  apply Atom.ext
  rw [phiC_Uc, Presentation.pinAtom_Uc]
  ext c
  show ((i + 1 : ℕ) : ℕ∞) ≤ γ c ↔ ¬ PF.constM c ≤ (i : ℕ∞)
  rw [PF_constM]
  exact coe_succ_le_iff i (γ c)

/-- The same in the complete reading. -/
theorem phiC_succ_eq_pinAtom_PM (i : ℕ) :
    phiC (i + 1) = PM.pinAtom (i : ℕ∞) ⟨q, by
      rw [PM_constM, γ_q]
      exact not_le.mpr (ENat.natCast_lt_top i)⟩ := by
  apply Atom.ext
  rw [phiC_Uc, Presentation.pinAtom_Uc]
  ext c
  show ((i + 1 : ℕ) : ℕ∞) ≤ γ c ↔ ¬ PM.constM c ≤ (i : ℕ∞)
  rw [PM_constM]
  exact coe_succ_le_iff i (γ c)

/-! ## Rem 2.12 -/

/-- **Rem 2.12**: "with `T` the finite subsets of `C`, the join of the constants `c_i` is
`c_∞`". -/
theorem isLUB_sm_PF : IsLUB (Set.range fun i : ℕ => PF.constM (sm i)) (PF.constM q) := by
  constructor
  · rintro x ⟨i, rfl⟩
    show PF.constM (sm i) ≤ PF.constM q
    rw [PF_constM, PF_constM, γ_q]
    exact le_top
  · intro b hb
    rw [PF_constM, γ_q]
    have hsub : sSup (γ '' Set.range sm) ≤ b := by
      refine sSup_le ?_
      rintro x ⟨c, ⟨i, rfl⟩, rfl⟩
      have h : PF.constM (sm i) ≤ b := hb ⟨i, rfl⟩
      rwa [PF_constM] at h
    have hinf : (γ '' Set.range sm).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℕ∞))
        (fun n m h => ENat.natCast_inj.mp h)
        (fun n => ⟨sm n, ⟨n, rfl⟩, rfl⟩)
    rw [ENat.sSup_eq_top_of_infinite hinf] at hsub
    exact hsub

/-- **Rem 2.12**: "yet the atom `φ_∞ :< {c_∞}` is lower than `c_∞` and lower than no
`c_i`". -/
theorem phiInf_lower : q ∈ phiInf.Uc ∧ ∀ i, sm i ∉ phiInf.Uc :=
  ⟨rfl, fun i h => by
    have h' : sm i = q := h
    cases h'⟩

/-! ## The atoms compatible with the finitely generated reading -/

/-- A non-empty set of constants closed upwards is `{c_∞}` or some `Uᶜ(φ_i)`: "a compatible
atom lower than `c_i` is lower than every constant above `c_i`". -/
theorem upset_classify (K : Set Const) (hne : K.Nonempty)
    (hup : ∀ c c' : Const, γ c ≤ γ c' → c ∈ K → c' ∈ K) :
    K = {q} ∨ ∃ i : ℕ, K = Kc i := by
  classical
  by_cases hex : ∃ j : ℕ, sm j ∈ K
  · right
    obtain ⟨i, hi, hmin⟩ : ∃ i : ℕ, sm i ∈ K ∧ ∀ j, sm j ∈ K → i ≤ j :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min' hex hj⟩
    refine ⟨i, ?_⟩
    ext c
    constructor
    · intro hc
      cases c with
      | inl j =>
          show (i : ℕ∞) ≤ γ (sm j)
          rw [γ_sm]
          exact ENat.natCast_le_natCast.mpr (hmin j hc)
      | inr u =>
          show (i : ℕ∞) ≤ γ (Sum.inr u)
          exact le_top
    · intro hc
      cases c with
      | inl j =>
          have hc' : (i : ℕ∞) ≤ γ (sm j) := hc
          rw [γ_sm] at hc'
          exact hup (sm i) (sm j) (γ_sm_le_sm (ENat.natCast_le_natCast.mp hc')) hi
      | inr u =>
          exact hup (sm i) (Sum.inr u) (γ_sm_le_q i) hi
  · left
    ext c
    constructor
    · intro hc
      cases c with
      | inl j => exact absurd ⟨j, hc⟩ hex
      | inr u => exact rfl
    · intro hc
      obtain ⟨c₀, hc₀⟩ := hne
      cases c₀ with
      | inl j => exact absurd ⟨j, hc₀⟩ hex
      | inr u =>
          have hcq : c = q := hc
          rw [hcq]
          exact hc₀

/-- The upper constant segment of an atom compatible with the finitely generated reading is
closed upwards. -/
theorem mem_Uc_of_compatible_PF {φ : Atom Const} (hφ : Compatible PF.posTh φ)
    {c c' : Const} (hle : γ c ≤ γ c') (hc : c ∈ φ.Uc) : c' ∈ φ.Uc := by
  have hpos : (({c}, {c'}) : Duple Const) ∈ PF.posTh := by
    refine ⟨(TermSet.fin Const).singleton_mem c, (TermSet.fin Const).singleton_mem c', ?_⟩
    show nuFin ⟨{c}, (TermSet.fin Const).singleton_mem c⟩ ≤
      nuFin ⟨{c'}, (TermSet.fin Const).singleton_mem c'⟩
    rw [nuFin_mk c _, nuFin_mk c' _]
    exact hle
  have hfire := hφ _ hpos ((Atom.loSet_iff_exists φ {c}).mpr ⟨c, rfl, hc⟩)
  obtain ⟨d, hd, hdU⟩ := (Atom.loSet_iff_exists φ {c'}).mp hfire
  rw [Set.mem_singleton_iff] at hd
  exact hd ▸ hdU

/-- Every atom compatible with the finitely generated reading is `φ_∞` or some `φ_i`. -/
theorem Omega_PF_subset : PF.Omega ⊆ insert phiInf A4 := by
  intro φ hφ
  have hcomp : Compatible PF.posTh φ := hφ
  rcases upset_classify φ.Uc φ.Uc_nonempty
      (fun c c' hle hc => mem_Uc_of_compatible_PF hcomp hle hc) with hK | ⟨i, hK⟩
  · exact Or.inl (Atom.ext (by rw [hK]; rfl))
  · exact Or.inr ⟨i, Atom.ext (by rw [phiC_Uc, hK])⟩

/-- `φ_∞` is compatible with the finitely generated reading: a finite term without `c_∞` has
a value below `c_∞`. (Rem 2.12: "consequently, which sets of atoms atomize `M` depends on
the choice of `T`".) -/
theorem phiInf_mem_Omega_PF : phiInf ∈ PF.Omega := by
  intro r hr hlo
  obtain ⟨h1, h2, hle⟩ := hr
  obtain ⟨c, hcr, hcU⟩ := hlo
  have hcq : c = q := hcU
  have h3 : γ c ≤ nuFin ⟨r.1, h1⟩ := le_sSup ⟨c, hcr, rfl⟩
  rw [hcq, γ_q] at h3
  have htop : (⊤ : ℕ∞) ≤ sSup (γ '' r.2) := h3.trans hle
  have hfin : (γ '' r.2).Finite := h2.1.image γ
  have hne : (γ '' r.2).Nonempty := h2.2.image γ
  have hmem : sSup (γ '' r.2) ∈ γ '' r.2 := hne.csSup_mem hfin
  rw [top_le_iff] at htop
  rw [htop] at hmem
  obtain ⟨d, hd, hdγ⟩ := hmem
  refine ⟨d, hd, ?_⟩
  cases d with
  | inl j => exact absurd hdγ (ENat.natCast_ne_top j)
  | inr u => exact rfl

/-- Every `φ_i` is compatible with the finitely generated reading. -/
theorem phiC_mem_Omega_PF (i : ℕ) : phiC i ∈ PF.Omega := by
  cases i with
  | zero =>
      rw [phiC_zero]
      exact PF.zero_mem_Omega
  | succ i =>
      rw [phiC_succ_eq_pinAtom_PF]
      exact PF.pinAtom_mem_Omega _ _

/-- **After Prop 4.12**: "moreover, `Ω(M) = A ∪ {φ_∞}`, since a compatible atom lower than
`c_i` is lower than every constant above `c_i`". -/
theorem Omega_PF : PF.Omega = insert phiInf A4 := by
  apply Set.Subset.antisymm Omega_PF_subset
  rintro φ (rfl | ⟨i, rfl⟩)
  · exact phiInf_mem_Omega_PF
  · exact phiC_mem_Omega_PF i

/-- An atom `φ_c :< {c}` is a union of no other atoms. -/
private theorem single_not_reducible (c : Const) (W : Set (Atom Const)) :
    ¬ Reducible (Atom.single c) W := by
  intro h
  obtain ⟨ψ, _, _, hss, hcψ⟩ :=
    h.exists_component (show c ∈ (Atom.single c).Uc by
      rw [Atom.single_Uc]; exact Set.mem_singleton_iff.mpr rfl)
  rw [Atom.single_Uc] at hss
  obtain ⟨hsub, hne⟩ := Set.ssubset_iff_subset_ne.mp hss
  exact hne (Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hcψ))

/-- **After Prop 4.12**: "every atom of `Ω(M)` is non-redundant, since a compatible atom whose
upper constant segment is strictly contained in `Uᶜ(φ_i)` is not lower than `c_i`"; and
`φ_∞` "is the only atom whose upper constant segment is contained in `{c_∞}`". -/
theorem not_reducible_of_mem_Omega_PF (φ : Atom Const) (hφ : φ ∈ PF.Omega) :
    ¬ Reducible φ PF.Omega := by
  rw [Omega_PF] at hφ
  rcases hφ with rfl | ⟨i, rfl⟩
  · exact single_not_reducible q _
  · intro hred
    obtain ⟨ψ, hψΩ, -, hψss, hmem⟩ := hred.exists_component (sm_mem_Kc_self i)
    rw [Omega_PF] at hψΩ
    rcases hψΩ with rfl | ⟨j, rfl⟩
    · have h : sm i = q := hmem
      cases h
    · rw [phiC_Uc, phiC_Uc] at hψss
      obtain ⟨hsub, hne⟩ := Set.ssubset_iff_subset_ne.mp hψss
      have hji : j ≤ i := (sm_mem_Kc_iff j i).mp hmem
      have hij : i ≤ j := (sm_mem_Kc_iff i j).mp (hsub (sm_mem_Kc_self j))
      exact hne (by rw [le_antisymm hji hij])

/-- **After Prop 4.12**: "every atom of `Ω(M)` is non-redundant": `NR(M) = Ω(M)`. -/
theorem NR_PF_eq_Omega : PF.NRM = PF.Omega :=
  Set.Subset.antisymm (irrSet_subset PF.Omega)
    (fun φ hφ => ⟨hφ, not_reducible_of_mem_Omega_PF φ hφ⟩)

/-! ## Ex 4.4 — the finitely generated reading -/

/-- The atoms of `A` are compatible with the finitely generated reading. -/
theorem A4_subset_Omega_PF : A4 ⊆ PF.Omega := by
  rintro φ ⟨i, rfl⟩
  exact phiC_mem_Omega_PF i

/-- **Ex 4.4** · `\label{example:infinite_chain}`: "this model is atomized by the set of atoms
`A = {φ₀, φ₁, …}`", in the finitely generated reading. A negative duple `(t, s)` has a
constant `c_i` of `t` above the value of `s`, and `φ_i` discriminates it. -/
theorem A4_atomizes_PF : Atomizes PF A4 := by
  refine atomizes_iff_as3_and_cover.mpr ⟨?_, ?_⟩
  · intro t s
    constructor
    · intro hle φ hφA hlo
      have hcomp : Compatible PF.posTh φ := A4_subset_Omega_PF hφA
      exact hcomp _ ((PF.pair_mem_posTh t s).mpr hle) hlo
    · intro hord
      by_contra hnle
      rw [not_le] at hnle
      have hlt : PF.nu s < sSup (γ '' t.constants) := hnle
      obtain ⟨x, ⟨c, hct, rfl⟩, hcx⟩ := lt_sSup_iff.mp hlt
      have hne_top : PF.nu s ≠ ⊤ := ne_top_of_lt hcx
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hn' : (n : ℕ∞) = PF.nu s := hn
      have hcK : c ∈ Kc (n + 1) := by
        show ((n + 1 : ℕ) : ℕ∞) ≤ γ c
        rw [coe_succ_le_iff, hn']
        exact not_le.mpr hcx
      obtain ⟨d, hds, hdK⟩ := hord (phiC (n + 1)) ⟨n + 1, rfl⟩ ⟨c, hct, hcK⟩
      have hdK' : ((n + 1 : ℕ) : ℕ∞) ≤ γ d := hdK
      have hdle : γ d ≤ sSup (γ '' s.constants) := le_sSup ⟨d, hds, rfl⟩
      have hdle' : γ d ≤ PF.nu s := hdle
      rw [← hn'] at hdle'
      have := ENat.natCast_le_natCast.mp (hdK'.trans hdle')
      omega
  · intro c
    refine ⟨phiC 0, ⟨0, rfl⟩, ?_⟩
    show ((0 : ℕ) : ℕ∞) ≤ γ c
    rw [Nat.cast_zero]
    exact zero_le

/-- **Ex 4.4**: "adding the atom `φ_∞` … would change the model if the semilattice is
complete, but not if it is finitely generated"; **after Prop 2.13**: "the atoms `φ_n`,
together with `φ_∞`, atomize `M` with respect to" the finite terms. -/
theorem insert_phiInf_atomizes_PF : Atomizes PF (insert phiInf A4) := by
  rw [← Omega_PF]
  exact PF.atomizes_Omega

/-- `φ_∞` is not in `A`. -/
theorem phiInf_not_mem_A4 : phiInf ∉ A4 := by
  rintro ⟨i, hi⟩
  have h : sm i ∈ phiInf.Uc := by
    rw [← hi]
    exact sm_mem_Kc_self i
  have h' : sm i = q := h
  cases h'

/-- **Ex 4.4**: "notice further that this atom `φ_∞` cannot be written as a join of the
atoms in our atomization". -/
theorem phiInf_not_reducible_A4 : ¬ Reducible phiInf A4 :=
  single_not_reducible q A4

/-! ## After Prop 4.12 — redundancy and weak redundancy in the finitely generated reading -/

/-- **After Prop 4.12**: "in the finitely generated reading of Ex 4.4, `φ_∞` is weakly
redundant, since a duple `(c_∞, t)` discriminated by `φ_∞` has `t` finite and is also
discriminated by `φ_{k+1}`, where `k` is the largest index of a constant in `t`, and
`φ₀ < c_∞`". -/
theorem phiInf_mem_WRM : phiInf ∈ PF.WRM := by
  rw [Presentation.mem_WRM]
  constructor
  · intro c X hX hd
    obtain ⟨c', hc', hc'U⟩ := hd.1
    have h1 : c' = c := hc'
    have h2 : c' = q := hc'U
    have hcq : c = q := h1.symm.trans h2
    subst hcq
    have hqX : q ∉ X := fun hq => hd.2 ⟨q, hq, rfl⟩
    obtain ⟨k, hk⟩ := (hX.1.image (Sum.elim id (fun _ => 0) : Const → ℕ)).bddAbove
    refine ⟨phiC (k + 1), phiC_mem_Omega_PF (k + 1), ?_, ⟨?_, ?_⟩⟩
    · intro h
      exact phiInf_not_mem_A4 ⟨k + 1, h⟩
    · exact ⟨q, Set.mem_singleton _, q_mem_Kc (k + 1)⟩
    · rintro ⟨d, hdX, hdK⟩
      cases d with
      | inl j =>
          have hj : j ≤ k := hk ⟨Sum.inl j, hdX, rfl⟩
          have hkj : k + 1 ≤ j := (sm_mem_Kc_iff (k + 1) j).mp hdK
          omega
      | inr u => exact hqX hdX
  · intro c hc
    have hcq : c = q := hc
    refine ⟨phiC 0, phiC_mem_Omega_PF 0, ?_, ?_⟩
    · intro h
      exact phiInf_not_mem_A4 ⟨0, h⟩
    · rw [hcq]
      exact q_mem_Kc 0

/-- **After Prop 4.12**: "however, `φ_∞` is not redundant, since it is the only atom whose
upper constant segment is contained in `{c_∞}`": `φ_∞` is non-redundant with `M`. So the
converse of Prop 4.11 (1) fails without a pinning term. -/
theorem phiInf_mem_NRM : phiInf ∈ PF.NRM := by
  rw [NR_PF_eq_Omega]
  exact phiInf_mem_Omega_PF

/-- **After Prop 4.12**: "for `i ≥ 1`, `φ_i` is the only atom of `Ω(M)` discriminating
`(c_i, c_{i−1})`". -/
theorem phiC_succ_unique_discriminator (i : ℕ) (ψ : Atom Const) (hψ : ψ ∈ PF.Omega)
    (hd : Discriminates ψ ({sm (i + 1)}, {sm i})) : ψ = phiC (i + 1) := by
  rw [Omega_PF] at hψ
  rcases hψ with rfl | ⟨j, rfl⟩
  · obtain ⟨c, hc, hcU⟩ := hd.1
    have hc' : c = sm (i + 1) := hc
    have hcU' : c = q := hcU
    rw [hc'] at hcU'
    cases hcU'
  · obtain ⟨c, hc, hcK⟩ := hd.1
    have hc' : c = sm (i + 1) := hc
    rw [hc'] at hcK
    have hj1 : j ≤ i + 1 := (sm_mem_Kc_iff j (i + 1)).mp hcK
    have hj2 : ¬ j ≤ i := by
      intro hle
      exact hd.2 ⟨sm i, Set.mem_singleton _, (sm_mem_Kc_iff j i).mpr hle⟩
    have hj : j = i + 1 := by omega
    rw [hj]

/-- **After Prop 4.12**: so `φ_i`, `i ≥ 1`, is non-weakly-redundant: the first condition of
weak redundancy fails on the duple `(c_i, c_{i−1})`. -/
theorem phiC_succ_mem_NWRM (i : ℕ) : phiC (i + 1) ∈ PF.NWRM := by
  rw [Presentation.mem_NWRM]
  refine ⟨phiC_mem_Omega_PF (i + 1), fun hwr => ?_⟩
  have hd : Discriminates (phiC (i + 1)) (({sm (i + 1)}, {sm i}) : Duple Const) := by
    refine ⟨⟨sm (i + 1), Set.mem_singleton _, sm_mem_Kc_self (i + 1)⟩, ?_⟩
    rintro ⟨d, hd, hdK⟩
    have hd' : d = sm i := hd
    rw [hd'] at hdK
    have hle : i + 1 ≤ i := (sm_mem_Kc_iff (i + 1) i).mp hdK
    omega
  obtain ⟨ψ, hψ, hne, hψd⟩ :=
    hwr.1 (sm (i + 1)) {sm i} ⟨Set.finite_singleton _, Set.singleton_nonempty _⟩ hd
  exact hne (phiC_succ_unique_discriminator i ψ hψ hψd)

/-- **After Prop 4.12**: "`φ₀ = ⊖_C` is non-weakly-redundant because `c₀` is the least element
of `M`, as shown after Definition 4.7": `⊖_C` is weakly redundant with `M` if and only if
it is redundant with `M`, if and only if `M` has no least element. -/
theorem phiC_zero_mem_NWRM : phiC 0 ∈ PF.NWRM := by
  rw [phiC_zero, Presentation.mem_NWRM]
  refine ⟨PF.zero_mem_Omega, fun hwr => ?_⟩
  have hR : Atom.zero Const ∈ PF.RM :=
    PF.zero_mem_WRM_iff_mem_RM.mp (Presentation.mem_WRM.mpr hwr)
  have hNR : Atom.zero Const ∈ PF.NRM :=
    PF.zero_mem_NRM_iff_exists_least.mpr ⟨⊥, fun _ => bot_le⟩
  exact (mem_IrrSet.mp hNR).2 hR

/-- **After Prop 4.12**: "hence `A = NWR(M)`": the atoms of `A` are non-weakly-redundant,
and the only other atom of `Ω(M)`, `φ_∞`, is weakly redundant. -/
theorem A4_eq_NWRM : A4 = PF.NWRM := by
  apply Set.Subset.antisymm
  · rintro φ ⟨i, rfl⟩
    cases i with
    | zero => exact phiC_zero_mem_NWRM
    | succ i => exact phiC_succ_mem_NWRM i
  · intro φ hφ
    have hΩ : φ ∈ insert phiInf A4 := by
      rw [← Omega_PF]
      exact (Presentation.mem_NWRM.mp hφ).1
    rcases hΩ with rfl | hA
    · exact absurd (Presentation.mem_WRM.mp phiInf_mem_WRM) (Presentation.mem_NWRM.mp hφ).2
    · exact hA

/-- **After Prop 4.12**: "`A = NWR(M)` is the least atomization of `M`, Cor 4.10". -/
theorem A4_least : PF.IsLeastAtomization A4 :=
  ⟨A4_atomizes_PF, fun B hB => by
    rw [A4_eq_NWRM]
    exact Presentation.cor_4_10_subset hB⟩

/-- **After Prop 4.12**: the least atomization `A` "omits the non-redundant atom `φ_∞`". -/
theorem NR_PF_not_subset_A4 : ¬ PF.NRM ⊆ A4 := by
  intro h
  apply phiInf_not_mem_A4
  apply h
  rw [NR_PF_eq_Omega]
  exact phiInf_mem_Omega_PF

/-! ## The complete reading `PM` -/

/-- The duple `(c_∞, t)`, for the term `t` with `C(t) = {c_i | i ∈ ℕ}`. -/
def topDuple : Duple Const := ({q}, Set.range sm)

/-- **Ex 4.4**: "if the model is complete, this atomization is not able to discriminate
between `c_∞` and any infinite join of the remaining constants": `(c_∞, t)` is positive in
the complete reading, where `ν_M(t) = c_∞`. -/
theorem top_duple_pos_PM : topDuple ∈ PM.posTh := by
  refine ⟨⟨q, rfl⟩, ⟨sm 0, 0, rfl⟩, ?_⟩
  show nuM ⟨{q}, ⟨q, rfl⟩⟩ ≤ nuM ⟨Set.range sm, ⟨sm 0, 0, rfl⟩⟩
  rw [nuM_mk q ⟨q, rfl⟩]
  show γ q ≤ sSup (γ '' Set.range sm)
  rw [γ_q]
  have hinf : (γ '' Set.range sm).Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℕ∞))
      (fun n m h => ENat.natCast_inj.mp h)
      (fun n => ⟨sm n, ⟨n, rfl⟩, rfl⟩)
  exact le_of_eq (ENat.sSup_eq_top_of_infinite hinf).symm

/-- **After Thm 2.22**: "the atom `φ_∞ :< {c_∞}` … is not compatible with `M`, since
`ν_M(t) = c_∞` for `C(t) = {c_i | i ∈ ℕ}`": it discriminates the positive duple `(c_∞, t)`. -/
theorem phiInf_not_mem_Omega_PM : phiInf ∉ PM.Omega := by
  intro hφ
  have hcomp : Compatible PM.posTh phiInf := hφ
  have hfire := hcomp topDuple top_duple_pos_PM
    (⟨q, Set.mem_singleton q, Set.mem_singleton q⟩ : phiInf.loSet topDuple.1)
  obtain ⟨c, hc, hcU⟩ := hfire
  have hc' : ∃ j, sm j = c := hc
  have hcq : c = q := hcU
  obtain ⟨j, hj⟩ := hc'
  rw [hcq] at hj
  cases hj

/-- The upper constant segment of an atom compatible with the complete reading is closed
upwards. -/
theorem mem_Uc_of_compatible_PM {φ : Atom Const} (hφ : Compatible PM.posTh φ)
    {c c' : Const} (hle : γ c ≤ γ c') (hc : c ∈ φ.Uc) : c' ∈ φ.Uc := by
  have hpos : (({c}, {c'}) : Duple Const) ∈ PM.posTh := by
    refine ⟨⟨c, rfl⟩, ⟨c', rfl⟩, ?_⟩
    show nuM ⟨{c}, ⟨c, rfl⟩⟩ ≤ nuM ⟨{c'}, ⟨c', rfl⟩⟩
    rw [nuM_mk c ⟨c, rfl⟩, nuM_mk c' ⟨c', rfl⟩]
    exact hle
  have hfire := hφ _ hpos ((Atom.loSet_iff_exists φ {c}).mpr ⟨c, rfl, hc⟩)
  obtain ⟨d, hd, hdU⟩ := (Atom.loSet_iff_exists φ {c'}).mp hfire
  rw [Set.mem_singleton_iff] at hd
  exact hd ▸ hdU

/-- Every `φ_i` is compatible with the complete reading. -/
theorem A4_subset_Omega_PM : A4 ⊆ PM.Omega := by
  rintro φ ⟨i, rfl⟩
  cases i with
  | zero =>
      rw [phiC_zero]
      exact PM.zero_mem_Omega
  | succ i =>
      rw [phiC_succ_eq_pinAtom_PM]
      exact PM.pinAtom_mem_Omega _ _

/-- The atoms compatible with the complete reading are the `φ_i`. -/
theorem Omega_PM_eq : PM.Omega = A4 := by
  refine Set.Subset.antisymm ?_ A4_subset_Omega_PM
  intro φ hφ
  have hcomp : Compatible PM.posTh φ := hφ
  rcases upset_classify φ.Uc φ.Uc_nonempty
      (fun c c' hle hc => mem_Uc_of_compatible_PM hcomp hle hc) with hK | ⟨i, hK⟩
  · exfalso
    apply phiInf_not_mem_Omega_PM
    have hEq : φ = phiInf := Atom.ext (by rw [hK]; rfl)
    rw [← hEq]
    exact hφ
  · exact ⟨i, Atom.ext (by rw [phiC_Uc, hK])⟩

/-- **Ex 4.4**: `A` atomizes the complete reading, the one in which `ν_M(t) = c_∞`: "if the
model is complete, this atomization is not able to discriminate between `c_∞` and any
infinite join of the remaining constants". -/
theorem A4_atomizes_PM : Atomizes PM A4 := by
  rw [← Omega_PM_eq]
  exact PM.atomizes_Omega

/-- **Ex 4.4**: "adding the atom `φ_∞` … would change the model if the semilattice is
complete": with `φ_∞`, the duple `(c_∞, t)` becomes negative. -/
theorem insert_phiInf_different :
    topDuple ∉ posTh (TermSet.all Const) (insert phiInf A4) := by
  intro hpos
  have hfire := hpos.2 phiInf (Set.mem_insert _ _)
    (⟨q, Set.mem_singleton q, Set.mem_singleton q⟩ : phiInf.loSet topDuple.1)
  obtain ⟨c, hc, hcU⟩ := hfire
  have hc' : ∃ j, sm j = c := hc
  have hcq : c = q := hcU
  obtain ⟨j, hj⟩ := hc'
  rw [hcq] at hj
  cases hj

/-- **After Prop 2.13**: the atoms `φ_n` together with `φ_∞` do not atomize `M` with respect
to all non-empty subsets of `C`: "for the term `t` with `C(t) = {c_i | i ∈ ℕ}` we have
`φ_∞ < c_∞ = ν_M(t)`, while `φ_∞` is lower than no constant in `C(t)`". -/
theorem not_atomizes_PM_insert_phiInf : ¬ Atomizes PM (insert phiInf A4) :=
  fun h => phiInf_not_mem_Omega_PM (h.subset_Omega (Set.mem_insert _ _))

end InfiniteChain

end IASExamples
