/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASExampleChain.lean — the ascending chain `c₀ < c₁ < ⋯ < c_∞` with all its terms
(paper §2 and §3).

The text uses one semilattice for its remarks about infinite terms: `M` consists of the
constants `c₀ < c₁ < ⋯ < c_∞`, with all non-empty subsets of `C` as terms, and `t` is the
term with `C(t) = {c_i | i ∈ ℕ}`, so that `ν_M(t) = c_∞`. This file is that semilattice and
the remarks on its homomorphisms and congruences; its atoms are in IASExampleInfiniteChain.

  `M = ℕ∞`,  `C = ℕ ⊕ Unit` (`sm i` is `c_i`, `q` is `c_∞`),  `γ (sm i) = i`, `γ q = ⊤`,
  `PM` presents `M` with all non-empty subsets of `C` as terms,  `t₀` is `t`.

* After Def 2.8, after Thm 2.22 and before Def 3.23: the two-element semilattice
  `{⊥ < ⊤}` over `C` (`PN`) and the map `π : M → {⊥ < ⊤}` sending every `c_i` to `⊥` and
  `c_∞` to `⊤`.
* After Cor 3.27: `R = {(c_i, c₀) | i ∈ ℕ}` and the congruences `θ_R` and `ker h_R`.

The only classical decision (`nuN`) is scoped to its declaration.
-/
module

public import Mathlib.Data.ENat.Lattice
public import InfiniteAtomizedSemilattices.IASAlignment

/-!
# IASLean — the ascending chain `c₀ < c₁ < ⋯ < c_∞` in §2 and §3

* **After Def 2.8**: `π_constM`, `π_not_interpPreserving`.
* **After Thm 2.22**: `π_surjective`, `π_map_sup`, `π_surjective_hom_not_interpPreserving`.
* **Before Def 3.23**: `collapse`, `qt0_pos_M_neg_N`.
* **After Cor 3.27**: `crossingCongruence_eq_collapse`, `not_thetaR_rel_zero_top`,
  `not_aligned`, `class_zero_no_max`, `exists_crossingCongruence_le_upTo`,
  `cor_3_27_condition_fails`, `rel_all_of_aligned`,
  `ker_hR_rel_all`, `crossing_subsingleton`, `thetaR_lt_ker`.
-/

@[expose] public section

namespace IASExamples

namespace Chain

/-! ## The chain `M`, with all non-empty subsets of `C` as terms -/

/-- The set of constants `C = {c₀, c₁, …, c_∞}`. -/
abbrev Const : Type := ℕ ⊕ Unit

/-- The constant `c_∞`. -/
def q : Const := Sum.inr ()

/-- The constant `c_i`. -/
def sm (n : ℕ) : Const := Sum.inl n

/-- The values of the constants in `M = ℕ∞`: `c_i ↦ i`, `c_∞ ↦ ⊤`. -/
def γ : Const → ℕ∞ := Sum.elim (fun n => (n : ℕ∞)) (fun _ => ⊤)

@[simp] theorem γ_sm (n : ℕ) : γ (sm n) = (n : ℕ∞) := rfl
@[simp] theorem γ_q : γ q = ⊤ := rfl

/-- The value of a term: the supremum in `ℕ∞` of the values of its constants. -/
noncomputable def nuM (t : Free (TermSet.all Const)) : ℕ∞ :=
  sSup (γ '' t.constants)

/-- The value of the term `c` is the value of the constant `c`. -/
theorem nuM_const (c : Const) :
    nuM (Free.const (TermSet.all Const) c) = γ c := by
  unfold nuM
  rw [Free.constants_const, Set.image_singleton, sSup_singleton]

/-- The value of a term is the least upper bound of the values of its constants. -/
theorem nuM_isLUB (t : Free (TermSet.all Const)) :
    IsLUB ((fun c => nuM (Free.const (TermSet.all Const) c)) '' t.constants)
      (nuM t) := by
  have himg :
      (fun c => nuM (Free.const (TermSet.all Const) c)) '' t.constants
        = γ '' t.constants := by
    apply Set.image_congr
    intro c _
    exact nuM_const c
  rw [himg]
  unfold nuM
  exact isLUB_sSup _

/-- Every element of `M` is the value of a constant. -/
theorem nuM_surjective : Function.Surjective nuM := by
  intro x
  induction x using WithTop.recTopCoe with
  | top => exact ⟨Free.const (TermSet.all Const) q, by rw [nuM_const]; rfl⟩
  | coe n => exact ⟨Free.const (TermSet.all Const) (sm n), by rw [nuM_const]; rfl⟩

/-- The chain `c₀ < c₁ < ⋯ < c_∞`, "with `M` consisting only of the constants" and "all
non-empty subsets of `C` as terms". -/
noncomputable def PM : Presentation Const ℕ∞ where
  T := TermSet.all Const
  nu := nuM
  nu_isLUB := nuM_isLUB
  nu_surjective := nuM_surjective

@[simp] theorem PM_constM (c : Const) : PM.constM c = γ c := nuM_const c

/-- The value of the term `c`. -/
theorem nuM_mk (c : Const) (h : (TermSet.all Const).mem {c}) :
    nuM ⟨{c}, h⟩ = γ c :=
  nuM_const c

/-- `c_n ≤ c_∞`. -/
theorem γ_sm_le_q (n : ℕ) : γ (sm n) ≤ γ q := by
  rw [γ_q]; exact le_top

/-- `c_n ≤ c_m` for `n ≤ m`. -/
theorem γ_sm_le_sm {n m : ℕ} (h : n ≤ m) : γ (sm n) ≤ γ (sm m) := by
  rw [γ_sm, γ_sm]
  exact ENat.natCast_le_natCast.mpr h

/-! ## The two-element semilattice `{⊥ < ⊤}` over `C` -/

/-- The values of the constants in `{⊥ < ⊤}`: `c_i ↦ ⊥`, `c_∞ ↦ ⊤`. -/
def γN (c : Const) : Bool := if q = c then true else false

@[simp] theorem γN_q : γN q = true := ite_eq_left rfl
@[simp] theorem γN_sm (n : ℕ) : γN (sm n) = false := by
  simp [γN, q, sm]

open Classical in
/-- The value of a term in `{⊥ < ⊤}`: `⊤` exactly when `c_∞` is one of its constants. -/
noncomputable def nuN (t : Free (TermSet.all Const)) : Bool :=
  if q ∈ t.constants then true else false

/-- The value of the term `c` is the value of the constant `c`. -/
theorem nuN_const (c : Const) :
    nuN (Free.const (TermSet.all Const) c) = γN c := by
  simp only [nuN, γN, Free.constants_const, Set.mem_singleton_iff]

/-- The value of a term is the least upper bound of the values of its constants. -/
theorem nuN_isLUB (t : Free (TermSet.all Const)) :
    IsLUB ((fun c => nuN (Free.const (TermSet.all Const) c)) '' t.constants)
      (nuN t) := by
  have himg :
      (fun c => nuN (Free.const (TermSet.all Const) c)) '' t.constants
        = γN '' t.constants := by
    apply Set.image_congr
    intro c _
    exact nuN_const c
  rw [himg]
  by_cases hq : q ∈ t.constants
  · have hnt : nuN t = true := by unfold nuN; exact ite_eq_left hq
    rw [hnt]
    constructor
    · intro x _; cases x <;> decide            -- x ≤ true
    · intro ub hub; exact hub ⟨q, hq, γN_q⟩     -- true = γ_N q ≤ ub
  · have hnt : nuN t = false := by unfold nuN; exact ite_eq_right hq
    rw [hnt]
    constructor
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := hx
      have hcq : q ≠ c := fun h => hq (by rw [h]; exact hc)
      have hgc : γN c = false := ite_eq_right hcq
      exact le_of_eq hgc                        -- γ_N c = false ≤ false
    · intro ub _; cases ub <;> decide           -- false ≤ ub

/-- Both elements of `{⊥ < ⊤}` are values of constants. -/
theorem nuN_surjective : Function.Surjective nuN := by
  intro b
  cases b with
  | false =>
      exact ⟨Free.const (TermSet.all Const) (sm 0),
        (nuN_const (sm 0)).trans (γN_sm 0)⟩
  | true =>
      exact ⟨Free.const (TermSet.all Const) q, (nuN_const q).trans γN_q⟩

/-- **After Def 2.8**: "`{0 < 1}` as a semilattice over `C` through the map sending every
`n ∈ ℕ` to `0` and `∞` to `1`", with all non-empty subsets of `C` as terms. Before
Def 3.23 it is the quotient `M/θ = {⊥ < ⊤}`. -/
noncomputable def PN : Presentation Const Bool where
  T := TermSet.all Const
  nu := nuN
  nu_isLUB := nuN_isLUB
  nu_surjective := nuN_surjective

@[simp] theorem PN_constM (c : Const) : PN.constM c = γN c := nuN_const c

/-! ## The term `t` and the duple `(c_∞, t)` -/

/-- The term `t` with `C(t) = {c_i | i ∈ ℕ}`. -/
def t₀ : Free (TermSet.all Const) :=
  ⟨Set.range sm, ⟨sm 0, Set.mem_range_self 0⟩⟩

/-- `ν_M(t) = c_∞`: the supremum of the `c_i` in `M`. -/
theorem nuM_t0 : nuM t₀ = ⊤ := by
  unfold nuM
  rw [← top_le_iff, ← ENat.iSup_natCast]
  exact iSup_le fun n => le_sSup ⟨sm n, Set.mem_range_self n, γ_sm n⟩

/-- **Before Def 3.23**: in `{⊥ < ⊤}`, "the classes of the `c_i` have join `⊥`". -/
theorem nuN_t0 : nuN t₀ = false := by
  have hq : q ∉ t₀.constants := by
    rintro ⟨n, hn⟩
    simp [sm, q] at hn
  unfold nuN
  exact ite_eq_right hq

/-- The duple `(c_∞, t)` is positive in `M`. -/
theorem qt0_posTh_M :
    ((↑(Free.const (TermSet.all Const) q), ↑t₀) : Duple Const) ∈ PM.posTh := by
  refine (PM.pair_mem_posTh (Free.const (TermSet.all Const) q) t₀).mpr ?_
  show nuM (Free.const (TermSet.all Const) q) ≤ nuM t₀
  rw [nuM_t0]
  exact le_top

/-- The duple `(c_∞, t)` is negative in `{⊥ < ⊤}`. -/
theorem qt0_not_posTh_N :
    ((↑(Free.const (TermSet.all Const) q), ↑t₀) : Duple Const) ∉ PN.posTh := by
  refine mt (PN.pair_mem_posTh (Free.const (TermSet.all Const) q) t₀).mp ?_
  show ¬ nuN (Free.const (TermSet.all Const) q) ≤ nuN t₀
  rw [nuN_const, γN_q, nuN_t0]
  decide

/-- **Before Def 3.23**: "the duple `(c_∞, t)` is positive in `M` but negative in `M/θ`". -/
theorem qt0_pos_M_neg_N :
    ((↑(Free.const (TermSet.all Const) q), ↑t₀) : Duple Const) ∈ PM.posTh ∧
      ((↑(Free.const (TermSet.all Const) q), ↑t₀) : Duple Const) ∉ PN.posTh :=
  ⟨qt0_posTh_M, qt0_not_posTh_N⟩

/-! ## The map `π : M → {⊥ < ⊤}` -/

/-- The map sending every `c_i` to `⊥` and `c_∞` to `⊤`: the projection of `M` onto `M/θ`. -/
def π (x : ℕ∞) : Bool := decide (x = ⊤)

@[simp] theorem π_top : π ⊤ = true := by
  unfold π; rw [decide_eq_true_eq]

theorem π_ne_top {x : ℕ∞} (h : x ≠ ⊤) : π x = false := by
  unfold π; simp [h]

/-- `π` sends the value of a constant in `M` to its value in `{⊥ < ⊤}`. -/
theorem π_gamma (c : Const) : π (γ c) = γN c := by
  cases c with
  | inl n =>
      show π (γ (sm n)) = γN (sm n)      -- `Sum.inl n ≡ sm n`
      rw [γ_sm, γN_sm]
      exact π_ne_top (by simp)           -- `(↑n : ℕ∞) ≠ ⊤`
  | inr u =>
      cases u
      show π (γ q) = γN q                 -- `Sum.inr () ≡ q`
      rw [γ_q, γN_q, π_top]

/-- `π` is a homomorphism of semilattices. -/
theorem π_map_sup (x y : ℕ∞) : π (x ⊔ y) = π x ⊔ π y := by
  by_cases hx : x = ⊤
  · subst hx; rw [top_sup_eq, π_top]; cases π y <;> rfl
  · by_cases hy : y = ⊤
    · subst hy; rw [sup_top_eq, π_top]; cases π x <;> rfl
    · have hxy : x ⊔ y ≠ ⊤ := by
        rcases le_total x y with h | h
        · rw [sup_eq_right.mpr h]; exact hy
        · rw [sup_eq_left.mpr h]; exact hx
      rw [π_ne_top hxy, π_ne_top hx, π_ne_top hy]
      rfl

/-- **After Def 2.8**: "this map preserves the constants". -/
theorem π_constM (c : Const) : π (PM.constM c) = PN.constM c := by
  rw [PM_constM, PN_constM, π_gamma]

/-- **After Thm 2.22**: the map "is a surjective homomorphism" (with `π_map_sup`). -/
theorem π_surjective : Function.Surjective π := by
  intro b
  cases b with
  | true => exact ⟨⊤, π_top⟩
  | false => exact ⟨(0 : ℕ∞), π_ne_top (by simp)⟩

/-- **After Def 2.8**: "but not the interpretation of the term `t` with `C(t) = ℕ`, since
`ν(t) = ∞` is sent to `1` while `⊙_{n∈ℕ} 0 = 0`". -/
theorem π_not_interpPreserving : π (PM.nu t₀) ≠ PN.nu t₀ := by
  show π (nuM t₀) ≠ nuN t₀
  rw [nuM_t0, π_top, nuN_t0]
  decide

/-- **After Def 2.8** and **after Thm 2.22**, together: `π` is a surjective homomorphism that
preserves the constants and does not preserve the interpretation of `t`. -/
theorem π_surjective_hom_not_interpPreserving :
    Function.Surjective π ∧
      (∀ x y, π (x ⊔ y) = π x ⊔ π y) ∧
      (∀ c, π (PM.constM c) = PN.constM c) ∧
      π (PM.nu t₀) ≠ PN.nu t₀ :=
  ⟨π_surjective, π_map_sup, π_constM, π_not_interpPreserving⟩

/-! ## `R = {(c_i, c₀)}`, `θ` and `θ_R` -/

/-- **After Cor 3.27**: `R = {(c_i, c₀) | i ∈ ℕ}`. -/
def R : Set (Duple Const) := {r | ∃ n : ℕ, r = ({sm n}, {sm 0})}

theorem mem_R (n : ℕ) : (({sm n}, {sm 0}) : Duple Const) ∈ R := ⟨n, rfl⟩

/-- The duples of `R` are duples of `M`. -/
theorem R_isDupleOf : ∀ r ∈ R, IsDupleOf PM.T r := by
  rintro r ⟨n, rfl⟩
  exact ⟨⟨sm n, rfl⟩, ⟨sm 0, rfl⟩⟩

/-- The value of the term `c_n`. -/
theorem nuM_mk_sm (n : ℕ) (h : (TermSet.all Const).mem {sm n}) :
    nuM ⟨{sm n}, h⟩ = (n : ℕ∞) :=
  nuM_const (sm n)

/-- **Before Def 3.23**: "the congruence with the two classes `{c_i | i ∈ ℕ}` and `{c_∞}`":
`x θ y` if and only if `π x = π y`. -/
def collapse : SupCongruence ℕ∞ where
  r x y := π x = π y
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => Eq.symm h
      trans := fun h₁ h₂ => Eq.trans h₁ h₂ }
  sup_congr := by
    intro a b c d h₁ h₂
    have h₁' : π a = π b := h₁
    have h₂' : π c = π d := h₂
    show π (a ⊔ c) = π (b ⊔ d)
    rw [π_map_sup, π_map_sup, h₁', h₂']

theorem collapse_rel (x y : ℕ∞) : collapse.rel x y ↔ π x = π y := Iff.rfl

/-- The two classes of `θ`. -/
theorem collapse_rel_iff (x y : ℕ∞) : collapse.rel x y ↔ (x = ⊤ ↔ y = ⊤) := by
  show π x = π y ↔ (x = ⊤ ↔ y = ⊤)
  constructor
  · intro h
    constructor
    · intro hx
      by_contra hy
      rw [hx, π_top, π_ne_top hy] at h
      exact Bool.noConfusion h          -- `true = false`
    · intro hy
      by_contra hx
      rw [hy, π_top, π_ne_top hx] at h
      exact Bool.noConfusion h
  · intro h
    by_cases hx : x = ⊤
    · have hy : y = ⊤ := h.mp hx
      rw [hx, hy]
    · have hy : y ≠ ⊤ := fun hy => hx (h.mpr hy)
      rw [π_ne_top hx, π_ne_top hy]

theorem collapse_rel_of_ne_top {x y : ℕ∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    collapse.rel x y := by
  show π x = π y
  rw [π_ne_top hx, π_ne_top hy]

/-- `c₀ θ_R c_n` for every `n`: "each `Θ(c₀, c_i)` identifies the elements of `[c₀, c_i]`". -/
theorem thetaR_rel_zero (n : ℕ) : (PM.crossingCongruence R).rel 0 (n : ℕ∞) := by
  have h : (PM.crossingCongruence R).rel (nuM ⟨{sm 0}, ⟨sm 0, rfl⟩⟩)
      (nuM ⟨{sm n}, ⟨sm n, rfl⟩⟩ ⊔ nuM ⟨{sm 0}, ⟨sm 0, rfl⟩⟩) :=
    PM.principal_le_crossingCongruence (mem_R n) ⟨sm n, rfl⟩ ⟨sm 0, rfl⟩ _ _
      (SupCongruence.principal_rel _ _)
  rw [nuM_mk_sm 0 ⟨sm 0, rfl⟩, nuM_mk_sm n ⟨sm n, rfl⟩, Nat.cast_zero, sup_eq_left.mpr zero_le] at h
  exact h

/-- Any two of the `c_i` are identified by `θ_R`. -/
theorem thetaR_rel_coe (n m : ℕ) :
    (PM.crossingCongruence R).rel (n : ℕ∞) (m : ℕ∞) :=
  (PM.crossingCongruence R).rel_trans
    ((PM.crossingCongruence R).rel_symm (thetaR_rel_zero n)) (thetaR_rel_zero m)

/-- **After Cor 3.27**: "`θ_R` has the two classes `{c_i | i ∈ ℕ}` and `{c_∞}`, that is, it
is the congruence `θ` considered before Definition 3.23". -/
theorem crossingCongruence_eq_collapse : PM.crossingCongruence R = collapse := by
  apply le_antisymm
  · -- each generator Θ(0, n) sits inside the two-class congruence
    refine SupCongruence.sSup_le ?_
    rintro σ ⟨r, ⟨n, rfl⟩, h1, h2, rfl⟩
    rw [SupCongruence.principal_le_iff]
    show collapse.rel (nuM ⟨{sm 0}, h2⟩) (nuM ⟨{sm n}, h1⟩ ⊔ nuM ⟨{sm 0}, h2⟩)
    rw [nuM_mk_sm 0 h2, nuM_mk_sm n h1, Nat.cast_zero, sup_eq_left.mpr zero_le]
    exact collapse_rel_of_ne_top (by simp) (by simp)
  · -- conversely: both `⊤` (reflexivity) or both finite (`thetaR_rel_coe`)
    rw [SupCongruence.le_def]
    intro x y hxy
    rw [collapse_rel_iff] at hxy
    induction x using WithTop.recTopCoe with
    | top =>
      have hy : y = ⊤ := hxy.mp rfl
      rw [hy]
      exact (PM.crossingCongruence R).rel_refl ⊤
    | coe n =>
      induction y using WithTop.recTopCoe with
      | top => exact absurd (hxy.mpr rfl) WithTop.coe_ne_top
      | coe m => exact thetaR_rel_coe n m

/-- `θ_R` is the kernel of `π`. -/
theorem crossingCongruence_rel_iff_π (x y : ℕ∞) :
    (PM.crossingCongruence R).rel x y ↔ π x = π y := by
  rw [crossingCongruence_eq_collapse]
  exact collapse_rel x y

/-- `θ_R` identifies every constant `c_i` of `t` with `c₀`: `(c ⊙ c₀, c₀) ∈ θ_R` for every
`c ∈ C(t)`. -/
theorem thetaR_rel_const_zero :
    ∀ c ∈ t₀.constants,
      (PM.crossingCongruence R).rel (PM.nu (Free.const PM.T c) ⊔ 0) 0 := by
  rw [crossingCongruence_eq_collapse]
  rintro c ⟨n, rfl⟩
  show collapse.rel (nuM (Free.const (TermSet.all Const) (sm n)) ⊔ 0) 0
  rw [nuM_const, γ_sm, sup_eq_left.mpr zero_le]
  exact collapse_rel_of_ne_top (by simp) (by simp)

/-- `(ν_M(t) ⊙ c₀, c₀) = (c_∞, c₀) ∉ θ_R`. -/
theorem not_thetaR_rel_t0_zero : ¬ (PM.crossingCongruence R).rel (PM.nu t₀ ⊔ 0) 0 := by
  rw [crossingCongruence_eq_collapse]
  show ¬ collapse.rel (nuM t₀ ⊔ 0) 0
  rw [nuM_t0, top_sup_eq]
  intro h
  exact absurd (((collapse_rel_iff _ _).mp h).mp rfl) (by simp)

/-- **After Cor 3.27**: "thus `θ_R` is not `T`-aligned": the class of `c₀` is an upper bound
of the classes of the constants of `t`, but not of the class of `ν_M(t) = c_∞` (Def 3.23,
in the form `aligned_iff_rel`). -/
theorem not_aligned : ¬ PM.Aligned (PM.crossingCongruence R) := fun h =>
  not_thetaR_rel_t0_zero ((PM.aligned_iff_rel _).mp h t₀ 0 thetaR_rel_const_zero)

/-- The congruence identifying the elements of `[c₀, c_k]`. -/
def upTo (k : ℕ) : SupCongruence ℕ∞ where
  r x y := x = y ∨ (x ≤ (k : ℕ∞) ∧ y ≤ (k : ℕ∞))
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun e => Or.inl e.symm) (fun h => Or.inr ⟨h.2, h.1⟩)
      trans := by
        rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy', hz⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hz⟩ }
  sup_congr := by
    intro a b c d h₁ h₂
    have h₁' : a = b ∨ (a ≤ (k : ℕ∞) ∧ b ≤ (k : ℕ∞)) := h₁
    have h₂' : c = d ∨ (c ≤ (k : ℕ∞) ∧ d ≤ (k : ℕ∞)) := h₂
    show a ⊔ c = b ⊔ d ∨ (a ⊔ c ≤ (k : ℕ∞) ∧ b ⊔ d ≤ (k : ℕ∞))
    rcases h₁' with rfl | ⟨ha, hb⟩
    · rcases h₂' with rfl | ⟨hc, hd⟩
      · exact Or.inl rfl
      · rcases le_total a (k : ℕ∞) with hak | hka
        · exact Or.inr ⟨sup_le hak hc, sup_le hak hd⟩
        · left
          rw [sup_eq_left.mpr (hc.trans hka), sup_eq_left.mpr (hd.trans hka)]
    · rcases h₂' with rfl | ⟨hc, hd⟩
      · rcases le_total c (k : ℕ∞) with hck | hkc
        · exact Or.inr ⟨sup_le ha hck, sup_le hb hck⟩
        · left
          rw [sup_eq_right.mpr (ha.trans hkc), sup_eq_right.mpr (hb.trans hkc)]
      · exact Or.inr ⟨sup_le ha hc, sup_le hb hd⟩

/-- **After Cor 3.27**: "a finite `R₀ ⊆ R` identifies `c₀` with only finitely many `c_i`":
`θ_{R₀}` identifies only elements of `[c₀, c_k]`, for `k` the largest index in `R₀`. -/
theorem exists_crossingCongruence_le_upTo {R₀ : Set (Duple Const)} (hR₀ : R₀ ⊆ R)
    (hfin : R₀.Finite) : ∃ k : ℕ, PM.crossingCongruence R₀ ≤ upTo k := by
  have hinj : Function.Injective (fun n : ℕ => (({sm n}, {sm 0}) : Duple Const)) := by
    intro n m h
    have h1 : ({sm n} : Set Const) = {sm m} := congrArg Prod.fst h
    have h2 : sm n = sm m := Set.singleton_eq_singleton_iff.mp h1
    exact Sum.inl.inj h2
  obtain ⟨k, hk⟩ := (hfin.preimage hinj.injOn).bddAbove
  refine ⟨k, SupCongruence.sSup_le ?_⟩
  rintro σ ⟨r, hr, h1, h2, rfl⟩
  obtain ⟨n, rfl⟩ := hR₀ hr
  have hn : n ≤ k := hk hr
  rw [SupCongruence.principal_le_iff]
  show (upTo k).rel (nuM ⟨{sm 0}, h2⟩) (nuM ⟨{sm n}, h1⟩ ⊔ nuM ⟨{sm 0}, h2⟩)
  rw [nuM_mk_sm 0 h2, nuM_mk_sm n h1, Nat.cast_zero, sup_eq_left.mpr zero_le]
  exact Or.inr ⟨zero_le, ENat.natCast_le_natCast.mpr hn⟩

/-- **After Cor 3.27**: "the condition of Corollary 3.27 fails for `m = c₀` and `t`, since a
finite `R₀ ⊆ R` identifies `c₀` with only finitely many `c_i`": no finite `R₀ ⊆ R`
satisfies `(c ⊙ c₀, c₀) ∈ θ_{R₀}` for every `c ∈ C(t)`. -/
theorem cor_3_27_condition_fails :
    ¬ ∃ R₀ : Set (Duple Const), R₀ ⊆ R ∧ R₀.Finite ∧
      ∀ c ∈ t₀.constants,
        (PM.crossingCongruence R₀).rel (PM.nu (Free.const PM.T c) ⊔ 0) 0 := by
  rintro ⟨R₀, hR₀, hfin, hcl⟩
  obtain ⟨k, hk⟩ := exists_crossingCongruence_le_upTo hR₀ hfin
  have h := SupCongruence.le_def.mp hk _ _ (hcl (sm (k + 1)) ⟨k + 1, rfl⟩)
  have e : PM.nu (Free.const PM.T (sm (k + 1))) ⊔ 0 = ((k + 1 : ℕ) : ℕ∞) := by
    show nuM (Free.const (TermSet.all Const) (sm (k + 1))) ⊔ 0 = ((k + 1 : ℕ) : ℕ∞)
    rw [nuM_const, γ_sm, sup_eq_left.mpr zero_le]
  rw [e] at h
  have h' : ((k + 1 : ℕ) : ℕ∞) = 0 ∨ (((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) ∧ (0 : ℕ∞) ≤ (k : ℕ∞)) := h
  rcases h' with h0 | ⟨hle, -⟩
  · have h00 : k + 1 = 0 := ENat.natCast_inj.mp (h0.trans Nat.cast_zero.symm)
    omega
  · have hle' : k + 1 ≤ k := ENat.natCast_le_natCast.mp hle
    omega

/-- **After Cor 3.27**: "its first class has no greatest element". -/
theorem class_zero_no_max :
    ¬ ∃ m : ℕ∞, (PM.crossingCongruence R).rel m 0 ∧
      ∀ z, (PM.crossingCongruence R).rel z 0 → z ≤ m := by
  rw [crossingCongruence_eq_collapse]
  rintro ⟨m, hm, hmax⟩
  rw [collapse_rel_iff] at hm
  have hm' : m ≠ ⊤ := fun h => absurd (hm.mp h) (by simp)
  obtain ⟨k, rfl⟩ := WithTop.ne_top_iff_exists.mp hm'
  have hk : collapse.rel (WithTop.some (k + 1)) 0 :=
    collapse_rel_of_ne_top WithTop.coe_ne_top (by simp)
  have hle := hmax _ hk
  exact absurd (WithTop.coe_le_coe.mp hle) (by omega)

/-- **After Cor 3.27**: `θ_R` has two classes: it does not identify `c₀` and `c_∞`. -/
theorem not_thetaR_rel_zero_top : ¬ (PM.crossingCongruence R).rel 0 ⊤ := by
  rw [crossingCongruence_rel_iff_π, π_top, π_ne_top (by simp)]
  decide

/-! ## `ker h_R = M × M` -/

/-- **After Cor 3.27**: "on the other hand, a `T`-aligned congruence identifying `c₀` with
every `c_i` also identifies `c₀` with `ν_M(t) = c_∞`", hence any two elements of `M`. -/
theorem rel_all_of_aligned {θ : SupCongruence ℕ∞} (hal : PM.Aligned θ)
    (hle : PM.crossingCongruence R ≤ θ) (x y : ℕ∞) : θ.rel x y := by
  have htop : θ.rel ⊤ 0 := by
    have h := (PM.aligned_iff_rel θ).mp hal t₀ 0
      (fun c hc => SupCongruence.le_def.mp hle _ _ (thetaR_rel_const_zero c hc))
    have e : PM.nu t₀ ⊔ 0 = ⊤ := by
      show nuM t₀ ⊔ 0 = ⊤
      rw [nuM_t0, top_sup_eq]
    rwa [e] at h
  have hz : ∀ z : ℕ∞, θ.rel z 0 := by
    intro z
    by_cases hzt : z = ⊤
    · rw [hzt]
      exact htop
    · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hzt
      exact θ.rel_symm (SupCongruence.le_def.mp hle _ _ (thetaR_rel_zero n))
  exact θ.rel_trans (hz x) (θ.rel_symm (hz y))

/-- **After Cor 3.27**: "so `ker h_R = M × M`": `ker h_R` is `T`-aligned and contains `θ_R`
(Thm 3.26). -/
theorem ker_hR_rel_all (x y : ℕ∞) :
    (PM.crossHom PM.atomizes_Omega R_isDupleOf).ker.rel x y :=
  rel_all_of_aligned (PM.thm_3_26_hR PM.atomizes_Omega R_isDupleOf).1.1
    (PM.thm_3_26_hR PM.atomizes_Omega R_isDupleOf).1.2 x y

/-- **After Cor 3.27**: "and `□_R M` is the one-element semilattice". -/
theorem crossing_subsingleton
    (a b : Spawned PM.T (crossSet (_root_.Omega PM.T PM.Omega) R)) : a = b := by
  obtain ⟨x, rfl⟩ := (PM.crossHom PM.atomizes_Omega R_isDupleOf).surjective a
  obtain ⟨y, rfl⟩ := (PM.crossHom PM.atomizes_Omega R_isDupleOf).surjective b
  exact ((PM.crossHom PM.atomizes_Omega R_isDupleOf).ker_rel x y).mp (ker_hR_rel_all x y)

/-- `θ_R ≠ ker h_R`: `θ_R` has two classes and `ker h_R` has one. -/
theorem thetaR_ne_ker :
    PM.crossingCongruence R ≠ (PM.crossHom PM.atomizes_Omega R_isDupleOf).ker :=
  fun h => not_thetaR_rel_zero_top (h ▸ ker_hR_rel_all 0 ⊤)

/-- **After Cor 3.27**: "for an infinite set `R` the inclusion `θ_R ⊆ ker h_R` may be
strict". -/
theorem thetaR_lt_ker :
    PM.crossingCongruence R < (PM.crossHom PM.atomizes_Omega R_isDupleOf).ker :=
  lt_of_le_of_ne (PM.thetaR_le_ker_hR PM.atomizes_Omega R_isDupleOf) thetaR_ne_ker

end Chain

end IASExamples
