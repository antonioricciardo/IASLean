/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASRedundancy.lean — redundant, weakly redundant, non-redundant and non-weakly-redundant
atoms (paper §4).

Formalizes Def 4.7 (`definition:redundancy`), carrier-free: `RedundantM`, `WeaklyRedundantM`,
`NonRedundantM`, `NonWeaklyRedundantM` and the sets `R(M)`, `WR(M)`, `NR(M)`, `NWR(M)`
(`RSetM`, `WRSetM`, `NRSetM`, `NWRSetM`). It proves, carrier-free, Lem 4.8
(`lemma:redundant_implies_in_model`), Prop 4.9, Prop 4.11 (1)
(`proposition:redundancy_and_weak_redundancy`), Prop 4.18
(`proposition:compatible_atoms_decomposition`) and the second statement of Prop 4.1. The
statements for a presented semilattice (Thm 4.6, Lem 4.8, Prop 4.9, Cor 4.10, Prop 4.11) are
in IASRemovability.

Design choices:
* Carrier-free: `M` is the semilattice of the set of atoms `A` with terms `T`. Weak
  redundancy depends on `M` only through `T` and `Ω(M)`.
* `RedundantM` is `Reducible` for `Ω(M)`, which is Def 4.7: "a union of atoms of `Ω(M)`
  different from `φ`".
* The two conditions of weak redundancy are `WeaklyRedundant T W φ`, for a set of atoms `W`
  (`W = A` is the right-hand side of Thm 4.6, `W = Ω(M)` is Def 4.7). The first condition
  alone is `WRDiscr T W φ` (`WRDiscrM` for `Ω(M)`); it is the engine of most proofs, and for
  `φ ≠ ⊖_C` it is equivalent to weak redundancy (prose after Def 4.7;
  `weaklyRedundantM_iff_wrDiscrM_of_ne_zero`).
* `⊖_C` discriminates no duple, so it always satisfies the first condition; it is weakly
  redundant if and only if it is redundant (prose after Def 4.7;
  `zero_weaklyRedundant_iff_reducible`, IASRemovability).

Choice: none. `redundantM_of_wrDiscrM_of_fullPinMem` replaces the atoms `ψ_c` of the proof
of Prop 4.11 (2) by the set `{ψ ∈ Ω(M) | ψ ≠ φ ∧ Uᶜ(ψ) ⊆ Uᶜ(φ)}`.
-/
module

public import InfiniteAtomizedSemilattices.IASPinningTerms

/-!
# IASLean §4 — redundancy and weak redundancy (Def 4.7), carrier-free

* `RedundantM`, `NonRedundantM`, `RSetM` (`R(M)`), `NRSetM` (`NR(M)`) — **Def 4.7**.
* `WeaklyRedundant T W φ`, `WeaklyRedundantM`, `NonWeaklyRedundantM`, `WRSetM` (`WR(M)`),
  `NWRSetM` (`NWR(M)`) — **Def 4.7**; `weaklyRedundantM_iff_wrDiscrM_of_ne_zero` (prose
  after Def 4.7).
* `WRDiscr T W φ`, `WRDiscrM`, `NonWRDiscrM`, `WRDSetM`, `NWRDSetM` — the first condition of
  weak redundancy alone; `wrDiscr_iff_const_duples`, `wrDiscr_iff_criterion` (it is the
  first condition of Thm 4.6).
* `lem_4_8_redundant`, `lem_4_8_weaklyRedundant`, `lem_4_8_theory` — **Lem 4.8**.
* `prop_4_9_theory` — **Prop 4.9**; `nonWRDiscrM_iff_exists_unique_discriminator`, its
  first alternative.
* `nwrdSetM_subset_of_posTh_eq` — the engine of Cor 4.10.
* `prop_4_11_1_theory` — **Prop 4.11 (1)**; `wrDiscrM_of_redundantM`,
  `redundantM_of_wrDiscrM_of_fullPinMem` (Prop 4.11 (2) for the pinning term `T_φ`).
* `nwrdSetM_subset_nrSetM`, `nonRedundantM_iff_nonWRDiscrM_of_isComplete`,
  `zero_mem_of_spawns_of_nonRedundantM` — the complete case and `⊖_C`.
* `prop_4_18_1`, `prop_4_18_2` — **Prop 4.18**.
* `RdcSet W`, `IrrSet W` — the atoms that are unions of atoms of `W` different from
  themselves, and the atoms of `W` that are not; `atomizes_of_forall_isJoinOf` —
  **Prop 4.1**, second statement.

**Ex 4.13** (`example:every_atom_redundant`) is IASExampleEveryRedundant.
-/

@[expose] public section

universe u v

variable {C : Type u}

/-!
## `φ ≮ t` and the complement of `Uᶜ(φ)`
-/

namespace Atom

/-- `φ ≮ t` if and only if `C(t) ⊆ C ∖ Uᶜ(φ)`. -/
theorem not_loSet_iff_subset_compl (φ : Atom C) (X : Set C) :
    ¬ φ.loSet X ↔ X ⊆ φ.Ucᶜ := by
  constructor
  · intro h d hd
    show d ∉ φ.Uc
    intro hdU
    exact h ⟨d, hd, hdU⟩
  · intro h
    rintro ⟨d, hdX, hdU⟩
    exact h hdX hdU

/-- If `ψ ≮ T_φ` then `Uᶜ(ψ) ⊆ Uᶜ(φ)` (proof of Prop 4.11 (2): "this last inequality
implies that `Uᶜ(ψ_c) ⊆ Uᶜ(φ)`"). -/
theorem Uc_subset_of_not_loSet_compl {φ ψ : Atom C}
    (h : ¬ ψ.loSet φ.Ucᶜ) : ψ.Uc ⊆ φ.Uc := by
  intro d hd
  by_contra hdU
  exact h ⟨d, hdU, hd⟩

end Atom

/-!
## Def 4.7 — redundant and non-redundant with `M`; the first condition of weak redundancy
-/

/-- **Def 4.7** · `\label{definition:redundancy}`: `φ` is *redundant with `M`*, "a union of atoms
of `Ω(M)` different from `φ`". Carrier-free: `M` is the semilattice atomized by `A`, with
terms `T`. -/
def RedundantM (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  Reducible φ (Omega T A)

/-- The first condition of weak redundancy with `M` (Def 4.7): "for every constant
`c ∈ C` and every term `t ∈ T` such that `φ` discriminates `(c, t)` there is an atom
`ψ ∈ Ω(M)` different from `φ` that also discriminates `(c, t)`". Weak redundancy, with its
second condition, is `WeaklyRedundantM`; for `φ ≠ ⊖_C` the two are equivalent
(`weaklyRedundantM_iff_wrDiscrM_of_ne_zero`). -/
def WRDiscrM (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  ∀ (c : C) (X : Set C), T.mem X → Discriminates φ ({c}, X) →
    ∃ ψ ∈ Omega T A, ψ ≠ φ ∧ Discriminates ψ ({c}, X)

/-- **Def 4.7** · `\label{definition:redundancy}`: `φ` is *non-redundant with `M`*: "`φ ∈ Ω(M)`
and `φ` is not redundant with `M`". -/
def NonRedundantM (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  φ ∈ Omega T A ∧ ¬ RedundantM T A φ

/-- `φ ∈ Ω(M)` and the first condition of weak redundancy with `M` fails. For `φ ≠ ⊖_C`
this is "non-weakly-redundant with `M`" (`nonWeaklyRedundantM_iff_nonWRDiscrM_of_ne_zero`). -/
def NonWRDiscrM (T : TermSet C) (A : Set (Atom C))
    (φ : Atom C) : Prop :=
  φ ∈ Omega T A ∧ ¬ WRDiscrM T A φ

/-- **Def 4.7**: `R(M)`. -/
def RSetM (T : TermSet C) (A : Set (Atom C)) : Set (Atom C) :=
  {φ | RedundantM T A φ}

/-- The atoms satisfying the first condition of weak redundancy with `M`. -/
def WRDSetM (T : TermSet C) (A : Set (Atom C)) : Set (Atom C) :=
  {φ | WRDiscrM T A φ}

/-- **Def 4.7**: `NR(M)`. -/
def NRSetM (T : TermSet C) (A : Set (Atom C)) : Set (Atom C) :=
  {φ | NonRedundantM T A φ}

/-- The atoms of `Ω(M)` for which the first condition of weak redundancy with `M` fails. -/
def NWRDSetM (T : TermSet C) (A : Set (Atom C)) : Set (Atom C) :=
  {φ | NonWRDiscrM T A φ}

@[simp] theorem mem_RSetM {T : TermSet C} {A : Set (Atom C)} {φ : Atom C} :
    φ ∈ RSetM T A ↔ RedundantM T A φ := Iff.rfl

@[simp] theorem mem_WRDSetM {T : TermSet C} {A : Set (Atom C)} {φ : Atom C} :
    φ ∈ WRDSetM T A ↔ WRDiscrM T A φ := Iff.rfl

@[simp] theorem mem_NRSetM {T : TermSet C} {A : Set (Atom C)} {φ : Atom C} :
    φ ∈ NRSetM T A ↔ NonRedundantM T A φ := Iff.rfl

@[simp] theorem mem_NWRDSetM {T : TermSet C} {A : Set (Atom C)} {φ : Atom C} :
    φ ∈ NWRDSetM T A ↔ NonWRDiscrM T A φ := Iff.rfl

/-!
## The positive theory determines these notions

The notions below depend on the set of atoms only through its positive theory (they read
only `Ω(M)`, `Omega_eq_of_posTh_eq`), so "redundant with `M`" is a statement about `M`.
-/

theorem redundantM_congr_posTh {T : TermSet C} {A B : Set (Atom C)}
    (h : posTh T A = posTh T B) (φ : Atom C) :
    RedundantM T A φ ↔ RedundantM T B φ := by
  unfold RedundantM
  rw [Omega_eq_of_posTh_eq h]

theorem nonRedundantM_congr_posTh {T : TermSet C} {A B : Set (Atom C)}
    (h : posTh T A = posTh T B) (φ : Atom C) :
    NonRedundantM T A φ ↔ NonRedundantM T B φ := by
  unfold NonRedundantM
  rw [Omega_eq_of_posTh_eq h, redundantM_congr_posTh h φ]

/-!
## Lem 4.8 — redundant and weakly redundant atoms are compatible
-/

/-- **Lem 4.8** · `\label{lemma:redundant_implies_in_model}`, the redundant case: "`φ`
is a union of atoms of `Ω(M)` and thus, by Corollary 3.4, it is an element of `Ω(M)`". -/
theorem lem_4_8_redundant {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (h : RedundantM T A φ) : φ ∈ Omega T A :=
  Reducible.mem_Omega h

/-- Proof of Lem 4.8, the weakly redundant case, from the first condition alone: a duple
`r` discriminated by `φ` gives a duple `(c, r_R)`, `c ∈ C(r_L)`, discriminated by `φ`, hence
by an atom `ψ ∈ Ω(M)`, which also discriminates `r`; "since `ψ` is compatible with `M`,
`M ⊨ r⁻`. Therefore, `φ ∈ Ω(M)`". -/
theorem mem_Omega_of_wrDiscrM {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (h : WRDiscrM T A φ) : φ ∈ Omega T A := by
  intro r hr hlo
  by_contra hno
  have hd0 : Discriminates φ r := ⟨hlo, hno⟩
  obtain ⟨c, hcr, hcU, hd⟩ := hd0.exists_singleton_left
  obtain ⟨ψ, hψΩ, hψne, hψlo, hψnlo⟩ := h c r.2 hr.1.2 hd
  have hpos : (({c} : Set C), r.2) ∈ posTh T A := by
    refine ⟨⟨T.singleton_mem c, hr.1.2⟩, ?_⟩
    intro χ hχA hχlo
    have hcχ : c ∈ χ.Uc := (Atom.loSet_singleton χ c).mp hχlo
    exact hr.2 χ hχA ⟨c, hcr, hcχ⟩
  exact hψnlo (hψΩ _ hpos hψlo)

/-!
## The first alternative of Prop 4.9 — a duple discriminated by `φ` alone
-/

/-- The first alternative of Prop 4.9: for `φ ∈ Ω(M)`, the first condition of weak
redundancy fails if and only if "there exists a duple `r` of `M` such that `M ⊨ r⁻` and such
that `φ` is the only atom compatible with `M` discriminating `r`". -/
theorem nonWRDiscrM_iff_exists_unique_discriminator {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (hφ : φ ∈ Omega T A) :
    NonWRDiscrM T A φ ↔
      ∃ r : Duple C, IsDupleOf T r ∧ r ∈ negTh T A ∧
        (∀ ψ ∈ Omega T A, Discriminates ψ r → ψ = φ) ∧
        Discriminates φ r := by
  constructor
  · rintro ⟨-, hnwr⟩
    have hex : ∃ c X, T.mem X ∧ Discriminates φ ({c}, X) ∧
        ∀ ψ ∈ Omega T A, ψ ≠ φ → ¬ Discriminates ψ ({c}, X) := by
      by_contra hcon
      apply hnwr
      intro c X hX hd
      by_contra hcon2
      apply hcon
      refine ⟨c, X, hX, hd, ?_⟩
      intro ψ hψΩ hψne hψd
      exact hcon2 ⟨ψ, hψΩ, hψne, hψd⟩
    obtain ⟨c, X, hX, hd, huniq⟩ := hex
    have hdup : IsDupleOf T (({c} : Set C), X) := ⟨T.singleton_mem c, hX⟩
    refine ⟨(({c} : Set C), X), hdup,
      mem_Omega_iff_discriminates_neg.mp hφ _ hdup hd, ?_, hd⟩
    intro ψ hψΩ hψd
    by_contra hne
    exact huniq ψ hψΩ hne hψd
  · rintro ⟨r, hdup, hneg, huniq, hdφ⟩
    refine ⟨hφ, ?_⟩
    intro hwr
    obtain ⟨c, hcr, hcU, hdc⟩ := hdφ.exists_singleton_left
    obtain ⟨ψ, hψΩ, hψne, hψdc⟩ := hwr c r.2 hdup.2 hdc
    have hψd : Discriminates ψ r := hψdc.of_singleton_left hcr
    exact hψne (huniq ψ hψΩ hψd)

/-!
## The engine of Cor 4.10
-/

/-- The engine of Cor 4.10: an atom of `Ω(M)` for which the first condition of weak
redundancy fails belongs to every set of atoms `B` with the positive theory of `M`. The
duple that `φ` alone discriminates is negative, so some atom of `B ⊆ Ω(M)` discriminates it. -/
theorem nwrdSetM_subset_of_posTh_eq {T : TermSet C} {A B : Set (Atom C)}
    (hpos : posTh T B = posTh T A) : NWRDSetM T A ⊆ B := by
  intro φ hφmem
  have hnwr : NonWRDiscrM T A φ := hφmem
  obtain ⟨r, hdup, hneg, huniq, -⟩ := (nonWRDiscrM_iff_exists_unique_discriminator hnwr.1).mp hnwr
  have hnordB : ¬ atOrder B r.1 r.2 := by
    intro hord
    have hrB : r ∈ posTh T B := ⟨hdup, hord⟩
    rw [hpos] at hrB
    exact hneg.2 hrB.2
  have hex : ∃ χ ∈ B, Discriminates χ r := by
    by_contra hcon
    apply hnordB
    intro χ hχB hχlo
    by_contra hno
    exact hcon ⟨χ, hχB, hχlo, hno⟩
  obtain ⟨χ, hχB, hχd⟩ := hex
  have hχΩ : χ ∈ Omega T A := by
    rw [← Omega_eq_of_posTh_eq hpos]
    exact subset_Omega T B hχB
  exact (huniq χ hχΩ hχd) ▸ hχB

/-!
## The engines of Prop 4.11 for `Ω(M)`
-/

/-- Proof of Prop 4.11 (1), first condition: if `φ = ▽_i ψ_i` with `ψ_i ∈ Ω(M)`
different from `φ` and `φ` discriminates `(c, t)`, "there is some `i` such that `ψ_i < c`.
Furthermore, `Uᶜ(ψ_i) ⊊ Uᶜ(φ)`, thus `ψ_i ≠ φ` and `ψ_i ≮ t`". -/
theorem wrDiscrM_of_redundantM {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (h : RedundantM T A φ) : WRDiscrM T A φ := by
  intro c X hX hd
  have hcU : c ∈ φ.Uc := (Atom.loSet_singleton φ c).mp hd.1
  obtain ⟨ψ, hψΩ, hψne, hψss, hcψ⟩ := Reducible.exists_component h hcU
  refine ⟨ψ, hψΩ, hψne, (Atom.loSet_singleton ψ c).mpr hcψ, ?_⟩
  intro hψlo
  exact hd.2 (Atom.loSet_mono_Uc (Set.ssubset_iff_subset_ne.mp hψss).1 hψlo)

/-- Proof of Prop 4.11 (2), for the pinning term `T_φ` and from the first condition
alone: if `T_φ ∈ T`, for every `c ∈ Uᶜ(φ)` there is an atom `ψ_c ≠ φ` of `Ω(M)` with
`ψ_c < c` and `ψ_c ≮ T_φ`, so `Uᶜ(ψ_c) ⊆ Uᶜ(φ)` and `φ = ▽_{c∈Uᶜ(φ)} ψ_c`. The atoms `ψ_c`
are not chosen. For any term pinning `φ`: `Presentation.prop_4_11_2` (IASPinned). -/
theorem redundantM_of_wrDiscrM_of_fullPinMem {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (hpin : FullPinMem T φ) (h : WRDiscrM T A φ) :
    RedundantM T A φ := by
  refine ⟨{ψ ∈ Omega T A | ψ ≠ φ ∧ ψ.Uc ⊆ φ.Uc}, ?_, ?_⟩
  · rintro ψ ⟨hψΩ, hψne, -⟩
    exact mem_diff_singleton_of_ne hψΩ hψne
  · apply Set.Subset.antisymm
    · intro c hc
      obtain ⟨ψ, hψΩ, hψne, hψd⟩ :=
        h c φ.Ucᶜ hpin (discriminates_pinning hc)
      have hcψ : c ∈ ψ.Uc := (Atom.loSet_singleton ψ c).mp hψd.1
      have hmem : ψ ∈ {χ ∈ Omega T A | χ ≠ φ ∧ χ.Uc ⊆ φ.Uc} :=
        ⟨hψΩ, hψne, Atom.Uc_subset_of_not_loSet_compl hψd.2⟩
      exact Set.mem_biUnion hmem hcψ
    · intro c hc
      obtain ⟨ψ, hψmem, hcψ⟩ := Set.mem_iUnion₂.mp hc
      obtain ⟨-, -, hsub⟩ := hψmem
      exact hsub hcψ

/-!
## The complete case, and a non-redundant `⊖_C`
-/

/-- An atom of `Ω(M)` for which the first condition of weak redundancy fails is
non-redundant (Prop 4.11 (1), contrapositive). -/
theorem nwrdSetM_subset_nrSetM (T : TermSet C) (A : Set (Atom C)) :
    NWRDSetM T A ⊆ NRSetM T A := by
  rintro φ ⟨hφΩ, hnwr⟩
  exact ⟨hφΩ, fun hr => hnwr (wrDiscrM_of_redundantM hr)⟩

/-- Prose after Prop 4.11: "if `M` is a complete semilattice … pinning terms exist for
every atom other than `⊖_C`, so an atom is redundant in `M` if and only if it is weakly
redundant". Here for `φ ≠ ⊖_C` and the first condition: `φ` is non-redundant if and only if
the first condition fails. -/
theorem nonRedundantM_iff_nonWRDiscrM_of_isComplete {T : TermSet C}
    (hT : T.IsComplete) {A : Set (Atom C)} {φ : Atom C}
    (hne : φ.Ucᶜ.Nonempty) :
    NonRedundantM T A φ ↔ NonWRDiscrM T A φ := by
  have hpin : FullPinMem T φ := fullPinMem_of_isComplete hT hne
  constructor
  · rintro ⟨hφΩ, hnr⟩
    exact ⟨hφΩ, fun hwr => hnr (redundantM_of_wrDiscrM_of_fullPinMem hpin hwr)⟩
  · rintro ⟨hφΩ, hnwr⟩
    exact ⟨hφΩ, fun hr => hnwr (wrDiscrM_of_redundantM hr)⟩

/-- If `⊖_C` is non-redundant with `M`, it belongs to every set of atoms `B` with the
positive theory of `M` that satisfies (AS6): otherwise the upper constant segments of the
atoms of `B ⊆ Ω(M) ∖ {⊖_C}` cover `C`, and `⊖_C` is their union (prose after Def 4.7). -/
theorem zero_mem_of_spawns_of_nonRedundantM [Nonempty C] {T : TermSet C}
    {A B : Set (Atom C)} (hNR : NonRedundantM T A (Atom.zero C))
    (hpos : posTh T B = posTh T A) (hsp : Spawns T B) :
    Atom.zero C ∈ B := by
  by_contra hzB
  apply hNR.2
  refine ⟨B, ?_, ?_⟩
  · intro ψ hψB
    refine mem_diff_singleton_of_ne ?_ ?_
    · rw [← Omega_eq_of_posTh_eq hpos]
      exact subset_Omega T B hψB
    · intro hEq
      rw [hEq] at hψB
      exact hzB hψB
  · apply Set.Subset.antisymm
    · intro c _
      obtain ⟨ψ, hψB, hψlo⟩ := hsp {c} (T.singleton_mem c)
      exact Set.mem_biUnion hψB ((Atom.loSet_singleton ψ c).mp hψlo)
    · intro c _
      rw [Atom.zero_Uc]
      exact Set.mem_univ c

/-!
## Prop 4.18 (1) — `Ω(M) = R(M) ∪ NR(M)`
-/

/-- **Prop 4.18 (1)** · `\label{proposition:compatible_atoms_decomposition}`,
carrier-free: "`Ω(M)` is the union of the set of redundant atoms with `M` and the set of
atoms non-redundant with `M`" (redundant atoms are compatible, Lem 4.8). -/
theorem prop_4_18_1 (T : TermSet C) (A : Set (Atom C)) :
    Omega T A = RSetM T A ∪ NRSetM T A := by
  apply Set.Subset.antisymm
  · intro φ hφΩ
    by_cases hr : RedundantM T A φ
    · exact Or.inl hr
    · exact Or.inr ⟨hφΩ, hr⟩
  · rintro φ (hr | hnr)
    · exact lem_4_8_redundant hr
    · exact hnr.1

/-!
# The notions for an arbitrary set of atoms

Carrier-free: `RdcSet W` and `IrrSet W` (unions of atoms of `W`), `WRDiscr T W φ` and
`WRDSet T W` (the first condition of Thm 4.6 and of Def 4.7, which depends on `M` only
through `T`), and the second statement of Prop 4.1. The statements for a presented
semilattice are in IASRemovability, which uses Thm 3.19 and Lem 3.18 (IASCrossingSets).
-/

/-!
## Unions of atoms of an arbitrary set of atoms
-/

/-- The atoms that are unions of atoms of `W` different from themselves; membership in
`W` is not required. `R(M)` is `RdcSet (Ω(M))`. -/
def RdcSet (W : Set (Atom C)) : Set (Atom C) := {φ | Reducible φ W}

/-- The atoms of `W` that are not unions of atoms of `W` different from themselves.
`NR(M)` is `IrrSet (Ω(M))`. -/
def IrrSet (W : Set (Atom C)) : Set (Atom C) := W \ RdcSet W

@[simp] theorem mem_RdcSet {W : Set (Atom C)} {φ : Atom C} :
    φ ∈ RdcSet W ↔ Reducible φ W := Iff.rfl

theorem mem_IrrSet {W : Set (Atom C)} {φ : Atom C} :
    φ ∈ IrrSet W ↔ φ ∈ W ∧ ¬ Reducible φ W := Iff.rfl

theorem irrSet_subset (W : Set (Atom C)) : IrrSet W ⊆ W := fun _ h => h.1

/-- `RdcSet` is monotone. -/
theorem rdcSet_mono {W W' : Set (Atom C)} (h : W ⊆ W') : RdcSet W ⊆ RdcSet W' :=
  fun _ hφ => Reducible.mono hφ h

/-- `R(M) = RdcSet (Ω(M))`. -/
theorem rSetM_eq (T : TermSet C) (A : Set (Atom C)) :
    RSetM T A = RdcSet (Omega T A) := rfl

/-- `NR(M) = IrrSet (Ω(M))`. -/
theorem nrSetM_eq (T : TermSet C) (A : Set (Atom C)) :
    NRSetM T A = IrrSet (Omega T A) :=
  Set.ext fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-!
## The first condition, for an arbitrary set of atoms
-/

/-- The first condition of Thm 4.6 and of weak redundancy (Def 4.7), for a set of atoms
`W` and all duples: every duple of `M` discriminated by `φ` is discriminated by an atom of
`W` different from `φ`. It depends on `M` only through `T`. The duples `(c, t)` suffice
(`wrDiscr_iff_const_duples`). -/
def WRDiscr (T : TermSet C) (W : Set (Atom C)) (φ : Atom C) : Prop :=
  ∀ r : Duple C, IsDupleOf T r → Discriminates φ r →
    ∃ ψ ∈ W, ψ ≠ φ ∧ Discriminates ψ r

/-- The atoms satisfying the first condition relative to `W`. -/
def WRDSet (T : TermSet C) (W : Set (Atom C)) : Set (Atom C) := {φ | WRDiscr T W φ}

@[simp] theorem mem_WRDSet {T : TermSet C} {W : Set (Atom C)} {φ : Atom C} :
    φ ∈ WRDSet T W ↔ WRDiscr T W φ := Iff.rfl

/-- Proof of Thm 4.6: "we thus only need to consider duples of the form `(c, t)`": `φ`
discriminating `(s, t)` discriminates `(c, t)` for some `c ∈ C(s)`, and "an atom
discriminating `(c, t)` with `c ∈ C(s)` must also discriminate `(s, t)`". -/
theorem wrDiscr_iff_const_duples (T : TermSet C) (W : Set (Atom C)) (φ : Atom C) :
    WRDiscr T W φ ↔
      ∀ (c : C) (X : Set C), T.mem X → Discriminates φ ({c}, X) →
        ∃ ψ ∈ W, ψ ≠ φ ∧ Discriminates ψ ({c}, X) := by
  constructor
  · intro h c X hX hd
    exact h ({c}, X) ⟨T.singleton_mem c, hX⟩ hd
  · intro h r hr hd
    obtain ⟨c, hcr, -, hdc⟩ := hd.exists_singleton_left
    obtain ⟨ψ, hψW, hψne, hψdc⟩ := h c r.2 hr.2 hdc
    have hψd : Discriminates ψ r := hψdc.of_singleton_left hcr
    exact ⟨ψ, hψW, hψne, hψd⟩

/-- `WRDiscrM` is `WRDiscr` for `W = Ω(M)`. -/
theorem wrDiscrM_iff {T : TermSet C} {A : Set (Atom C)} {φ : Atom C} :
    WRDiscrM T A φ ↔ WRDiscr T (Omega T A) φ :=
  (wrDiscr_iff_const_duples T (Omega T A) φ).symm

/-- `⊖_C` "discriminates no duple" (prose after Def 4.7), so it satisfies the first
condition relative to every `W`. -/
theorem zero_wrDiscr [Nonempty C] (T : TermSet C) (W : Set (Atom C)) :
    WRDiscr T W (Atom.zero C) :=
  fun r hr hd => absurd ((Atom.zero_loSet r.2).mpr (T.nonempty_of_mem hr.2)) hd.2

/-- `WRDiscr`, on the duples `(c, t)`, is the first condition of Thm 4.6
(`RemovabilityCriterion`, IASPinningTerms). -/
theorem wrDiscr_iff_criterion (T : TermSet C) (W : Set (Atom C)) (φ : Atom C) :
    WRDiscr T W φ ↔ RemovabilityCriterion T W φ := by
  rw [wrDiscr_iff_const_duples]
  constructor
  · intro h c hc X hX hXsub
    obtain ⟨ψ, hψW, hψne, hψd⟩ := h c X hX
      ⟨(Atom.loSet_singleton φ c).mpr hc,
       (Atom.not_loSet_iff_subset_compl φ X).mpr hXsub⟩
    exact ⟨ψ, hψW, hψne, (Atom.loSet_singleton ψ c).mp hψd.1, hψd.2⟩
  · intro h c X hX hd
    obtain ⟨ψ, hψW, hψne, hcψ, hnlo⟩ :=
      h c ((Atom.loSet_singleton φ c).mp hd.1) X hX
        ((Atom.not_loSet_iff_subset_compl φ X).mp hd.2)
    exact ⟨ψ, hψW, hψne, (Atom.loSet_singleton ψ c).mpr hcψ, hnlo⟩

/-!
## Prop 4.11 (1), first condition, for an arbitrary set of atoms
-/

/-- Proof of Prop 4.11 (1), first condition, for a set of atoms `W`: a union of atoms of
`W` different from `φ` satisfies the first condition relative to `W`. -/
theorem wrDiscr_of_reducible (T : TermSet C) {W : Set (Atom C)} {φ : Atom C}
    (h : Reducible φ W) : WRDiscr T W φ := by
  intro r _ hd
  obtain ⟨c, hcr, hcU, -⟩ := hd.exists_singleton_left
  obtain ⟨ψ, hψW, hψne, hψss, hcψ⟩ := Reducible.exists_component h hcU
  refine ⟨ψ, hψW, hψne, ⟨c, hcr, hcψ⟩, ?_⟩
  intro hψlo
  exact hd.2 (Atom.loSet_mono_Uc (Set.ssubset_iff_subset_ne.mp hψss).1 hψlo)

/-!
## Two general lemmas
-/

namespace Atom

/-- An atom other than `⊖_C` has a constant outside its upper constant segment. -/
theorem compl_nonempty_of_ne_zero [Nonempty C] {φ : Atom C}
    (hne : φ ≠ Atom.zero C) : φ.Ucᶜ.Nonempty := by
  by_contra hcon
  apply hne
  apply Atom.ext
  rw [Atom.zero_Uc]
  apply Set.eq_univ_of_forall
  intro c
  by_contra hc
  exact hcon ⟨c, hc⟩

end Atom

/-- If `φ` is a union of atoms of `W`, every constant of `Uᶜ(φ)` is in the upper
constant segment of an atom `ψ ∈ W` with `Uᶜ(ψ) ⊆ Uᶜ(φ)`. -/
theorem IsJoinOfAtoms.exists_component {φ : Atom C} {W : Set (Atom C)}
    (h : IsJoinOfAtoms φ W) {c : C} (hc : c ∈ φ.Uc) :
    ∃ ψ ∈ W, ψ.Uc ⊆ φ.Uc ∧ c ∈ ψ.Uc := by
  obtain ⟨S, hSsub, hUc⟩ := h
  have hc' := hc
  rw [hUc] at hc'
  obtain ⟨ψ, hψS, hcψ⟩ := Set.mem_iUnion₂.mp hc'
  refine ⟨ψ, hSsub hψS, ?_, hcψ⟩
  intro d hd
  rw [hUc]
  exact Set.mem_biUnion hψS hd

/-- **Prop 4.1** · `\label{proposition:atom_join_right_to_left}`, second statement,
carrier-free: "if `B ⊆ Ω(M)` is a set of atoms such that every atom of `A` is a union of
atoms of `B`, then `B` atomizes `M`": `B` has the positive theory of `A`, and satisfies (AS6)
if `A` does.

As in the paper: "if `M ⊨ r⁻`, some `φ ∈ A` discriminates `r`, and, as above, an atom
`ϕ ∈ B` with `Uᶜ(ϕ) ⊆ Uᶜ(φ)` discriminates `r`"; and (AS6), "since the upper constant
segments of the atoms of `B` cover those of the atoms of `A`". -/
theorem atomizes_of_forall_isJoinOf {T : TermSet C} {A B : Set (Atom C)}
    (hB : B ⊆ Omega T A) (h : ∀ φ ∈ A, IsJoinOfAtoms φ B) :
    posTh T B = posTh T A ∧ (Spawns T A → Spawns T B) := by
  constructor
  · apply Set.Subset.antisymm
    · rintro r ⟨hdup, hord⟩
      refine ⟨hdup, ?_⟩
      intro φ hφA hlo
      obtain ⟨c, hcr, hcU⟩ := hlo
      obtain ⟨χ, hχB, hχsub, hcχ⟩ := (h φ hφA).exists_component hcU
      exact Atom.loSet_mono_Uc hχsub (hord χ hχB ⟨c, hcr, hcχ⟩)
    · have h1 := posTh_anti hB T
      rwa [posTh_Omega] at h1
  · intro hsp X hX
    obtain ⟨φ, hφA, hφlo⟩ := hsp X hX
    obtain ⟨c, hcX, hcU⟩ := hφlo
    obtain ⟨χ, hχB, -, hcχ⟩ := (h φ hφA).exists_component hcU
    exact ⟨χ, hχB, c, hcX, hcχ⟩

/-! ## Def 4.7 — weak redundancy

The two conditions of weak redundancy, first relative to an arbitrary set of atoms `W` (the
right-hand side of Thm 4.6 is the case `W = A`), then for `W = Ω(M)`, which is Def 4.7.
`WRDiscr` and `WRDiscrM` above are the first condition alone. -/

/-- The two conditions of weak redundancy relative to a set of atoms `W`: "for every
constant `c ∈ C` and every term `t ∈ T` such that `φ` discriminates `(c, t)` there is an
atom `ψ ∈ W` different from `φ` that also discriminates `(c, t)`, and for every constant
`c ∈ Uᶜ(φ)` there is an atom `ψ ∈ W` different from `φ` with `ψ < c`". -/
def WeaklyRedundant (T : TermSet C) (W : Set (Atom C)) (φ : Atom C) : Prop :=
  (∀ (c : C) (X : Set C), T.mem X → Discriminates φ ({c}, X) →
      ∃ ψ ∈ W, ψ ≠ φ ∧ Discriminates ψ ({c}, X)) ∧
    ∀ c ∈ φ.Uc, ∃ ψ ∈ W, ψ ≠ φ ∧ c ∈ ψ.Uc

/-- The atoms weakly redundant relative to `W`. -/
def WRSet (T : TermSet C) (W : Set (Atom C)) : Set (Atom C) := {φ | WeaklyRedundant T W φ}

@[simp] theorem mem_WRSet {T : TermSet C} {W : Set (Atom C)} {φ : Atom C} :
    φ ∈ WRSet T W ↔ WeaklyRedundant T W φ := Iff.rfl

/-- **Def 4.7** · `\label{definition:redundancy}`. `φ` is **weakly redundant with `M`**:
"for every constant `c ∈ C` and every term `t ∈ T` such that `φ` discriminates `(c, t)`
there is an atom `ψ ∈ Ω(M)` different from `φ` that also discriminates `(c, t)`, and for
every constant `c ∈ Uᶜ(φ)` there is an atom `ψ ∈ Ω(M)` different from `φ` with `ψ < c`".
Carrier-free: `M` is the semilattice atomized by `A`, with terms `T`. -/
def WeaklyRedundantM (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  WeaklyRedundant T (Omega T A) φ

/-- **Def 4.7** · `\label{definition:redundancy}`. `φ` is **non-weakly-redundant with `M`**:
"`φ ∈ Ω(M)` and `φ` is not weakly redundant with `M`". -/
def NonWeaklyRedundantM (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  φ ∈ Omega T A ∧ ¬ WeaklyRedundantM T A φ

/-- **Def 4.7**: `WR(M)`. -/
def WRSetM (T : TermSet C) (A : Set (Atom C)) : Set (Atom C) := {φ | WeaklyRedundantM T A φ}

/-- **Def 4.7**: `NWR(M)`. -/
def NWRSetM (T : TermSet C) (A : Set (Atom C)) : Set (Atom C) :=
  {φ | NonWeaklyRedundantM T A φ}

@[simp] theorem mem_WRSetM {T : TermSet C} {A : Set (Atom C)} {φ : Atom C} :
    φ ∈ WRSetM T A ↔ WeaklyRedundantM T A φ := Iff.rfl

@[simp] theorem mem_NWRSetM {T : TermSet C} {A : Set (Atom C)} {φ : Atom C} :
    φ ∈ NWRSetM T A ↔ NonWeaklyRedundantM T A φ := Iff.rfl

/-- The first condition of weak redundancy is `WRDiscr` (stated there for all duples of
`T`; the duples `(c, t)` suffice, `wrDiscr_iff_const_duples`). -/
theorem weaklyRedundant_iff (T : TermSet C) (W : Set (Atom C)) (φ : Atom C) :
    WeaklyRedundant T W φ ↔ WRDiscr T W φ ∧ ∀ c ∈ φ.Uc, ∃ ψ ∈ W, ψ ≠ φ ∧ c ∈ ψ.Uc :=
  and_congr_left' (wrDiscr_iff_const_duples T W φ).symm

theorem WeaklyRedundant.wrDiscr {T : TermSet C} {W : Set (Atom C)} {φ : Atom C}
    (h : WeaklyRedundant T W φ) : WRDiscr T W φ :=
  ((weaklyRedundant_iff T W φ).mp h).1

/-- The first condition of weak redundancy with `M` is `WRDiscrM`. -/
theorem weaklyRedundantM_iff {T : TermSet C} {A : Set (Atom C)} {φ : Atom C} :
    WeaklyRedundantM T A φ ↔
      WRDiscrM T A φ ∧ ∀ c ∈ φ.Uc, ∃ ψ ∈ Omega T A, ψ ≠ φ ∧ c ∈ ψ.Uc := Iff.rfl

theorem WeaklyRedundantM.wrDiscrM {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (h : WeaklyRedundantM T A φ) : WRDiscrM T A φ := h.1

/-- **Prose after Def 4.7**: "the second condition of weak redundancy only matters for the
zero atom. If `φ ≠ ⊖_C`, let `c ∈ Uᶜ(φ)` and let `d` be a constant not in `Uᶜ(φ)`; then `φ`
discriminates `(c, d)`, and an atom different from `φ` discriminating `(c, d)` is lower
than `c`." (`φ ≠ ⊖_C` is the hypothesis that `C ∖ Uᶜ(φ)` is non-empty.) -/
theorem weaklyRedundant_iff_wrDiscr_of_ne_zero {T : TermSet C} {W : Set (Atom C)}
    {φ : Atom C} (hne : φ.Ucᶜ.Nonempty) : WeaklyRedundant T W φ ↔ WRDiscr T W φ := by
  rw [weaklyRedundant_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun c hc => ?_⟩⟩
  obtain ⟨d, hd⟩ := hne
  have hdis : Discriminates φ (({c} : Set C), ({d} : Set C)) :=
    ⟨(Atom.loSet_singleton φ c).mpr hc, fun hlo => hd ((Atom.loSet_singleton φ d).mp hlo)⟩
  obtain ⟨ψ, hψW, hψne, hψd⟩ := h _ ⟨T.singleton_mem c, T.singleton_mem d⟩ hdis
  exact ⟨ψ, hψW, hψne, (Atom.loSet_singleton ψ c).mp hψd.1⟩

/-- **Prose after Def 4.7**, for `W = Ω(M)`: an atom `φ ≠ ⊖_C` is weakly redundant with `M`
exactly when the first condition holds. -/
theorem weaklyRedundantM_iff_wrDiscrM_of_ne_zero {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (hne : φ.Ucᶜ.Nonempty) : WeaklyRedundantM T A φ ↔ WRDiscrM T A φ :=
  (weaklyRedundant_iff_wrDiscr_of_ne_zero hne).trans wrDiscrM_iff.symm

theorem nonWeaklyRedundantM_iff_nonWRDiscrM_of_ne_zero {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (hne : φ.Ucᶜ.Nonempty) :
    NonWeaklyRedundantM T A φ ↔ NonWRDiscrM T A φ :=
  and_congr_right' (not_congr (weaklyRedundantM_iff_wrDiscrM_of_ne_zero hne))

/-! ## Lem 4.8, Prop 4.9, Prop 4.11 (1) and Prop 4.18 (2), carrier-free -/

/-- **Lem 4.8** · `\label{lemma:redundant_implies_in_model}`, the weakly redundant case:
a duple discriminated by `φ` is discriminated by an atom of `Ω(M)`, hence negative in `M`
(`mem_Omega_of_wrDiscrM`; only the first condition is used). -/
theorem lem_4_8_weaklyRedundant {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (h : WeaklyRedundantM T A φ) : φ ∈ Omega T A :=
  mem_Omega_of_wrDiscrM h.wrDiscrM

/-- **Lem 4.8** · `\label{lemma:redundant_implies_in_model}`, carrier-free: "if `φ` is
redundant or weakly redundant with `M`, `φ ∈ Ω(M)`". -/
theorem lem_4_8_theory {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (h : RedundantM T A φ ∨ WeaklyRedundantM T A φ) : φ ∈ Omega T A :=
  h.elim lem_4_8_redundant lem_4_8_weaklyRedundant

/-- **Prop 4.9**, carrier-free: an atom `φ ∈ Ω(M)` is non-weakly-redundant if and only if
"there exists a duple `r` of `M` such that `M ⊨ r⁻` and such that `φ` is the only atom
compatible with `M` discriminating `r`, or there exists a constant `c` such that `φ` is the
only atom compatible with `M` lower than `c`". (⇒) is the paper's: one of the two
conditions of weak redundancy fails. (⇐) is immediate from the definition; the paper
obtains it from Thm 4.6. -/
theorem prop_4_9_theory {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (hφ : φ ∈ Omega T A) :
    NonWeaklyRedundantM T A φ ↔
      (∃ r : Duple C, IsDupleOf T r ∧ r ∈ negTh T A ∧
          (∀ ψ ∈ Omega T A, Discriminates ψ r → ψ = φ) ∧ Discriminates φ r) ∨
        ∃ c ∈ φ.Uc, ∀ ψ ∈ Omega T A, c ∈ ψ.Uc → ψ = φ := by
  constructor
  · rintro ⟨-, hnwr⟩
    by_cases h1 : WRDiscrM T A φ
    · right
      by_contra hno
      apply hnwr
      refine ⟨h1, fun c hc => ?_⟩
      by_contra hc'
      apply hno
      refine ⟨c, hc, fun ψ hψ hcψ => ?_⟩
      by_contra hne
      exact hc' ⟨ψ, hψ, hne, hcψ⟩
    · left
      exact (nonWRDiscrM_iff_exists_unique_discriminator hφ).mp ⟨hφ, h1⟩
  · rintro (h | ⟨c, hc, huniq⟩)
    · exact ⟨hφ, fun hwr =>
        ((nonWRDiscrM_iff_exists_unique_discriminator hφ).mpr h).2 hwr.wrDiscrM⟩
    · refine ⟨hφ, fun hwr => ?_⟩
      obtain ⟨ψ, hψ, hne, hcψ⟩ := hwr.2 c hc
      exact hne (huniq ψ hψ hcψ)

/-- **Prop 4.11 (1)** · `\label{proposition:redundancy_and_weak_redundancy}`, carrier-free:
"if `φ` is redundant, it is weakly redundant". Paper proof: `φ = ▽ ψ_i` with
`ψ_i ∈ Ω(M)` different from `φ`; for every `c ∈ Uᶜ(φ)` some `ψ_i < c`, the second
condition; and that `ψ_i` discriminates every `(c, t)` that `φ` discriminates, since
`Uᶜ(ψ_i) ⊊ Uᶜ(φ)` (`wrDiscrM_of_redundantM`). -/
theorem prop_4_11_1_theory {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (h : RedundantM T A φ) : WeaklyRedundantM T A φ := by
  refine ⟨wrDiscrM_of_redundantM h, fun c hc => ?_⟩
  have h' : Reducible φ (Omega T A) := h
  obtain ⟨ψ, hψ, hne, -, hcψ⟩ := h'.exists_component hc
  exact ⟨ψ, hψ, hne, hcψ⟩

/-- **Prop 4.18 (2)** · `\label{proposition:compatible_atoms_decomposition}`, carrier-free:
"`Ω(M)` is the union of the set of weakly redundant atoms with `M` and the set of atoms
non-redundant with `M`". Paper proof: from (1), Lem 4.8 and Prop 4.11 (1). -/
theorem prop_4_18_2 (T : TermSet C) (A : Set (Atom C)) :
    Omega T A = WRSetM T A ∪ NRSetM T A := by
  apply Set.Subset.antisymm
  · intro φ hφ
    rw [prop_4_18_1 T A] at hφ
    rcases hφ with h | h
    · exact Or.inl (prop_4_11_1_theory h)
    · exact Or.inr h
  · rintro φ (h | h)
    · exact lem_4_8_theory (Or.inr h)
    · exact h.1
