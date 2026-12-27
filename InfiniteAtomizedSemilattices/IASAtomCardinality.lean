/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASAtomCardinality.lean — finite atoms, and atomization by non-redundant atoms (paper §4).

Formalizes Def 4.14 (finite, infinite, cofinite and coinfinite atoms), Prop 4.15
(`proposition:finite_constant_segments_non_redundant`), Cor 4.16
(`corollary:finite-implies-finite-after-crossing`), Cor 4.17
(`corollary:finite_theory_non_redundant`) and the prose after it on complete semilattices,
carrier-free and for a presented semilattice.

Design choices:
* Def 4.14 has no named predicates: finite, infinite, cofinite and coinfinite atoms are
  written `φ.Uc.Finite`, `φ.Uc.Infinite`, `φ.Ucᶜ.Finite`, `φ.Ucᶜ.Infinite` (a name would
  clash with the typeclass `Finite`).
* Carrier-free, "`M` is atomized by `NR(M)`" is the equality
  `posTh T (NRSetM T A) = posTh T A` together with the transfer of (AS6).
* In Cor 4.17, `R` is a list of duples of `T`, and `F_{C;T}(R)` is the semilattice of
  `crossList (singletonAtoms C) R`: the full crossings of `r₁, …, r_n` in the atomization of
  `F_{C;T}(∅)` by the atoms `ψ_c` (Prop 2.18).
* The process in the proof of Prop 4.15 ("we can perform the same step with the redundant
  `ψ_i` … this process must finish in a finite number of steps") is an induction on a bound
  of `|Uᶜ(φ)|`, for the statement `exists_nonRedundantM_component`: every constant of
  `Uᶜ(φ)` is in a non-redundant atom `χ` with `Uᶜ(χ) ⊆ Uᶜ(φ)`. The join is then over the set
  `{χ ∈ NR(M) : Uᶜ(χ) ⊆ Uᶜ(φ)}`.

No choice is used in this file.
-/
module

public import InfiniteAtomizedSemilattices.IASRedundancy
public import InfiniteAtomizedSemilattices.IASFullCrossing
public import InfiniteAtomizedSemilattices.IASPinned

/-!
# IASLean §4 — finite atoms, atomization by non-redundant atoms (Def 4.14 – Cor 4.17)

* **Def 4.14**: `φ.Uc.Finite`, `φ.Uc.Infinite`, `φ.Ucᶜ.Finite`, `φ.Ucᶜ.Infinite`.
* `exists_nonRedundantM_component`, `finite_mem_omega_isJoinOf_nonRedundantM` — the process
  of the proof of Prop 4.15: a finite atom of `Ω(M)` is a join of non-redundant atoms.
* `nr_atomizes_of_forall_isJoinOf` — Prop 4.1 for `B = NR(M)`, carrier-free.
* `prop_4_15_theory` — **Prop 4.15**, carrier-free.
* `fullCross_finite`, `crossList_finite`, `cor_4_16_theory` — **Cor 4.16**, carrier-free.
* `singletonAtoms` and its lemmas, `crossList_spawns`, `cor_4_17_crossList` — **Cor 4.17**,
  carrier-free.
* `Presentation.isJoinOf_nrM_of_finite`, `Presentation.prop_4_15` — **Prop 4.15**;
  `Presentation.cor_4_16` — **Cor 4.16**; `Presentation.cor_4_17` — **Cor 4.17**;
  `Presentation.isLeastAtomization_nwrM_of_isFreest_of_isComplete` — the prose after it.
-/

@[expose] public section

universe u v w

variable {C : Type u}

/-!
## The process of the proof of Prop 4.15
-/

/-- `exists_nonRedundantM_component` with a bound `n` on `|Uᶜ(φ)|`, for the induction. -/
theorem exists_nonRedundantM_component_bounded {T : TermSet C}
    {A : Set (Atom C)} :
    ∀ n : ℕ, ∀ φ : Atom C, φ ∈ Omega T A → ∀ hfin : φ.Uc.Finite,
      hfin.toFinset.card ≤ n → ∀ c ∈ φ.Uc,
      ∃ χ, NonRedundantM T A χ ∧ χ.Uc ⊆ φ.Uc ∧ c ∈ χ.Uc := by
  intro n
  induction n with
  | zero =>
    intro φ _ hfin hle c hc
    -- a nonempty finite set has positive card — vacuous case
    have hpos : 0 < hfin.toFinset.card :=
      Finset.card_pos.mpr ⟨c, hfin.mem_toFinset.mpr hc⟩
    exact absurd (Nat.lt_of_lt_of_le hpos hle) (Nat.lt_irrefl 0)
  | succ n ih =>
    intro φ hφ hfin hle c hc
    by_cases hred : RedundantM T A φ
    · -- descend through a strict component (Reducible.exists_component)
      obtain ⟨ψ, hψΩ, hψne, hψss, hcψ⟩ :=
        Reducible.exists_component hred hc
      have hψsub : ψ.Uc ⊆ φ.Uc := (Set.ssubset_iff_subset_ne.mp hψss).1
      have hψfin : ψ.Uc.Finite := hfin.subset hψsub
      have hcardlt : hψfin.toFinset.card < hfin.toFinset.card :=
        Finset.card_lt_card
          (Set.Finite.toFinset_ssubset_toFinset.mpr hψss)
      have hψle : hψfin.toFinset.card ≤ n :=
        Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hcardlt hle)
      obtain ⟨χ, hχNR, hχsub, hcχ⟩ := ih ψ hψΩ hψfin hψle c hcψ
      exact ⟨χ, hχNR, hχsub.trans hψsub, hcχ⟩
    · -- `φ` itself is non-redundant
      exact ⟨φ, ⟨hφ, hred⟩, Set.Subset.refl _, hc⟩

/-- The process of the proof of Prop 4.15: every constant of a finite atom `φ ∈ Ω(M)` is
in an atom `χ` non-redundant with `M` with `Uᶜ(χ) ⊆ Uᶜ(φ)`. "If `φ` is redundant, we can
write it as a join of atoms different from `φ` … Otherwise, we can perform the same step
with the redundant `ψ_i`. Since all the involved atoms are finite, this process must finish
in a finite number of steps": each constant of a redundant atom is in an atom of the join,
whose upper constant segment is strictly smaller (`Reducible.exists_component`). -/
theorem exists_nonRedundantM_component {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (hφ : φ ∈ Omega T A) (hfin : φ.Uc.Finite) {c : C}
    (hc : c ∈ φ.Uc) :
    ∃ χ, NonRedundantM T A χ ∧ χ.Uc ⊆ φ.Uc ∧ c ∈ χ.Uc :=
  exists_nonRedundantM_component_bounded hfin.toFinset.card φ hφ hfin
    (Nat.le_refl _) c hc

/-- Proof of Prop 4.15: a finite atom `φ ∈ Ω(M)` "can be written as a join of atoms
non-redundant with `M`", the atoms `χ ∈ NR(M)` with `Uᶜ(χ) ⊆ Uᶜ(φ)`. A non-redundant `φ` is
the join of itself. -/
theorem finite_mem_omega_isJoinOf_nonRedundantM {T : TermSet C}
    {A : Set (Atom C)} {φ : Atom C} (hφ : φ ∈ Omega T A)
    (hfin : φ.Uc.Finite) : IsJoinOfAtoms φ (NRSetM T A) := by
  refine ⟨{χ ∈ NRSetM T A | χ.Uc ⊆ φ.Uc}, ?_, ?_⟩
  · rintro χ ⟨hχNR, -⟩
    exact hχNR
  · apply Set.Subset.antisymm
    · intro c hc
      obtain ⟨χ, hχNR, hχsub, hcχ⟩ := exists_nonRedundantM_component hφ hfin hc
      have hmem : χ ∈ {χ' ∈ NRSetM T A | χ'.Uc ⊆ φ.Uc} := ⟨hχNR, hχsub⟩
      exact Set.mem_biUnion hmem hcχ
    · intro c hc
      obtain ⟨χ, hχmem, hcχ⟩ := Set.mem_iUnion₂.mp hc
      obtain ⟨-, hsub⟩ := hχmem
      exact hsub hcχ

/-!
## Prop 4.1 for `B = NR(M)`, carrier-free
-/

/-- Prop 4.1 for `B = NR(M)`, carrier-free: if every atom of `A` is a join of atoms of
`NR(M)`, then `NR(M)` has the positive theory of `A`, and satisfies (AS6) if `A` does. If
`φ ∈ A` discriminates `r`, a constant of `r_L` is in `Uᶜ(φ)`, hence in `Uᶜ(χ)` for an atom
`χ ∈ NR(M)` of the join, and `χ` discriminates `r`, as `Uᶜ(χ) ⊆ Uᶜ(φ)`. For a set `B` in
general: `prop_4_1_general` (IASRemovability). -/
theorem nr_atomizes_of_forall_isJoinOf {T : TermSet C} {A : Set (Atom C)}
    (h : ∀ φ ∈ A, IsJoinOfAtoms φ (NRSetM T A)) :
    posTh T (NRSetM T A) = posTh T A ∧
      (Spawns T A → Spawns T (NRSetM T A)) := by
  have hNRΩ : NRSetM T A ⊆ Omega T A := fun χ hχ => hχ.1
  constructor
  · apply Set.Subset.antisymm
    · -- an atom of `A` discriminating `r` gives an atom of `NR(M)` discriminating `r`
      rintro r ⟨hdup, hord⟩
      refine ⟨hdup, ?_⟩
      intro φ hφA hlo
      obtain ⟨c, hcr, hcU⟩ := hlo
      obtain ⟨χ, hχNR, hχsub, hcχ⟩ := (h φ hφA).exists_component hcU
      exact Atom.loSet_mono_Uc hχsub (hord χ hχNR ⟨c, hcr, hcχ⟩)
    · -- `NR(M) ⊆ Ω(M)`, and `Ω(M)` has the positive theory of `A`
      have h1 := posTh_anti hNRΩ T
      rwa [posTh_Omega] at h1
  · intro hsp X hX
    obtain ⟨φ, hφA, hφlo⟩ := hsp X hX
    obtain ⟨c, hcX, hcU⟩ := hφlo
    obtain ⟨χ, hχNR, -, hcχ⟩ := (h φ hφA).exists_component hcU
    exact ⟨χ, hχNR, c, hcX, hcχ⟩

/-!
## Prop 4.15, carrier-free
-/

/-- **Prop 4.15**, carrier-free: if every atom of `A` is finite, `NR(M)` has the positive
theory of `A`, and satisfies (AS6) if `A` does. -/
theorem prop_4_15_theory (T : TermSet C) {A : Set (Atom C)}
    (hfin : ∀ φ ∈ A, φ.Uc.Finite) :
    posTh T (NRSetM T A) = posTh T A ∧
      (Spawns T A → Spawns T (NRSetM T A)) :=
  nr_atomizes_of_forall_isJoinOf fun φ hφA =>
    finite_mem_omega_isJoinOf_nonRedundantM (subset_Omega T A hφA)
      (hfin φ hφA)

/-!
## Cor 4.16, carrier-free
-/

/-- Proof of Cor 4.16: "since the atoms of `A` are finite, so are the atoms in
`A ∖ dis_M(r)`. On the other hand, the atoms in `dis_M(r) ▽ L^a_M(r_R)` are the join of two
atoms in `A`, so they again must be finite". -/
theorem fullCross_finite {A : Set (Atom C)}
    (hfin : ∀ φ ∈ A, φ.Uc.Finite) (r : Duple C) :
    ∀ χ ∈ fullCross A r, χ.Uc.Finite := by
  rintro χ (hsurv | hjoin)
  · exact hfin χ hsurv.1
  · obtain ⟨φ, hφ, ψ, hψ, rfl⟩ := mem_joinSet.mp hjoin
    rw [Atom.join_Uc]
    exact (hfin φ (dis_subset A r hφ)).union (hfin ψ hψ.1)

/-- The atoms stay finite after the full crossings of a list of duples. -/
theorem crossList_finite {A : Set (Atom C)}
    (hfin : ∀ φ ∈ A, φ.Uc.Finite) (R : List (Duple C)) :
    ∀ χ ∈ crossList A R, χ.Uc.Finite := by
  induction R generalizing A with
  | nil => exact hfin
  | cons r R ih =>
    rw [crossList_cons]
    exact ih (fullCross_finite hfin r)

/-- **Cor 4.16**, carrier-free: if every atom of `A` is finite, so is every atom of the
full crossing of `r` in `A`, and the atoms non-redundant with `□_r M` have its positive
theory, and satisfy (AS6) if the full crossing does. -/
theorem cor_4_16_theory (T : TermSet C) {A : Set (Atom C)}
    (hfin : ∀ φ ∈ A, φ.Uc.Finite) (r : Duple C) :
    (∀ χ ∈ fullCross A r, χ.Uc.Finite) ∧
      posTh T (NRSetM T (fullCross A r)) = posTh T (fullCross A r) ∧
      (Spawns T (fullCross A r) → Spawns T (NRSetM T (fullCross A r))) := by
  have hfc := fullCross_finite hfin r
  have h14 := prop_4_15_theory T hfc
  exact ⟨hfc, h14.1, h14.2⟩

/-!
## Cor 4.17, carrier-free
-/

/-- The atoms `ψ_c :< {c}`, `c ∈ C`: the atomization of `F_{C;T}(∅)` of Prop 2.18. -/
def singletonAtoms (C : Type u) : Set (Atom C) := Set.range Atom.single

/-- The order induced by the atoms `ψ_c` is the inclusion of sets of constants: `s ≤ t`
if and only if `C(s) ⊆ C(t)` (Rem 2.11). -/
theorem atOrder_singletonAtoms_iff (X Y : Set C) :
    atOrder (singletonAtoms C) X Y ↔ X ⊆ Y := by
  constructor
  · intro h c hc
    have hfire := h (Atom.single c) (Set.mem_range_self c)
      ((Atom.single_loSet c X).mpr hc)
    exact (Atom.single_loSet c Y).mp hfire
  · intro h φ hφ hlo
    obtain ⟨c, rfl⟩ := hφ
    exact (Atom.single_loSet c Y).mpr (h ((Atom.single_loSet c X).mp hlo))

/-- The atoms `ψ_c` satisfy (AS6) for every set of terms: a term has a constant `c`, and
`ψ_c` is below it. -/
theorem spawns_singletonAtoms (T : TermSet C) :
    Spawns T (singletonAtoms C) := by
  intro X hX
  obtain ⟨c, hc⟩ := T.nonempty_of_mem hX
  exact ⟨Atom.single c, Set.mem_range_self c,
    (Atom.single_loSet c X).mpr hc⟩

/-- The atoms `ψ_c` atomize the freest model of the empty theory, `F_{C;T}(∅)`
(Prop 2.18): their positive duples, the `(s, t)` with `C(s) ⊆ C(t)`, are positive for every
set of atoms. -/
theorem isFreest_empty_singletonAtoms (T : TermSet C) :
    IsFreest T ∅ (singletonAtoms C) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    exact False.elim hd
  · intro B _ r hr
    exact ⟨hr.1,
      atOrder_of_subset B ((atOrder_singletonAtoms_iff r.1 r.2).mp hr.2)⟩

/-- (AS6) is kept by the full crossings of a list of duples of `T`. -/
theorem crossList_spawns {T : TermSet C} {A : Set (Atom C)}
    {R : List (Duple C)} (hsp : Spawns T A)
    (hR : ∀ r ∈ R, IsDupleOf T r) : Spawns T (crossList A R) := by
  induction R generalizing A with
  | nil => exact hsp
  | cons r R ih =>
    have hr2 : T.mem r.2 := (hR r List.mem_cons_self).2
    have hRtail : ∀ d ∈ R, IsDupleOf T d := fun d hd =>
      hR d (List.mem_cons_of_mem r hd)
    rw [crossList_cons]
    exact ih (fullCross_spawns hsp hr2) hRtail

/-- **Cor 4.17**, carrier-free: for a list `R = [r₁, …, r_n]` of duples of `T`, the set
of atoms obtained from the atoms `ψ_c` by the full crossings of `r₁, …, r_n` consists of
finite atoms, atomizes the freest model of `R⁺` (Def 3.12), and its non-redundant atoms have
its positive theory and satisfy (AS6).

As in the paper: "`F_{C;T}(∅)` admits an atomization consisting exclusively of finite atoms"
(Prop 2.18); "by Theorem 3.13 applied as in the proof of Corollary 3.15,
`□_{r_n} ⋯ □_{r_1} F_{C;T}(∅) = F_{C;T}(R)`. By Corollary 4.16, applied `n` times,
`F_{C;T}(R)` is atomized by a set of finite atoms, and hence by its non-redundant atoms,
Proposition 4.15". -/
theorem cor_4_17_crossList {T : TermSet C} (R : List (Duple C))
    (hR : ∀ r ∈ R, IsDupleOf T r) :
    (∀ χ ∈ crossList (singletonAtoms C) R, χ.Uc.Finite) ∧
      IsFreest T {d | d ∈ R} (crossList (singletonAtoms C) R) ∧
      posTh T (NRSetM T (crossList (singletonAtoms C) R)) =
        posTh T (crossList (singletonAtoms C) R) ∧
      Spawns T (NRSetM T (crossList (singletonAtoms C) R)) := by
  have hfin0 : ∀ φ ∈ singletonAtoms C, φ.Uc.Finite := by
    rintro φ ⟨c, rfl⟩
    rw [Atom.single_Uc]
    exact Set.finite_singleton c
  have hallfin := crossList_finite hfin0 R
  have hfr : IsFreest T ({d : Duple C | d ∈ R} ∪ ∅)
      (crossList (singletonAtoms C) R) :=
    IsFreest.union_posTh_trans (isFreest_empty_singletonAtoms T)
      (crossList_isFreest hR)
  rw [Set.union_empty] at hfr
  have h14 := prop_4_15_theory T hallfin
  exact ⟨hallfin, hfr, h14.1,
    h14.2 (crossList_spawns (spawns_singletonAtoms T) hR)⟩

/-!
# Prop 4.15, Cor 4.16 and Cor 4.17 for a presented semilattice
-/

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-- Proof of Prop 4.15: a finite atom compatible with `M` "can be written as a join of
atoms non-redundant with `M`". -/
theorem isJoinOf_nrM_of_finite (P : Presentation C M) {φ : Atom C} (hφ : φ ∈ P.Omega)
    (hfin : φ.Uc.Finite) : IsJoinOfAtoms φ P.NRM := by
  have hφ' : φ ∈ _root_.Omega P.T P.Omega := by
    rw [← P.atomizes_Omega.Omega_eq]
    exact hφ
  have h := finite_mem_omega_isJoinOf_nonRedundantM hφ' hfin
  rw [← nrM_eq P.atomizes_Omega] at h
  exact h
/-- **Prop 4.15** · `\label{proposition:finite_constant_segments_non_redundant}`. "Let
`M` be a semilattice. Assume that `M` can be atomized by a set of finite atoms `A`. Then `M`
is atomized by `NR(M)`." As in the paper: "every atom in an atomization of `M` is in `NR(M)`
or can be written as a join of atoms in `NR(M)`, which in particular implies that `NR(M)` is
an atomization for `M`, Proposition 4.1". -/
theorem prop_4_15 {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A)
    (hfin : ∀ φ ∈ A, φ.Uc.Finite) : Atomizes P P.NRM :=
  prop_4_1_general h (fun _ hμ => irrSet_subset P.Omega hμ)
    (fun φ hφA => P.isJoinOf_nrM_of_finite (h.subset_Omega hφA) (hfin φ hφA))
/-- **Cor 4.16** · `\label{corollary:finite-implies-finite-after-crossing}`. "Let `M` be
a semilattice atomized by a set of finite atoms `A`. Let `r` be a duple of `M`. Then `□_r M`
can also be atomized by a set of finite atoms. In particular, it is atomized by
`NR(□_r M)`." Here `□_r M` is a semilattice `Q` atomized by the full crossing of `r` in `A`
(Def 3.10). As in the paper: the atoms of the full crossing are atoms of `A` or joins of two
atoms of `A`, hence finite; then Prop 4.15. -/
theorem cor_4_16 {P : Presentation C M} {A : Set (Atom C)} (_h : Atomizes P A)
    (hfin : ∀ φ ∈ A, φ.Uc.Finite) {r : Duple C} (_hr : IsDupleOf P.T r)
    {N : Type w} [SemilatticeSup N] {Q : Presentation C N}
    (hQ : Atomizes Q (fullCross A r)) :
    (∀ χ ∈ fullCross A r, χ.Uc.Finite) ∧ Atomizes Q Q.NRM :=
  ⟨fullCross_finite hfin r, prop_4_15 hQ (fullCross_finite hfin r)⟩

/-- **Cor 4.17** · `\label{corollary:finite_theory_non_redundant}`. "Let `C` be a set of
constants, `T` a set of terms over `C` and `R` a finite set of duples of `T`. Then
`F_{C;T}(R)` is atomized by its non-redundant atoms." `R` is a list, and `F_{C;T}(R)` a
semilattice with terms `T` atomized by a set of atoms `A` that atomizes the freest model of
`R⁺` (Def 3.12). -/
theorem cor_4_17 {P : Presentation C M} (R : List (Duple C))
    (hR : ∀ r ∈ R, IsDupleOf P.T r) {A : Set (Atom C)} (h : Atomizes P A)
    (hA : IsFreest P.T {d | d ∈ R} A) : Atomizes P P.NRM := by
  have h22 := cor_4_17_crossList (T := P.T) R hR
  have hposeq : _root_.posTh P.T (crossList (singletonAtoms C) R) = _root_.posTh P.T A :=
    IsFreest.posTh_eq h22.2.1 hA
  have hcross : Atomizes P (crossList (singletonAtoms C) R) :=
    atomizes_iff_posTh_eq.mpr
      ⟨h.posTh_eq.trans hposeq.symm, crossList_spawns (spawns_singletonAtoms P.T) hR⟩
  exact prop_4_15 hcross h22.1
/-- Prose after Cor 4.17: "in the case of complete models, this equivalently tells us
that the model is atomized by its non-weakly-redundant atoms, which then form its least
atomization, Corollary 4.10". -/
theorem isLeastAtomization_nwrM_of_isFreest_of_isComplete [Nonempty C] {P : Presentation C M}
    (hT : P.T.IsComplete) (R : List (Duple C)) (hR : ∀ r ∈ R, IsDupleOf P.T r)
    {A : Set (Atom C)} (h : Atomizes P A) (hA : IsFreest P.T {d | d ∈ R} A) :
    P.IsLeastAtomization P.NWRM := by
  have hnr : Atomizes P P.NRM := cor_4_17 R hR h hA
  rw [nrM_eq_nwrM_of_isComplete hT] at hnr
  exact ⟨hnr, fun _ hB => cor_4_10_subset hB⟩
end Presentation
