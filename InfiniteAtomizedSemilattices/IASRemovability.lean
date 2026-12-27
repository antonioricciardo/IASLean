/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASRemovability.lean — atoms that can be removed from an atomization, and the sets of
Def 4.7 for a presented semilattice (paper §4).

Formalizes, for a presented semilattice: Prop 4.1 (`proposition:atom_join_right_to_left`),
Thm 4.6 (`theorem:weakly_redundant_removable`), Def 4.7 (`R(M)`, `NR(M)`, `WR(M)`,
`NWR(M)`), the prose after Def 4.7 on the zero atom, Lem 4.8
(`lemma:redundant_implies_in_model`), Prop 4.9, Cor 4.10
(`corollary:every_atomization_contains_non-weekly_redundant`), Prop 4.11 (1) and Prop 4.18
(`proposition:compatible_atoms_decomposition`).

Design choices:
* "`A` atomizes `M`" is `Atomizes P A`. "`A ∖ {φ}` and `A ∪ {φ}` both atomize `M`"
  (Prop 4.1, Thms 4.3 and 4.6) is the predicate `Removable P A φ`; `RemSet`, `RemM` and
  `NRemM` are the corresponding sets, for `A` and for `Ω(M)`. By Thm 4.6, `RemM = WR(M)` and
  `NRemM = NWR(M)` (`wrM_eq_remM`, `nwrM_eq_nremM`); several proofs go through them.
* The sets of Def 4.7 are those of `Ω(M)` (`P.RM := RdcSet P.Omega`, …), related to the
  carrier-free sets of `(T, A)` under an atomization by `rM_eq`, `nrM_eq`, `wrM_eq`,
  `nwrM_eq`. `WRDM` and `NWRDM` are the sets of the first condition of weak redundancy alone.
* The carrier-free lemmas of IASPinningTerms and IASRedundancy do the work, through
  `removable_iff_of_atomizes` and `atomizes_iff_posTh_eq`.
* `[Nonempty C]` is assumed wherever `⊖_C` appears.

The file uses Thm 3.19 and Lem 3.18 (IASCrossingSets).
-/
module

public import InfiniteAtomizedSemilattices.IASRedundancy
public import InfiniteAtomizedSemilattices.IASCrossingSets

/-!
# IASLean §4 — removing atoms from an atomization (Prop 4.1, Thm 4.6 – Prop 4.11,
Prop 4.18)

* `Atomizes.of_subset_of_subset_Omega` — prose after Def 2.16.
* `Presentation.Removable`, `RemSet`, `RemM`, `NRemM` — "`A ∖ {φ}` and `A ∪ {φ}` both
  atomize `M`"; `removable_iff_of_atomizes`.
* `RM`, `NRM`, `WRM`, `NWRM` — **Def 4.7** for a presented semilattice; `WRDM`, `NWRDM` —
  the first condition alone.
* The zero atom (prose after Def 4.7): `zero_reducible_iff_cover`,
  `zero_removable_iff_reducible`, `zero_mem_NRM_iff_exists_least`,
  `zero_weaklyRedundant_iff_reducible`, `zero_mem_WRM_iff_mem_RM`.
* `prop_4_1`, `prop_4_1_general` — **Prop 4.1**.
* `thm_4_6` — **Thm 4.6**; `removable_iff_weaklyRedundant`, `wrM_eq_remM`, `nwrM_eq_nremM`;
  `removable_iff_wrDiscr` (for `φ ≠ ⊖_C`, the first condition).
* `lem_4_8` — **Lem 4.8**; `prop_4_9` — **Prop 4.9**.
* `cor_4_10`, `cor_4_10_subset`, `cor_4_10_least` — **Cor 4.10**; `IsLeastAtomization`; the
  engines `nremM_subset_of_atomizes`, `nremM_eq_sInter_atomizations`.
* `prop_4_11_1` — **Prop 4.11 (1)**; `prop_4_18_1`, `prop_4_18_2` — **Prop 4.18**.
-/

@[expose] public section

universe u v

variable {C : Type u}

/-- Prose after Def 2.16: "if `A` atomizes `M` and `A ⊆ B ⊆ Ω(M)`, then `B` atomizes
`M`". -/
theorem Atomizes.of_subset_of_subset_Omega {M : Type v} [SemilatticeSup M]
    {P : Presentation C M} {A B : Set (Atom C)}
    (h : Atomizes P A) (hAB : A ⊆ B) (hB : B ⊆ P.Omega) : Atomizes P B := by
  have h' := h.union_of_subset_Omega hB
  rwa [Set.union_eq_right.mpr hAB] at h'

/-!
## Removing an atom from an atomization; the sets of Def 4.7
-/

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-- Prose after Prop 2.20: `⊖_C` "discriminates no duple, so it is compatible with every
semilattice over `C`". -/
theorem zero_mem_Omega [Nonempty C] (P : Presentation C M) : Atom.zero C ∈ P.Omega :=
  P.zero_compatible

/-- "The sets `A ∖ {φ}` and `A ∪ {φ}` both atomize `M`" (Prop 4.1, Thm 4.3, Thm 4.6).
The paper says it of an atomization `A` of `M`; the statements below carry `Atomizes P A`
where the paper does. -/
def Removable (P : Presentation C M) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  Atomizes P (A \ {φ}) ∧ Atomizes P (insert φ A)

/-- The atoms `φ` such that `A ∖ {φ}` and `A ∪ {φ}` both atomize `M`. -/
def RemSet (P : Presentation C M) (A : Set (Atom C)) : Set (Atom C) :=
  {φ | P.Removable A φ}

@[simp] theorem mem_RemSet {P : Presentation C M} {A : Set (Atom C)} {φ : Atom C} :
    φ ∈ P.RemSet A ↔ P.Removable A φ := Iff.rfl

/-- **Def 4.7**: `R(M)`, the set of atoms redundant with `M`, for a presented semilattice. -/
def RM (P : Presentation C M) : Set (Atom C) := RdcSet P.Omega

/-- **Def 4.7**: `NR(M)`, the set of atoms non-redundant with `M`. -/
def NRM (P : Presentation C M) : Set (Atom C) := IrrSet P.Omega

/-- `RemSet` for the atomization `Ω(M)` (Thm 3.19). By Thm 4.6 it is `WR(M)`
(`wrM_eq_remM`). -/
def RemM (P : Presentation C M) : Set (Atom C) := P.RemSet P.Omega

/-- The atoms `φ ∈ Ω(M)` such that `Ω(M) ∖ {φ}` does not atomize `M`. By Thm 4.6 it is
`NWR(M)` (`nwrM_eq_nremM`). -/
def NRemM (P : Presentation C M) : Set (Atom C) := P.Omega \ P.RemM

/-- The atoms satisfying the first condition of weak redundancy with `M`. -/
def WRDM (P : Presentation C M) : Set (Atom C) := WRDSet P.T P.Omega

/-- The atoms of `Ω(M)` for which the first condition of weak redundancy with `M` fails. -/
def NWRDM (P : Presentation C M) : Set (Atom C) := P.Omega \ P.WRDM

theorem mem_NRemM {P : Presentation C M} {φ : Atom C} :
    φ ∈ P.NRemM ↔ φ ∈ P.Omega ∧ ¬ P.Removable P.Omega φ := Iff.rfl

theorem mem_NWRDM {P : Presentation C M} {φ : Atom C} :
    φ ∈ P.NWRDM ↔ φ ∈ P.Omega ∧ ¬ WRDiscr P.T P.Omega φ := Iff.rfl

/-- Under an atomization `A`, `R(M)` is the carrier-free set of `(T, A)`. -/
theorem rM_eq {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A) :
    P.RM = RSetM P.T A := by
  show RdcSet P.Omega = RSetM P.T A
  rw [h.Omega_eq, rSetM_eq]

/-- Under an atomization `A`, `NR(M)` is the carrier-free set of `(T, A)`. -/
theorem nrM_eq {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A) :
    P.NRM = NRSetM P.T A := by
  show IrrSet P.Omega = NRSetM P.T A
  rw [h.Omega_eq, nrSetM_eq]

/-- For an atomization `A` of `M`: `A ∖ {φ}` and `A ∪ {φ}` both atomize `M` if and only
if both have the positive theory of `A` and `A ∖ {φ}` satisfies (AS6). This is the form of
the carrier-free lemmas of IASPinningTerms. -/
theorem removable_iff_of_atomizes {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) (φ : Atom C) :
    P.Removable A φ ↔
      (_root_.posTh P.T (A \ {φ}) = _root_.posTh P.T A ∧
        _root_.posTh P.T (insert φ A) = _root_.posTh P.T A) ∧
        Spawns P.T (A \ {φ}) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.posTh_eq.symm.trans h.posTh_eq, h2.posTh_eq.symm.trans h.posTh_eq⟩,
      h1.as6⟩
  · rintro ⟨⟨hd, hi⟩, hsp⟩
    exact ⟨atomizes_iff_posTh_eq.mpr ⟨h.posTh_eq.trans hd.symm, hsp⟩,
      atomizes_iff_posTh_eq.mpr
        ⟨h.posTh_eq.trans hi.symm, h.as6.mono (Set.subset_insert φ A)⟩⟩

end Presentation

/-!
## The zero atom (prose after Def 4.7)
-/

/-- Prose after Def 4.7: `⊖_C` is a union of atoms of `A` different from `⊖_C` if and
only if the upper constant segments of the atoms of `A` other than `⊖_C` cover `C`. -/
theorem zero_reducible_iff_cover [Nonempty C] (A : Set (Atom C)) :
    Reducible (Atom.zero C) A ↔ (⋃ ψ ∈ A \ {Atom.zero C}, ψ.Uc) = Set.univ := by
  constructor
  · rintro ⟨S, hS, hUc⟩
    rw [Atom.zero_Uc] at hUc
    apply Set.eq_univ_of_forall
    intro c
    have hc : c ∈ ⋃ ψ ∈ S, ψ.Uc := by
      rw [← hUc]
      exact Set.mem_univ c
    obtain ⟨ψ, hψS, hcψ⟩ := Set.mem_iUnion₂.mp hc
    exact Set.mem_biUnion (hS hψS) hcψ
  · intro h
    refine ⟨A \ {Atom.zero C}, fun _ hx => hx, ?_⟩
    rw [Atom.zero_Uc]
    exact h.symm

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-- Thm 4.3 for `φ = ⊖_C`, in every semilattice: if `A` atomizes `M`, `A ∖ {⊖_C}` and
`A ∪ {⊖_C}` both atomize `M` if and only if `⊖_C` is a union of atoms of `A` different from
`⊖_C`. Proof of Thm 4.3: "(AS6) for `A ∖ {φ}` and (AS4) give that every constant is in the
upper constant segment of some atom of `A ∖ {⊖_C}`, so `⊖_C` is the union of the atoms of
`A ∖ {⊖_C}`"; the converse is Prop 4.1. -/
theorem zero_removable_iff_reducible [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) :
    P.Removable A (Atom.zero C) ↔ Reducible (Atom.zero C) A := by
  have hcrit : RemovabilityCriterion P.T A (Atom.zero C) := by
    intro c _ X hX hXsub
    exfalso
    obtain ⟨d, hd⟩ := P.T.nonempty_of_mem hX
    have hd' := hXsub hd
    rw [Atom.zero_Uc] at hd'
    exact hd' (Set.mem_univ d)
  have hth := (posTh_diff_insert_iff_criterion P.T A (Atom.zero C)).mpr hcrit
  rw [removable_iff_of_atomizes h (Atom.zero C), zero_reducible_iff_cover A,
    ← spawns_iff_biUnion_Uc_eq_univ P.T]
  exact ⟨fun h' => h'.2, fun hsp => ⟨hth, hsp⟩⟩

/-- `⊖_C` is non-redundant with `M` if and only if some constant is in the upper
constant segment of no atom of `Ω(M)` other than `⊖_C`. -/
theorem zero_nonRedundant_iff_exists_const [Nonempty C] (P : Presentation C M) :
    Atom.zero C ∈ IrrSet P.Omega ↔
      ∃ c : C, ∀ ψ ∈ P.Omega \ {Atom.zero C}, c ∉ ψ.Uc := by
  rw [mem_IrrSet, zero_reducible_iff_cover]
  constructor
  · rintro ⟨-, hne⟩
    by_contra hcon
    apply hne
    apply Set.eq_univ_of_forall
    intro c
    by_contra hc
    apply hcon
    exact ⟨c, fun ψ hψ hcψ => hc (Set.mem_biUnion hψ hcψ)⟩
  · rintro ⟨c, hc⟩
    refine ⟨P.zero_mem_Omega, fun heq => ?_⟩
    have hc' : c ∈ ⋃ ψ ∈ P.Omega \ {Atom.zero C}, ψ.Uc := by
      rw [heq]
      exact Set.mem_univ c
    obtain ⟨ψ, hψ, hcψ⟩ := Set.mem_iUnion₂.mp hc'
    exact hc ψ hψ hcψ

/-- Prose after Def 4.7: `⊖_C` is redundant with `M` "if and only if `M` has no least
element"; here, `⊖_C ∈ NR(M)` if and only if `M` has a least element.

As in the paper: "a least element of `M`, if it exists, is the value of a constant"; "if a
constant `c` is not a least element of `M`, there is a duple `(c, t)` negative in `M`, and an
atom of `Ω(M)` discriminating it is lower than `c` and different from `⊖_C`"; "if `c` is a
least element of `M`, an atom `φ ≠ ⊖_C` with `φ < c` discriminates the positive duple
`(c, d)` for any constant `d ∉ Uᶜ(φ)`, so it is not compatible with `M`". -/
theorem zero_mem_NRM_iff_exists_least [Nonempty C] (P : Presentation C M) :
    Atom.zero C ∈ P.NRM ↔ ∃ b : M, ∀ x : M, b ≤ x := by
  show Atom.zero C ∈ IrrSet P.Omega ↔ _
  rw [P.zero_nonRedundant_iff_exists_const]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨P.constM c, ?_⟩
    intro x
    obtain ⟨t, rfl⟩ := P.nu_surjective x
    obtain ⟨d, hd⟩ := t.constants_nonempty
    refine le_trans ?_ (P.prop_2_14_1 t hd)
    by_contra hlt
    -- `(c, d)` is negative in `M`
    have hneg : (({c}, {d}) : Duple C) ∈ P.negTh :=
      ⟨⟨P.T.singleton_mem c, P.T.singleton_mem d⟩, fun hpos => by
        obtain ⟨_, _, hle⟩ := hpos
        exact hlt hle⟩
    obtain ⟨ψ, hψΩ, hψd⟩ := P.lem_3_18 hneg
    have hψΩ' : ψ ∈ P.Omega := hψΩ
    have hcψ : c ∈ ψ.Uc := (Atom.loSet_singleton ψ c).mp hψd.1
    have hdψ : d ∉ ψ.Uc := fun hdψ => hψd.2 ((Atom.loSet_singleton ψ d).mpr hdψ)
    have hψne : ψ ≠ Atom.zero C := by
      intro hEq
      apply hdψ
      rw [hEq, Atom.zero_Uc]
      exact Set.mem_univ d
    exact hc ψ (mem_diff_singleton_of_ne hψΩ' hψne) hcψ
  · rintro ⟨b, hb⟩
    obtain ⟨t, ht⟩ := P.nu_surjective b
    obtain ⟨d, hd⟩ := t.constants_nonempty
    refine ⟨d, fun ψ hψ hdψ => ?_⟩
    have hψΩ : ψ ∈ P.Omega := mem_of_mem_diff_singleton hψ
    have hψne : ψ ≠ Atom.zero C := ne_of_mem_diff_singleton hψ
    have hUne : ψ.Uc ≠ Set.univ :=
      fun hEq => hψne (Atom.ext (hEq.trans Atom.zero_Uc.symm))
    obtain ⟨e, he⟩ : ∃ e, e ∉ ψ.Uc := by
      by_contra hcon
      apply hUne
      apply Set.eq_univ_of_forall
      intro e
      by_contra he
      exact hcon ⟨e, he⟩
    -- `(d, e)` is positive in `M`: `ν(d) ≤ ν(t) = b ≤ ν(e)`
    have hle : P.constM d ≤ P.constM e :=
      calc P.constM d ≤ P.nu t := P.prop_2_14_1 t hd
        _ = b := ht
        _ ≤ P.constM e := hb _
    have hpos : (({d}, {e}) : Duple C) ∈ P.posTh :=
      ⟨P.T.singleton_mem d, P.T.singleton_mem e, hle⟩
    have hcomp : Compatible P.posTh ψ := hψΩ
    have hfire : ψ.loSet {e} := hcomp _ hpos ((Atom.loSet_singleton ψ d).mpr hdψ)
    exact he ((Atom.loSet_singleton ψ e).mp hfire)

/-!
## Prop 4.1
-/

/-- **Prop 4.1** · `\label{proposition:atom_join_right_to_left}`, second statement: "if
`B ⊆ Ω(M)` is a set of atoms such that every atom of `A` is a union of atoms of `B`, then `B`
atomizes `M`" (carrier-free: `atomizes_of_forall_isJoinOf`). -/
theorem prop_4_1_general {P : Presentation C M} {A B : Set (Atom C)} (h : Atomizes P A)
    (hB : B ⊆ P.Omega) (hjoin : ∀ φ ∈ A, IsJoinOfAtoms φ B) : Atomizes P B := by
  have hB' : B ⊆ _root_.Omega P.T A := by
    rw [← h.Omega_eq]
    exact hB
  obtain ⟨hpos, hsp⟩ := atomizes_of_forall_isJoinOf hB' hjoin
  exact atomizes_iff_posTh_eq.mpr ⟨h.posTh_eq.trans hpos.symm, hsp h.as6⟩

/-- **Prop 4.1** · `\label{proposition:atom_join_right_to_left}`, first statement: "if an
atom `φ` is a union of atoms of `A` different from `φ`, both `A ∖ {φ}` and `A ∪ {φ}` atomize
`M`" (carrier-free: `prop_4_1_theory`). -/
theorem prop_4_1 {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) : RdcSet A ⊆ P.RemSet A := by
  intro φ hφ
  have hr := prop_4_1_theory hφ P.T
  exact (removable_iff_of_atomizes h φ).mpr ⟨⟨hr.1, hr.2.1⟩, hr.2.2 h.as6⟩

/-- A union of atoms of an atomization `A` different from `φ` is redundant with `M`,
since `A ⊆ Ω(M)`. -/
theorem rdcSet_subset_rM {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) : RdcSet A ⊆ P.RM :=
  rdcSet_mono h.subset_Omega

/-- Prop 4.1 for `A = Ω(M)`: a redundant atom `φ` can be removed, that is,
`Ω(M) ∖ {φ}` atomizes `M`. -/
theorem rM_subset_remM (P : Presentation C M) : P.RM ⊆ P.RemM :=
  prop_4_1 P.atomizes_Omega

/-- If `Ω(M) ∖ {φ}` does not atomize `M`, `φ` is non-redundant (Prop 4.1 for
`A = Ω(M)`, contrapositive). -/
theorem nremM_subset_nrM (P : Presentation C M) : P.NRemM ⊆ P.NRM :=
  fun _ hφ => ⟨(mem_NRemM.mp hφ).1, fun hr => (mem_NRemM.mp hφ).2 (rM_subset_remM P hr)⟩

/-!
## The atoms that cannot be removed from `Ω(M)` (engine of Cor 4.10)
-/

/-- Proof of Cor 4.10: "let `A` atomize `M` and `φ ∈ NWR(M)`. If `φ ∉ A`, then
`A ⊆ Ω(M) ∖ {φ}`, so `Ω(M) ∖ {φ}` atomizes `M`, as shown after Definition 2.16", a
contradiction. Stated for `NRemM`, which is `NWR(M)` by Thm 4.6 (`nwrM_eq_nremM`). -/
theorem nremM_subset_of_atomizes {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A) :
    P.NRemM ⊆ A := by
  intro φ hφ
  obtain ⟨hφΩ, hnrem⟩ := hφ
  by_contra hφA
  apply hnrem
  show P.Removable P.Omega φ
  refine ⟨?_, ?_⟩
  · exact h.of_subset_of_subset_Omega
      (fun ψ hψ => mem_diff_singleton_of_ne (h.subset_Omega hψ)
        (fun hEq => hφA (hEq ▸ hψ)))
      (fun _ hψ => mem_of_mem_diff_singleton hψ)
  · rw [Set.insert_eq_of_mem hφΩ]
    exact P.atomizes_Omega

/-- Proof of Cor 4.10, for `NRemM`: it is the intersection of all atomizations of `M`.
"Conversely, let `φ` belong to every atomization of `M`. Then `φ ∈ Ω(M)`, since `Ω(M)`
atomizes `M`", and `Ω(M) ∖ {φ}` cannot be an atomization. -/
theorem nremM_eq_sInter_atomizations (P : Presentation C M) :
    P.NRemM = ⋂₀ {A : Set (Atom C) | Atomizes P A} := by
  ext φ
  rw [Set.mem_sInter]
  constructor
  · intro hφ A hA
    exact P.nremM_subset_of_atomizes hA hφ
  · intro hall
    refine ⟨hall P.Omega P.atomizes_Omega, fun hrem => ?_⟩
    have hrem' : P.Removable P.Omega φ := hrem
    exact ne_of_mem_diff_singleton (hall (P.Omega \ {φ}) hrem'.1) rfl

/-- **Cor 4.10**: a *least atomization* of `M`, an atomization contained in every
atomization of `M`. -/
def IsLeastAtomization (P : Presentation C M) (A : Set (Atom C)) : Prop :=
  Atomizes P A ∧ ∀ B : Set (Atom C), Atomizes P B → A ⊆ B

/-- Cor 4.10, for `NRemM`: if it atomizes `M`, it is the least atomization. -/
theorem isLeastAtomization_nrem {P : Presentation C M} (h : Atomizes P P.NRemM) :
    P.IsLeastAtomization P.NRemM :=
  ⟨h, fun _ hB => P.nremM_subset_of_atomizes hB⟩

/-- A least atomization is `NRemM`. -/
theorem IsLeastAtomization.eq_nrem {P : Presentation C M} {A : Set (Atom C)}
    (hA : P.IsLeastAtomization A) : A = P.NRemM := by
  apply Set.Subset.antisymm
  · rw [P.nremM_eq_sInter_atomizations]
    intro φ hφ
    rw [Set.mem_sInter]
    exact fun B hB => hA.2 B hB hφ
  · exact P.nremM_subset_of_atomizes hA.1

/-- Cor 4.10, for `NRemM`: `M` has a least atomization if and only if `NRemM` atomizes
`M`. -/
theorem exists_isLeastAtomization_iff (P : Presentation C M) :
    (∃ A : Set (Atom C), P.IsLeastAtomization A) ↔ Atomizes P P.NRemM := by
  constructor
  · rintro ⟨A, hA⟩
    rw [← hA.eq_nrem]
    exact hA.1
  · intro h
    exact ⟨_, isLeastAtomization_nrem h⟩

/-!
## Lem 4.8 and Prop 4.18 (1); the first condition of weak redundancy
-/

/-- Proof of Lem 4.8, the weakly redundant case, for a presented semilattice: an atom
satisfying the first condition of weak redundancy with `M` is compatible with `M`. -/
theorem mem_Omega_of_wrDiscr (P : Presentation C M) {φ : Atom C}
    (h : WRDiscr P.T P.Omega φ) : φ ∈ P.Omega := by
  intro r hr hlo
  by_contra hno
  obtain ⟨ψ, hψΩ, -, hψd⟩ := h r (P.isDupleOf_of_mem_posTh hr) ⟨hlo, hno⟩
  have hc : Compatible P.posTh ψ := hψΩ
  exact hψd.2 (hc r hr hψd.1)

/-- **Lem 4.8** · `\label{lemma:redundant_implies_in_model}`, the redundant case:
`R(M) ⊆ Ω(M)`. -/
theorem lem_4_8_redundant (P : Presentation C M) : P.RM ⊆ P.Omega := by
  intro φ hφ
  have hφ' : Reducible φ P.Omega := hφ
  rw [P.atomizes_Omega.Omega_eq] at hφ' ⊢
  exact hφ'.mem_Omega

/-- **Prop 4.18 (1)** · `\label{proposition:compatible_atoms_decomposition}`: "`Ω(M)` is
the union of the set of redundant atoms with `M` and the set of atoms non-redundant with
`M`". -/
theorem prop_4_18_1 (P : Presentation C M) :
    P.Omega = P.RM ∪ P.NRM := by
  apply Set.Subset.antisymm
  · intro φ hφΩ
    by_cases hr : Reducible φ P.Omega
    · exact Or.inl hr
    · exact Or.inr ⟨hφΩ, hr⟩
  · rintro φ (hr | hirr)
    · exact P.lem_4_8_redundant hr
    · exact hirr.1

/-- An atom of `Ω(M)` for which the first condition of weak redundancy fails is
non-redundant (Prop 4.11 (1), contrapositive). -/
theorem nwrdM_subset_nrM (P : Presentation C M) : P.NWRDM ⊆ P.NRM :=
  fun _ hφ => ⟨(mem_NWRDM.mp hφ).1, fun hr => (mem_NWRDM.mp hφ).2 (wrDiscr_of_reducible P.T hr)⟩

/-!
## Thm 4.6 for `φ ≠ ⊖_C` — the first condition
-/

/-- Thm 4.6 for `φ ≠ ⊖_C`: `A ∖ {φ}` and `A ∪ {φ}` both atomize `M` if and only if the
first condition holds; the second follows from it (prose after Def 4.7;
`spawns_diff_of_criterion`). -/
theorem removable_iff_wrDiscr {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) {φ : Atom C} (hne : φ.Ucᶜ.Nonempty) :
    P.Removable A φ ↔ WRDiscr P.T A φ := by
  rw [removable_iff_of_atomizes h φ, posTh_diff_insert_iff_criterion,
    ← wrDiscr_iff_criterion]
  constructor
  · exact fun h' => h'.1
  · intro hred
    exact ⟨hred, spawns_diff_of_criterion ((wrDiscr_iff_criterion P.T A φ).mp hred)
      (exists_term_subset_compl_of_nonempty P.T hne) h.as6⟩

end Presentation

/-! ## The zero atom and weak redundancy (prose after Def 4.7) -/

/-- **Prose after Def 4.7**: "the zero atom `⊖_C` discriminates no duple, so it is weakly
redundant with `M` if and only if the upper constant segments of the atoms of `Ω(M)` other
than `⊖_C` cover `C`, that is, if and only if `⊖_C` is redundant with `M`" — for any set
of atoms `W` in place of `Ω(M)`. -/
theorem zero_weaklyRedundant_iff_reducible [Nonempty C] (T : TermSet C) (W : Set (Atom C)) :
    WeaklyRedundant T W (Atom.zero C) ↔ Reducible (Atom.zero C) W := by
  rw [zero_reducible_iff_cover]
  constructor
  · intro h
    refine Set.eq_univ_of_forall fun c => ?_
    obtain ⟨ψ, hψ, hne, hc⟩ := h.2 c (Set.mem_univ c)
    exact Set.mem_biUnion (mem_diff_singleton_of_ne hψ hne) hc
  · intro hcov
    refine ⟨(wrDiscr_iff_const_duples T W _).mp (zero_wrDiscr T W), fun c _ => ?_⟩
    have hc : c ∈ ⋃ ψ ∈ W \ {Atom.zero C}, ψ.Uc := by
      rw [hcov]
      exact Set.mem_univ c
    obtain ⟨ψ, hψ, hcψ⟩ := Set.mem_iUnion₂.mp hc
    exact ⟨ψ, mem_of_mem_diff_singleton hψ, ne_of_mem_diff_singleton hψ, hcψ⟩

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-! ## Def 4.7 for a presented semilattice: `WR(M)` and `NWR(M)` -/

/-- **Def 4.7** · `\label{definition:redundancy}`: `WR(M)`, the set of atoms weakly
redundant with `M` (the two conditions of `WeaklyRedundant` for `W = Ω(M)`). -/
def WRM (P : Presentation C M) : Set (Atom C) := WRSet P.T P.Omega

/-- **Def 4.7** · `\label{definition:redundancy}`: `NWR(M)`, the set of atoms
non-weakly-redundant with `M`, "`φ ∈ Ω(M)` and `φ` is not weakly redundant with `M`". -/
def NWRM (P : Presentation C M) : Set (Atom C) :=
  {φ | φ ∈ P.Omega ∧ ¬ WeaklyRedundant P.T P.Omega φ}

theorem mem_WRM {P : Presentation C M} {φ : Atom C} :
    φ ∈ P.WRM ↔ WeaklyRedundant P.T P.Omega φ := Iff.rfl

theorem mem_NWRM {P : Presentation C M} {φ : Atom C} :
    φ ∈ P.NWRM ↔ φ ∈ P.Omega ∧ ¬ WeaklyRedundant P.T P.Omega φ := Iff.rfl

/-- Under an atomization `A`, `WR(M)` is the carrier-free set of `(T, A)`. -/
theorem wrM_eq {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A) :
    P.WRM = WRSetM P.T A :=
  congrArg (WRSet P.T) h.Omega_eq

/-- Under an atomization `A`, `NWR(M)` is the carrier-free set of `(T, A)`. -/
theorem nwrM_eq {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A) :
    P.NWRM = NWRSetM P.T A :=
  congrArg (fun W => {φ | φ ∈ W ∧ ¬ WeaklyRedundant P.T W φ}) h.Omega_eq

/-- For `φ ≠ ⊖_C`, non-weakly-redundant is the failure of the first condition alone
(prose after Def 4.7). -/
theorem mem_NWRM_iff_mem_NWRDM {P : Presentation C M} {φ : Atom C} (hne : φ.Ucᶜ.Nonempty) :
    φ ∈ P.NWRM ↔ φ ∈ P.NWRDM :=
  and_congr_right' (not_congr (weaklyRedundant_iff_wrDiscr_of_ne_zero hne))

/-- **Prose after Def 4.7**: `⊖_C` is weakly redundant with `M` if and only if it is
redundant with `M`. ("As in the finite case, this happens if and only if `M` has no least
element": `zero_mem_NRM_iff_exists_least`.) -/
theorem zero_mem_WRM_iff_mem_RM [Nonempty C] (P : Presentation C M) :
    Atom.zero C ∈ P.WRM ↔ Atom.zero C ∈ P.RM :=
  zero_weaklyRedundant_iff_reducible P.T P.Omega

/-! ## Thm 4.6 -/

/-- **Thm 4.6**, proof: "(AS6) holds for `A ∖ {φ}` if and only if for every `c ∈ Uᶜ(φ)`
there is an atom `ψ ∈ A` such that `ψ ≠ φ`, `ψ < c`" — a constant not in `Uᶜ(φ)` is
greater than some atom of `A`, which cannot be `φ`. -/
theorem spawns_diff_singleton_iff {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) (φ : Atom C) :
    Spawns P.T (A \ {φ}) ↔ ∀ c ∈ φ.Uc, ∃ ψ ∈ A, ψ ≠ φ ∧ c ∈ ψ.Uc := by
  constructor
  · intro hsp c _
    obtain ⟨ψ, hψ, hlo⟩ := hsp {c} (P.T.singleton_mem c)
    exact ⟨ψ, mem_of_mem_diff_singleton hψ, ne_of_mem_diff_singleton hψ,
      (Atom.loSet_singleton ψ c).mp hlo⟩
  · intro hcov X hX
    obtain ⟨d, hd⟩ := P.T.nonempty_of_mem hX
    by_cases hdφ : d ∈ φ.Uc
    · obtain ⟨ψ, hψA, hψne, hdψ⟩ := hcov d hdφ
      exact ⟨ψ, mem_diff_singleton_of_ne hψA hψne, d, hd, hdψ⟩
    · obtain ⟨ψ, hψA, hlo⟩ := h.as6 {d} (P.T.singleton_mem d)
      have hdψ : d ∈ ψ.Uc := (Atom.loSet_singleton ψ d).mp hlo
      have hψne : ψ ≠ φ := fun hEq => hdφ (hEq ▸ hdψ)
      exact ⟨ψ, mem_diff_singleton_of_ne hψA hψne, d, hd, hdψ⟩

/-- **Thm 4.6** · `\label{theorem:weakly_redundant_removable}`. Let `A` atomize `M` and
let `φ` be an atom. "The sets `A ∖ {φ}` and `A ∪ {φ}` both atomize `M` if and only if for
every constant `c ∈ Uᶜ(φ)` and every `t ∈ T` with `C(t) ⊆ C ∖ Uᶜ(φ)`, there is an atom
`ψ ∈ A` such that `ψ ≠ φ`, `ψ < c`, `ψ ≮ t`, and for every constant `c ∈ Uᶜ(φ)` there is
an atom `ψ ∈ A` such that `ψ ≠ φ`, `ψ < c`." Paper proof: the two sets satisfy (AS3) if
and only if the first condition holds (`posTh_diff_insert_iff_criterion`), and (AS6) holds
for `A ∖ {φ}` if and only if the second does (`spawns_diff_singleton_iff`). -/
theorem thm_4_6 {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A) (φ : Atom C) :
    P.Removable A φ ↔
      (∀ c ∈ φ.Uc, ∀ t : Free P.T, t.constants ⊆ φ.Ucᶜ →
          ∃ ψ ∈ A, ψ ≠ φ ∧ c ∈ ψ.Uc ∧ ¬ ψ.loSet t.constants) ∧
        ∀ c ∈ φ.Uc, ∃ ψ ∈ A, ψ ≠ φ ∧ c ∈ ψ.Uc := by
  rw [removable_iff_of_atomizes h φ, posTh_diff_insert_iff_criterion, spawns_diff_singleton_iff h φ]
  exact and_congr_left' ⟨fun hcr c hc t ht => hcr c hc t.constants t.2 ht,
    fun hcr c hc X hX hsub => hcr c hc ⟨X, hX⟩ hsub⟩

/-- **Thm 4.6** in the words of Def 4.7: `A ∖ {φ}` and `A ∪ {φ}` both atomize `M` if and
only if the two conditions of weak redundancy hold with `A` in place of `Ω(M)`. -/
theorem removable_iff_weaklyRedundant {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) (φ : Atom C) : P.Removable A φ ↔ WeaklyRedundant P.T A φ := by
  rw [removable_iff_of_atomizes h φ, posTh_diff_insert_iff_criterion, spawns_diff_singleton_iff h φ,
    weaklyRedundant_iff, wrDiscr_iff_criterion]

/-- **Thm 4.6** for `A = Ω(M)`: `φ` is weakly redundant with `M` if and only if
`Ω(M) ∖ {φ}` and `Ω(M) ∪ {φ}` both atomize `M`. -/
theorem wrM_eq_remM (P : Presentation C M) : P.WRM = P.RemM := by
  ext φ
  exact (removable_iff_weaklyRedundant P.atomizes_Omega φ).symm

/-- `NWR(M) = Ω(M) ∖ Rem(M)`: the complement in `Ω(M)` of `wrM_eq_remM`. -/
theorem nwrM_eq_nremM (P : Presentation C M) : P.NWRM = P.NRemM := by
  ext φ
  rw [mem_NWRM, mem_NRemM, removable_iff_weaklyRedundant P.atomizes_Omega φ]

/-! ## Lem 4.8, Prop 4.9, Cor 4.10 -/

/-- **Lem 4.8**, the weakly redundant case: `WR(M) ⊆ Ω(M)`. -/
theorem lem_4_8_weaklyRedundant (P : Presentation C M) : P.WRM ⊆ P.Omega :=
  fun _ h => P.mem_Omega_of_wrDiscr (WeaklyRedundant.wrDiscr h)

/-- **Lem 4.8** · `\label{lemma:redundant_implies_in_model}`. "If `φ` is redundant or
weakly redundant with `M`, `φ ∈ Ω(M)`." -/
theorem lem_4_8 (P : Presentation C M) {φ : Atom C} (h : φ ∈ P.RM ∨ φ ∈ P.WRM) :
    φ ∈ P.Omega :=
  h.elim (fun h => P.lem_4_8_redundant h) (fun h => P.lem_4_8_weaklyRedundant h)

/-- **Prop 4.9**. "An atom `φ ∈ Ω(M)` is non-weakly-redundant if and only if there exists
a duple `r` of `M` such that `M ⊨ r⁻` and such that `φ` is the only atom compatible with
`M` discriminating `r`, or there exists a constant `c` such that `φ` is the only atom
compatible with `M` lower than `c`." -/
theorem prop_4_9 (P : Presentation C M) {φ : Atom C} (hφ : φ ∈ P.Omega) :
    φ ∈ P.NWRM ↔
      (∃ r : Duple C, IsDupleOf P.T r ∧ r ∈ P.negTh ∧
          (∀ ψ ∈ P.Omega, Discriminates ψ r → ψ = φ) ∧ Discriminates φ r) ∨
        ∃ c ∈ φ.Uc, ∀ ψ ∈ P.Omega, c ∈ ψ.Uc → ψ = φ := by
  have h := P.atomizes_Omega
  have hΩ : _root_.Omega P.T P.Omega = P.Omega := h.Omega_eq.symm
  have hφ' : φ ∈ _root_.Omega P.T P.Omega := by
    rw [hΩ]
    exact hφ
  have key := prop_4_9_theory hφ'
  rw [hΩ, ← h.negTh_eq] at key
  rw [nwrM_eq h]
  exact key

/-- **Cor 4.10** · `\label{corollary:every_atomization_contains_non-weekly_redundant}`.
"`NWR(M)` is the intersection of all atomizations of `M`." Paper proof: an atom of
`NWR(M)` outside an atomization `A` would leave `A ⊆ Ω(M) ∖ {φ}`, so `Ω(M) ∖ {φ}` would
atomize `M`; conversely an atom in every atomization is in `Ω(M)`, and if it were weakly
redundant, `Ω(M) ∖ {φ}` would atomize `M`, by Thm 4.6 for `A = Ω(M)`
(`nwrM_eq_nremM`, `nremM_eq_sInter_atomizations`). -/
theorem cor_4_10 (P : Presentation C M) :
    P.NWRM = ⋂₀ {A : Set (Atom C) | Atomizes P A} := by
  rw [nwrM_eq_nremM]
  exact P.nremM_eq_sInter_atomizations

/-- **Cor 4.10**, "in particular, `NWR(M) ⊆ A` for every atomization `A` of `M`". -/
theorem cor_4_10_subset {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A) :
    P.NWRM ⊆ A := by
  rw [nwrM_eq_nremM]
  exact nremM_subset_of_atomizes h

/-- **Cor 4.10**, "consequently, `M` has a least atomization if and only if `NWR(M)`
atomizes `M`". -/
theorem cor_4_10_least (P : Presentation C M) :
    (∃ A : Set (Atom C), P.IsLeastAtomization A) ↔ Atomizes P P.NWRM := by
  rw [nwrM_eq_nremM]
  exact P.exists_isLeastAtomization_iff

/-- **Cor 4.10**, "and in that case the least atomization is `NWR(M)`". -/
theorem IsLeastAtomization.eq_nwrM {P : Presentation C M} {A : Set (Atom C)}
    (hA : P.IsLeastAtomization A) : A = P.NWRM := by
  rw [nwrM_eq_nremM]
  exact hA.eq_nrem

/-! ## Prop 4.11 (1) and Prop 4.18 (2) -/

/-- **Prop 4.11 (1)** · `\label{proposition:redundancy_and_weak_redundancy}`. "If `φ` is
redundant, it is weakly redundant": `R(M) ⊆ WR(M)`. -/
theorem prop_4_11_1 (P : Presentation C M) : P.RM ⊆ P.WRM := by
  intro φ hφ
  have h := P.atomizes_Omega
  rw [rM_eq h] at hφ
  rw [wrM_eq h]
  exact prop_4_11_1_theory hφ

/-- **Prop 4.18 (2)** · `\label{proposition:compatible_atoms_decomposition}`. "`Ω(M)` is
the union of the set of weakly redundant atoms with `M` and the set of atoms non-redundant
with `M`." Paper proof: from (1), Lem 4.8 and Prop 4.11 (1). -/
theorem prop_4_18_2 (P : Presentation C M) : P.Omega = P.WRM ∪ P.NRM := by
  apply Set.Subset.antisymm
  · intro φ hφ
    rw [P.prop_4_18_1] at hφ
    rcases hφ with h | h
    · exact Or.inl (P.prop_4_11_1 h)
    · exact Or.inr h
  · rintro φ (h | h)
    · exact P.lem_4_8_weaklyRedundant h
    · exact h.1

end Presentation
