/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASClassification.lean — pinned, coinfinite and cofinite atoms (paper §4).

Formalizes Prop 4.12 (`proposition:NWR_pinned`) and the prose after it, Prop 4.34
(`proposition:coinfinite_weakly_redundant`), Prop 4.35, Prop 4.37
(`proposition:atom_classification_finitely_generated`) and Cor 4.38, carrier-free and for a
presented semilattice.

Design choices:
* Prop 4.34 is proved as in the paper, by crossing the duple `(c, T_φ)` in the freest
  completion of `M`, which `Ω(M)` atomizes (`thm_4_22_isFreest`, `cor_4_23_theory`,
  IASCompletions). The engine `wrDiscrM_or_pinnedWeak_of_nonempty` gives the first condition
  of weak redundancy for every atom `φ ≠ ⊖_C`: "this holds as well if `φ ≠ ⊖_C` is not
  coinfinite" (prose after Prop 4.34).
* Prop 4.35 is stated for any atomization `A` of `F_C(R)`
  (`IsFreest (TermSet.fin C) R A`), and proved as in the paper with the two-element
  semilattice in which a constant `c` is `1` and the others are `0`: the semilattice of the
  atom `ψ_c :< {c}`.
* Cofinite and coinfinite atoms (Def 4.14) are stated through `φ.Ucᶜ.Finite` and
  `φ.Ucᶜ.Infinite`.
* `cor_4_38_theory` covers `⊖_C` through `zero_mem_of_spawns_of_nonRedundantM`, which is
  why it assumes `Spawns T B`.

No choice is used in this file.
-/
module

public import InfiniteAtomizedSemilattices.IASLimitAtoms
public import InfiniteAtomizedSemilattices.IASPinned

/-!
# IASLean §4 — pinned, coinfinite and cofinite atoms (Props 4.12, 4.34, 4.35, 4.37,
Cor 4.38)

* `exists_discriminates_of_not_atOrder`, `finite_biUnion_list` — two helpers.
* `wrDiscrM_or_pinnedWeak_of_nonempty`, `wrDiscrM_or_exists_term_of_coinfinite` — the engine
  of Prop 4.34.
* `redundantM_of_wrDiscrM_of_cofinite` — the engine of Prop 4.37 (1); `cor_4_38_theory` —
  **Cor 4.38**, carrier-free.
* `Presentation.mem_NWRDM_iff_pinned`, `Presentation.prop_4_12` — **Prop 4.12**;
  `Presentation.nrM_diff_nwrM` — the prose after it.
* `prop_4_34_theory`, `Presentation.prop_4_34` — **Prop 4.34**; `prop_4_35_theory`,
  `Presentation.prop_4_35` — **Prop 4.35**.
* `Presentation.prop_4_37_1`, `Presentation.prop_4_37_2` — **Prop 4.37**;
  `Presentation.cor_4_38` — **Cor 4.38**.
-/

@[expose] public section

universe u v

variable {C : Type u}

/-!
## Two helpers
-/

/-- If `c ≰ t` in the order induced by a set of atoms `A′`, some atom of `A′`
discriminates `(c, t)`. -/
theorem exists_discriminates_of_not_atOrder {A' : Set (Atom C)} {c : C}
    {X : Set C} (h : ¬ atOrder A' {c} X) :
    ∃ ψ ∈ A', Discriminates ψ (({c}, X) : Duple C) := by
  by_contra hcon
  apply h
  intro ψ hψ hlo
  by_contra hno
  exact hcon ⟨ψ, hψ, hlo, hno⟩

/-- The union of finitely many finite sets, indexed by a list, is finite. -/
theorem finite_biUnion_list {α : Type*} {β : Type*} {R : List α}
    {f : α → Set β} (hf : ∀ a ∈ R, (f a).Finite) :
    (⋃ a ∈ R, f a).Finite := by
  induction R with
  | nil => simp
  | cons r R ih =>
    have hsplit : (⋃ a ∈ (r :: R), f a) = f r ∪ ⋃ a ∈ R, f a := by
      ext x
      simp only [List.mem_cons, Set.mem_iUnion, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨a, (rfl | ha), hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨a, ha, hx⟩
      · rintro (hx | ⟨a, ha, hx⟩)
        · exact ⟨r, Or.inl rfl, hx⟩
        · exact ⟨a, Or.inr ha, hx⟩
    rw [hsplit]
    exact (hf r List.mem_cons_self).union
      (ih (fun a ha => hf a (List.mem_cons_of_mem r ha)))

/-!
## The engine of Prop 4.34
-/

/-- The engine of Prop 4.34, for `φ ∈ Ω(M)`, `φ ≠ ⊖_C`: either `φ` satisfies the first
condition of weak redundancy with `M`, or there is a term `t ∈ T` with `c ≤ t` for every
`c ∈ C ∖ Uᶜ(φ)`.

As in the paper: assume that there is no such term, and let `M̃` be the freest completion of
`M` (Thm 4.22), atomized by `Ω(M)`. For a constant `c₀ ∈ Uᶜ(φ)`, the duple `r = (c₀, T_φ)` is
discriminated by `φ`, so `φ` is not an atom of `□_r M̃`. If a duple `s` of `M` is negative in
`M̃` and positive in `□_r M̃`, then `M̃ ⊨ T_φ ≤ s_R` by Prop 3.11, so `s_R` would be a term as
excluded. Hence `□_r M̃` and `M` have the same positive duples over `T`, and every duple
`(c, t)` discriminated by `φ`, negative in `M`, is discriminated by an atom of `□_r M̃`, which
is compatible with `M` and different from `φ`. -/
theorem wrDiscrM_or_pinnedWeak_of_nonempty {T : TermSet C}
    {A : Set (Atom C)} {φ : Atom C}
    (hφ : φ ∈ Omega T A) (hne : φ.Ucᶜ.Nonempty) :
    WRDiscrM T A φ ∨
      ∃ X : Set C, T.mem X ∧
        ∀ c ∈ φ.Ucᶜ, (({c}, X) : Duple C) ∈ posTh T A := by
  by_cases hRHS : ∃ X : Set C, T.mem X ∧
      ∀ c ∈ φ.Ucᶜ, (({c}, X) : Duple C) ∈ posTh T A
  · exact Or.inr hRHS
  · refine Or.inl ?_
    -- fix c₀ ∈ Uᶜ(φ); r = ({c₀}, T_φ) is an all-duple discriminated by φ
    obtain ⟨c₀, hc₀⟩ := Atom.Uc_nonempty φ
    have hrall : IsDupleOf (TermSet.all C) (({c₀}, φ.Ucᶜ) : Duple C) :=
      ⟨Set.singleton_nonempty c₀, hne⟩
    have hφr : Discriminates φ (({c₀}, φ.Ucᶜ) : Duple C) :=
      discriminates_pinning hc₀
    -- W' = fullCross (Ω M) r ⊆ Ω M
    have hWsubΩ :
        fullCross (Omega T A) (({c₀}, φ.Ucᶜ) : Duple C) ⊆ Omega T A := by
      have h := fullCross_subset_Omega T (Omega T A) (({c₀}, φ.Ucᶜ) : Duple C)
      rwa [Omega_idem] at h
    -- no atom of W' discriminates r (r is all-positive there)
    have hposr : (({c₀}, φ.Ucᶜ) : Duple C) ∈
        posTh (TermSet.all C) (fullCross (Omega T A) (({c₀}, φ.Ucᶜ) : Duple C)) :=
      mem_posTh_fullCross hrall
    -- `□_r M̃` and `M` have the same positive duples over `T`
    have hkey :
        posTh T (fullCross (Omega T A) (({c₀}, φ.Ucᶜ) : Duple C)) = posTh T A := by
      apply Set.Subset.antisymm
      · -- ⊆
        intro s hs
        by_contra hsA
        have hsdup : IsDupleOf T s := hs.1
        have hsneg : s ∈ negTh T A := ⟨hsdup, fun ho => hsA ⟨hsdup, ho⟩⟩
        have hsdup_all : IsDupleOf (TermSet.all C) s :=
          ⟨T.nonempty_of_mem hsdup.1, T.nonempty_of_mem hsdup.2⟩
        -- s is all-negative for W = Ω(M)
        have hsneg_all : s ∈ negTh (TermSet.all C) (Omega T A) := by
          refine ⟨hsdup_all, fun ho => ?_⟩
          have hsposTW : s ∈ posTh T (Omega T A) :=
            mem_posTh_iff_restrict_all.mpr ⟨hsdup, ⟨hsdup_all, ho⟩⟩
          rw [posTh_Omega] at hsposTW
          exact hsneg.2 hsposTW.2
        -- s is all-positive for W' = fullCross W r
        have hspos_all : s ∈ posTh (TermSet.all C)
            (fullCross (Omega T A) (({c₀}, φ.Ucᶜ) : Duple C)) :=
          posTh_subset_posTh_all T
            (fullCross (Omega T A) (({c₀}, φ.Ucᶜ) : Duple C)) hs
        -- Prop 3.11 at T := all:  (T_φ, s.2) ∈ posTh (all) W
        obtain ⟨-, hcons⟩ := prop_3_11 hrall hsdup_all hsneg_all hspos_all
        -- `s_R` is then a term as excluded
        apply hRHS
        refine ⟨s.2, hsdup.2, ?_⟩
        intro c hcU
        have hcpos_all : (({c}, s.2) : Duple C) ∈
            posTh (TermSet.all C) (Omega T A) := by
          refine ⟨⟨Set.singleton_nonempty c, T.nonempty_of_mem hsdup.2⟩, ?_⟩
          intro ψ hψW hψlo
          have hcψ : c ∈ ψ.Uc := (Atom.loSet_singleton ψ c).mp hψlo
          have hψr2 : ψ.loSet φ.Ucᶜ := ⟨c, hcU, hcψ⟩
          exact hcons.2 ψ hψW hψr2
        have hcpos_T : (({c}, s.2) : Duple C) ∈ posTh T (Omega T A) :=
          mem_posTh_iff_restrict_all.mpr
            ⟨⟨T.singleton_mem c, hsdup.2⟩, hcpos_all⟩
        rw [posTh_Omega] at hcpos_T
        exact hcpos_T
      · -- ⊇  (posTh T A = posTh T (Ω M) ⊆ posTh T W')
        intro s hs
        have hsW : s ∈ posTh T (Omega T A) := by rw [posTh_Omega]; exact hs
        exact posTh_subset_fullCross T (Omega T A) (({c₀}, φ.Ucᶜ) : Duple C) hsW
    -- the first condition of weak redundancy
    intro c X hX hd
    have hcXdup : IsDupleOf T (({c}, X) : Duple C) := ⟨T.singleton_mem c, hX⟩
    have hcXneg : (({c}, X) : Duple C) ∈ negTh T A :=
      mem_Omega_iff_discriminates_neg.mp hφ _ hcXdup hd
    have hnotord :
        ¬ atOrder (fullCross (Omega T A) (({c₀}, φ.Ucᶜ) : Duple C)) {c} X := by
      intro ho
      have hmem : (({c}, X) : Duple C) ∈
          posTh T (fullCross (Omega T A) (({c₀}, φ.Ucᶜ) : Duple C)) :=
        ⟨hcXdup, ho⟩
      rw [hkey] at hmem
      exact hcXneg.2 hmem.2
    obtain ⟨ψ, hψW', hψd⟩ := exists_discriminates_of_not_atOrder hnotord
    refine ⟨ψ, hWsubΩ hψW', ?_, hψd⟩
    -- ψ ≠ φ: ψ survives r (so ¬ discriminates r), but φ discriminates r
    intro hEq
    have hφW' : φ ∈ fullCross (Omega T A) (({c₀}, φ.Ucᶜ) : Duple C) := hEq ▸ hψW'
    exact hφr.2 (hposr.2 φ hφW' hφr.1)

/-- The engine of Prop 4.34 for a coinfinite atom; only `φ ≠ ⊖_C` is used. -/
theorem wrDiscrM_or_exists_term_of_coinfinite {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (hφ : φ ∈ Omega T A) (hco : φ.Ucᶜ.Infinite) :
    WRDiscrM T A φ ∨
      ∃ X : Set C, T.mem X ∧
        ∀ c ∈ φ.Ucᶜ, (({c}, X) : Duple C) ∈ posTh T A :=
  wrDiscrM_or_pinnedWeak_of_nonempty hφ hco.nonempty

/-!
## The engine of Prop 4.37 (1)
-/

/-- The engine of Prop 4.37 (1), for `φ ≠ ⊖_C` and the first condition: a cofinite atom
satisfying the first condition of weak redundancy with `M` is redundant with `M`, since "its
pinning term `T_φ` exists" (Prop 4.11 (2)). -/
theorem redundantM_of_wrDiscrM_of_cofinite {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (hne : φ.Ucᶜ.Nonempty) (hcof : φ.Ucᶜ.Finite) (_hφ : φ ∈ Omega T A)
    (hwr : WRDiscrM T A φ) : RedundantM T A φ :=
  redundantM_of_wrDiscrM_of_fullPinMem (fullPinMem_of_finite_of_nonempty T hcof hne) hwr

/-!
## Cor 4.38, carrier-free
-/

/-- **Cor 4.38**, carrier-free: a non-redundant cofinite atom belongs to every set of
atoms `B` with the positive theory of `M` that satisfies (AS6). As in the paper: "a
non-redundant cofinite atom is non-weakly-redundant. The result is then a consequence of
Corollary 4.10"; for `⊖_C`, `zero_mem_of_spawns_of_nonRedundantM`. -/
theorem cor_4_38_theory {T : TermSet C} {A B : Set (Atom C)} {φ : Atom C}
    (hpos : posTh T B = posTh T A) (hsp : Spawns T B)
    (hNR : NonRedundantM T A φ) (hcof : φ.Ucᶜ.Finite) : φ ∈ B := by
  by_cases hne : φ.Ucᶜ.Nonempty
  · -- `φ ≠ ⊖_C`: `φ` is non-weakly-redundant (Prop 4.37 (1)), then Cor 4.10
    have hnwr : NonWRDiscrM T A φ :=
      ⟨hNR.1, fun hwr => hNR.2 (redundantM_of_wrDiscrM_of_cofinite hne hcof hNR.1 hwr)⟩
    exact nwrdSetM_subset_of_posTh_eq hpos hnwr
  · -- φ = ⊖: `zero_mem_of_spawns_of_nonRedundantM`
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hUuniv : φ.Uc = Set.univ := by
      have h : φ.Ucᶜᶜ = (∅ : Set C)ᶜ := congrArg compl hne
      rwa [compl_compl, Set.compl_empty] at h
    obtain ⟨c₀, _⟩ := Atom.Uc_nonempty φ
    have : Nonempty C := ⟨c₀⟩
    have hφzero : φ = Atom.zero C := by
      apply Atom.Uc_injective
      rw [hUuniv, Atom.zero_Uc]
    rw [hφzero] at hNR ⊢
    exact zero_mem_of_spawns_of_nonRedundantM hNR hpos hsp

/-!
# Statements for a presented semilattice

Imports IASPinned for the terms pinning an atom.
-/

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-- The engine of Prop 4.12, for the first condition: `φ` is in `Ω(M)` and the first
condition of weak redundancy fails if and only if `φ` is non-redundant, `φ ≠ ⊖_C`, and some
term pins `φ`.

As in the paper: (⇒) `φ` is non-redundant by Prop 4.11 (1), and "there are `c ∈ C` and
`t ∈ T` such that `φ` discriminates `(c, t)` and no other atom of `Ω(M)` does"; the atom
`φ′ :< K`, `K = {d ∈ C : M ⊨ (d ≰ t)}`, "is compatible with `M` and discriminates `(c, t)`.
Hence `φ′ = φ`, that is, `Uᶜ(φ) = K`, and `M ⊨ d ≤ t` for every `d ∈ C ∖ Uᶜ(φ)`. Thus `t`
pins `φ`". (⇐) by Prop 4.11 (2). -/
theorem mem_NWRDM_iff_pinned [Nonempty C] (P : Presentation C M) {φ : Atom C} :
    φ ∈ P.NWRDM ↔ φ ∈ P.NRM ∧ φ ≠ Atom.zero C ∧ ∃ t : Free P.T, P.Pins t φ := by
  constructor
  · intro hφ
    have hirr : φ ∈ P.NRM := P.nwrdM_subset_nrM hφ
    have hne : φ ≠ Atom.zero C := by
      intro hEq
      have h' : φ ∈ P.NWRDM := hφ
      rw [hEq] at h'
      exact (mem_NWRDM.mp h').2 (zero_wrDiscr P.T P.Omega)
    refine ⟨hirr, hne, ?_⟩
    obtain ⟨hφΩ, hnr⟩ := mem_NWRDM.mp hφ
    -- the first condition of weak redundancy fails: a duple of `M` is discriminated by
    -- `φ` and by no other atom of `Ω(M)`
    have hex : ∃ r : Duple C, IsDupleOf P.T r ∧ Discriminates φ r ∧
        ∀ ψ ∈ P.Omega, ψ ≠ φ → ¬ Discriminates ψ r := by
      by_contra hcon
      apply hnr
      intro r hr hd
      by_contra hcon2
      apply hcon
      exact ⟨r, hr, hd, fun ψ hψΩ hψne hψd => hcon2 ⟨ψ, hψΩ, hψne, hψd⟩⟩
    obtain ⟨r, hr, hd, huniq⟩ := hex
    obtain ⟨c, hcr, -, hdc⟩ := hd.exists_singleton_left
    -- `(c, t)` is negative: `c ≰ ν(t)`, `t = r_R`
    have hcb : ¬ P.constM c ≤ P.nu ⟨r.2, hr.2⟩ := by
      intro hle
      have hpos : (({c}, r.2) : Duple C) ∈ P.posTh := ⟨P.T.singleton_mem c, hr.2, hle⟩
      have hcomp : Compatible P.posTh φ := hφΩ
      exact hdc.2 (hcomp (({c}, r.2) : Duple C) hpos hdc.1)
    have hb : ∃ d, ¬ P.constM d ≤ P.nu ⟨r.2, hr.2⟩ := ⟨c, hcb⟩
    -- `φ_b` discriminates `(c, t)`: `c ∈ K_b`, no constant of `t` lies in `K_b`
    have hbd : Discriminates (P.pinAtom (P.nu ⟨r.2, hr.2⟩) hb) ({c}, r.2) := by
      refine ⟨(Atom.loSet_singleton _ c).mpr hcb, ?_⟩
      rintro ⟨d, hd2, hdK⟩
      have hdK' : ¬ P.constM d ≤ P.nu ⟨r.2, hr.2⟩ := hdK
      exact hdK' (P.prop_2_14_1 ⟨r.2, hr.2⟩ hd2)
    have hbdr : Discriminates (P.pinAtom (P.nu ⟨r.2, hr.2⟩) hb) r := hbd.of_singleton_left hcr
    have hbΩ : P.pinAtom (P.nu ⟨r.2, hr.2⟩) hb ∈ P.Omega := P.pinAtom_mem_Omega _ hb
    have heq : P.pinAtom (P.nu ⟨r.2, hr.2⟩) hb = φ := by
      by_contra hne'
      exact huniq _ hbΩ hne' hbdr
    refine ⟨⟨r.2, hr.2⟩, ?_⟩
    rw [← heq]
    exact P.pins_pinAtom _ hb rfl
  · rintro ⟨hirr, -, t, ht⟩
    have hirr' : φ ∈ P.Omega ∧ ¬ Reducible φ P.Omega := mem_IrrSet.mp hirr
    exact ⟨hirr'.1, fun hred => hirr'.2 (reducible_of_pins_of_wrDiscr (fun _ h => h) ht hred)⟩

/-!
## The pinning term of a cofinite atom
-/

/-- Proof of Prop 4.37 (1): for a cofinite atom `φ ≠ ⊖_C`, "its pinning term `T_φ`
exists", and pins `φ`. -/
theorem pins_fullPin_of_cofinite [Nonempty C] (P : Presentation C M) {φ : Atom C}
    (hne : φ ≠ Atom.zero C) (hcof : φ.Ucᶜ.Finite) :
    P.Pins ⟨φ.Ucᶜ, P.T.mem_of_finite_of_nonempty hcof (Atom.compl_nonempty_of_ne_zero hne)⟩ φ :=
  fullPin_pins _

/-! ## Prop 4.12 -/

/-- **Prop 4.12** · `\label{proposition:NWR_pinned}`. Let `φ ∈ Ω(M)`, `φ ≠ ⊖_C`. "Then `φ`
is non-weakly-redundant if and only if `φ` is non-redundant and some term of `T` pins
`φ`." Paper proof: (⇐) by Prop 4.11 (2); (⇒) `φ` is non-redundant by Prop 4.11 (1), the
first condition of weak redundancy fails for some `(c, t)`, and the atom `φ' :< K`,
`K = {d : M ⊨ (d ≰ t)}`, is compatible with `M` and discriminates `(c, t)`, so `φ' = φ`
and `t` pins `φ` (`mem_NWRDM_iff_pinned`). (`φ ∈ Ω(M)` is stated by the paper and follows
from either side.) -/
theorem prop_4_12 [Nonempty C] (P : Presentation C M) {φ : Atom C} (_hφ : φ ∈ P.Omega)
    (hne : φ ≠ Atom.zero C) :
    φ ∈ P.NWRM ↔ φ ∈ P.NRM ∧ ∃ t : Free P.T, P.Pins t φ := by
  rw [mem_NWRM_iff_mem_NWRDM (Atom.compl_nonempty_of_ne_zero hne), P.mem_NWRDM_iff_pinned]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hne, h.2⟩⟩

/-- **Prose after Prop 4.12**: "hence `NR(M) ∖ NWR(M)` consists of the non-redundant atoms
other than `⊖_C` that no term of `T` pins". -/
theorem nrM_diff_nwrM [Nonempty C] (P : Presentation C M) :
    P.NRM \ P.NWRM =
      {φ | φ ∈ P.NRM ∧ φ ≠ Atom.zero C ∧ ¬ ∃ t : Free P.T, P.Pins t φ} := by
  ext φ
  constructor
  · rintro ⟨hnr, hnwr⟩
    have hΩ : φ ∈ P.Omega := (mem_IrrSet.mp hnr).1
    have hne : φ ≠ Atom.zero C := by
      intro h0
      rw [h0] at hnr hnwr hΩ
      exact hnwr ⟨hΩ, fun hwr => (mem_IrrSet.mp hnr).2 (P.zero_mem_WRM_iff_mem_RM.mp hwr)⟩
    exact ⟨hnr, hne, fun hpin => hnwr ((P.prop_4_12 hΩ hne).mpr ⟨hnr, hpin⟩)⟩
  · rintro ⟨hnr, hne, hnp⟩
    exact ⟨hnr, fun hnwr => hnp ((P.prop_4_12 (mem_IrrSet.mp hnr).1 hne).mp hnwr).2⟩

end Presentation

/-! ## Prop 4.34 and Prop 4.35, carrier-free, with weak redundancy as in Def 4.7 -/

/-- **Prop 4.34**, carrier-free. A coinfinite atom is not `⊖_C`, so for it weak redundancy
is its first condition (`wrDiscrM_or_exists_term_of_coinfinite`). -/
theorem prop_4_34_theory {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (hφ : φ ∈ Omega T A) (hco : φ.Ucᶜ.Infinite) :
    WeaklyRedundantM T A φ ∨
      ∃ X : Set C, T.mem X ∧ ∀ c ∈ φ.Ucᶜ, (({c}, X) : Duple C) ∈ posTh T A :=
  (wrDiscrM_or_exists_term_of_coinfinite hφ hco).imp
    (weaklyRedundantM_iff_wrDiscrM_of_ne_zero hco.nonempty).mpr id

/-- **Prop 4.35**, carrier-free: "let `R` be a finite set of finite duples over `C`. Let
`M = F_C(R)`. If `φ` is a coinfinite atom compatible with `M`, it is weakly redundant with
`M`", for any atomization `A` of `F_C(R)`.

As in the paper: otherwise, by Prop 4.34, "there must be a term `t ∈ T` such that for every
`c ∈ C ∖ Uᶜ(φ)`, `c ≤ t`". Choose such a constant `c` not in `C(t)` and not in `C_R`, "the
finite set of constants appearing in the duples of `R`". "Let `N = {0 < 1}` be the
two-element semilattice over `C` with terms `T` in which `c` is interpreted as `1` and every
other constant as `0`": it is the semilattice of the atom `ψ_c`. "`N ⊨ R⁺`, while
`N ⊨ (c ≤ t)⁻`", and `M` is freer or as free as `N`, so `M ⊨ (c ≤ t)⁻`, a contradiction. -/
theorem prop_4_35_theory {R : List (Duple C)} (hR : ∀ r ∈ R, IsFGDuple r)
    {A : Set (Atom C)} (hA : IsFreest (TermSet.fin C) {d | d ∈ R} A) {φ : Atom C}
    (hφ : φ ∈ Omega (TermSet.fin C) A) (hco : φ.Ucᶜ.Infinite) :
    WeaklyRedundantM (TermSet.fin C) A φ := by
  rcases prop_4_34_theory hφ hco with hwr | ⟨X, hXmem, hXpos⟩
  · exact hwr
  · exfalso
    -- `C(t)` and `C_R`, the constants appearing in the duples of `R`, are finite
    have hfin : (X ∪ ⋃ r ∈ R, (r.1 ∪ r.2)).Finite :=
      hXmem.1.union (finite_biUnion_list (fun r hr => (hR r hr).1.1.union (hR r hr).2.1))
    -- a constant `c ∉ Uᶜ(φ)`, not in `C(t)` and not in `C_R`
    obtain ⟨c, hcU, hcn⟩ := (hco.sdiff hfin).nonempty
    have hcX : c ∉ X := fun h => hcn (Set.mem_union_left _ h)
    have hcR : ∀ r ∈ R, c ∉ r.1 ∪ r.2 := fun r hr h =>
      hcn (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨r, hr, h⟩))
    -- `N = {0 < 1}`, with `c` interpreted as `1` and every other constant as `0`, is the
    -- semilattice of the atom `ψ_c`; it models `R⁺`
    have hN : ({d | d ∈ R} : Set (Duple C)) ⊆ posTh (TermSet.fin C) {Atom.single c} := by
      intro r hr
      refine ⟨hR r hr, ?_⟩
      intro ψ hψ hlo
      have hψ' : ψ = Atom.single c := hψ
      rw [hψ'] at hlo
      exact absurd (Set.mem_union_left _ ((Atom.single_loSet c r.1).mp hlo)) (hcR r hr)
    -- `M` is freer or as free as `N`, and `N ⊨ (c ≤ t)⁻`
    have hpos : (({c}, X) : Duple C) ∈ posTh (TermSet.fin C) {Atom.single c} :=
      hA.freest hN (hXpos c hcU)
    exact hcX ((Atom.single_loSet c X).mp
      (hpos.2 (Atom.single c) rfl ((Atom.single_loSet c {c}).mpr rfl)))

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-! ## Prop 4.34, Prop 4.37 and Cor 4.38 -/

/-- **Prop 4.34** · `\label{proposition:coinfinite_weakly_redundant}`. "Let `φ` be a
coinfinite atom compatible with `M`. Then either `φ` is weakly redundant or there exists
`t ∈ T` such that for every `c ∈ C ∖ Uᶜ(φ)`, `c ≤ t`." -/
theorem prop_4_34 (P : Presentation C M) {φ : Atom C} (hφ : φ ∈ P.Omega)
    (hco : φ.Ucᶜ.Infinite) :
    φ ∈ P.WRM ∨ ∃ t : Free P.T, ∀ c ∈ φ.Ucᶜ, P.constM c ≤ P.nu t := by
  have h := P.atomizes_Omega
  have hφ' : φ ∈ _root_.Omega P.T P.Omega := by
    rw [← h.Omega_eq]
    exact hφ
  rcases prop_4_34_theory hφ' hco with hwr | ⟨X, hX, hall⟩
  · left
    rw [wrM_eq h]
    exact hwr
  · right
    refine ⟨⟨X, hX⟩, fun c hc => ?_⟩
    have hpos : (({c}, X) : Duple C) ∈ P.posTh := by
      rw [h.posTh_eq]
      exact hall c hc
    exact (P.pair_mem_posTh (Free.const P.T c) ⟨X, hX⟩).mp hpos

/-- **Prop 4.37 (1)** · `\label{proposition:atom_classification_finitely_generated}`. "If a
cofinite atom in `Ω(M)` is weakly redundant with `M`, then it is redundant." Paper proof:
for `⊖_C` by the note after Def 4.7; otherwise the pinning term `T_φ` exists, and Prop 4.11
(2) applies. -/
theorem prop_4_37_1 (P : Presentation C M) {φ : Atom C} (hcof : φ.Ucᶜ.Finite)
    (_hφ : φ ∈ P.Omega) (hwr : φ ∈ P.WRM) : φ ∈ P.RM := by
  obtain ⟨c0, -⟩ := φ.Uc_nonempty
  have : Nonempty C := ⟨c0⟩
  by_cases h0 : φ = Atom.zero C
  · rw [h0] at hwr ⊢
    exact P.zero_mem_WRM_iff_mem_RM.mp hwr
  · exact prop_4_11_2 (P.pins_fullPin_of_cofinite h0 hcof) hwr

/-- **Prop 4.37 (2)** · `\label{proposition:atom_classification_finitely_generated}`. "An
atom weakly redundant with `M` that is non-redundant with `M` is coinfinite." -/
theorem prop_4_37_2 (P : Presentation C M) {φ : Atom C} (hwr : φ ∈ P.WRM)
    (hnr : φ ∈ P.NRM) : φ.Ucᶜ.Infinite := by
  by_contra hfin
  exact (mem_IrrSet.mp hnr).2
    (P.prop_4_37_1 (Set.not_infinite.mp hfin) (mem_IrrSet.mp hnr).1 hwr)

/-- **Cor 4.38**. "If `φ ∈ Ω(M)` is non-redundant and cofinite, then `φ ∈ A` for any
atomization `A` of `M`." Paper proof: by Prop 4.37 (1) a non-redundant cofinite atom is
non-weakly-redundant, and Cor 4.10 applies. -/
theorem cor_4_38 {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A)
    {φ : Atom C} (hnr : φ ∈ P.NRM) (hcof : φ.Ucᶜ.Finite) : φ ∈ A :=
  cor_4_10_subset h ⟨(mem_IrrSet.mp hnr).1, fun hwr =>
    (mem_IrrSet.mp hnr).2 (P.prop_4_37_1 hcof (mem_IrrSet.mp hnr).1 hwr)⟩

/-- **Prop 4.35**: "Let `C` be a set of constants and let `R` be a finite set of finite
duples over `C`. Let `M = F_C(R)`. If `φ` is a coinfinite atom compatible with `M`, it is
weakly redundant with `M`." `M` is a finitely generated semilattice atomized by a set of
atoms `A` that atomizes the freest model of `R⁺` (Def 3.12). -/
theorem prop_4_35 {P : Presentation C M} (hT : P.T = TermSet.fin C) (R : List (Duple C))
    (hR : ∀ r ∈ R, IsFGDuple r) {A : Set (Atom C)} (h : Atomizes P A)
    (hA : IsFreest P.T {d | d ∈ R} A) {φ : Atom C} (hφ : φ ∈ P.Omega)
    (hco : φ.Ucᶜ.Infinite) : φ ∈ P.WRM := by
  have hΩ : P.Omega = _root_.Omega (TermSet.fin C) A := by rw [h.Omega_eq, hT]
  have hW : P.WRM = WRSetM (TermSet.fin C) A := by rw [wrM_eq h, hT]
  rw [hT] at hA
  rw [hW]
  refine prop_4_35_theory hR hA ?_ hco
  rw [← hΩ]
  exact hφ

end Presentation
