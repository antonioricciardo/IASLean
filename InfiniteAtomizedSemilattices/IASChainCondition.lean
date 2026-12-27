/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASChainCondition.lean — semilattices with no infinite ascending chain of terms (paper §4).

Formalizes the first statement of Cor 4.28 (`corollary:ascending_chain_least_atomization`),
"every atom `φ ∈ Ω(M)`, `φ ≠ ⊖_C`, is pinned by a finite term of `T`", with its proof, and
the paragraph after Cor 4.28: `M` is both finitely generated and complete, and both readings
of `M` have the same compatible atoms and the same atomizations. Cor 4.28 itself
(`Presentation.cor_4_28`) is in IASLimitAtoms, after Cor 4.27, from which the paper derives
it.

Design choices:
* The hypothesis "there is no infinite ascending chain of terms of `T`, distinct in `M`" is
  `AscendingChainCondition` (IASPinned); "the hypothesis of Corollary 4.28 does not depend
  on `T`" is `acc_iff_no_chain`.
* The two readings are two presentations `P₁ P₂ : Presentation C M` of the same semilattice
  with the same constants (`∀ c, P₁.constM c = P₂.constM c`), `P₁` with finite terms
  (`P₁.T.IsFinitary`) and `P₂` with every non-empty set of constants as a term
  (`P₂.T.IsComplete`). The hypothesis on `P₁` is not used by the argument, which works
  whenever the terms of `P₁` are terms of `P₂`; it is kept as `_hT₁`. A finite duple is
  positive in one reading if and only if it is in the other
  (`Presentation.nu_eq_of_constM_eq`, IASTermsMonotone); an atomization for `P₂` is one for
  `P₁` by `atomizes_mono_terms`.

Choice: "among their values in `M` there is a maximal one, `ν_M(u₀)`; otherwise, we could
build an infinite ascending chain of such terms" is `exists_maximal_of_acc`, through
`wellFounded_gt_of_acc`, which uses Mathlib's `wellFounded_iff_isEmpty_descending_chain`:
dependent choice, as in the paper's step. Every statement of this file depends on it.
-/
module

public import InfiniteAtomizedSemilattices.IASPinned
public import InfiniteAtomizedSemilattices.IASTermsMonotone
public import Mathlib.Order.WellFounded

/-!
# IASLean §4 — no infinite ascending chain of terms (Cor 4.28, first statement, and the
paragraph after it)

* `wellFounded_gt_of_acc`, `exists_maximal_of_acc` — every non-empty subset of `M` has a
  maximal element.
* `exists_finite_join_of_acc` — "every non-empty set `U` of constants has a join in `M`,
  equal to `ν_M(u₀)` for some finite `u₀ ⊆ U`"; `complete_and_finitelyGenerated_of_acc` —
  "`M` is both finitely generated and complete".
* `exists_finite_pins_of_acc`, `pinned_of_acc` — the first statement of **Cor 4.28**.
* `const_term_mem_posTh_iff`, `readings_Omega_eq_of_acc`, `readings_atomizes_iff_of_acc`,
  `readings_agree_of_acc` — "both readings of `M` have the same compatible atoms and the
  same atomizations".
-/

@[expose] public section

universe u v

variable {C : Type u}

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-!
## Maximal elements
-/

/-- If `M` has no infinite ascending chain of terms, `>` is well founded on `M`
(Mathlib's `wellFounded_iff_isEmpty_descending_chain`: dependent choice). -/
theorem wellFounded_gt_of_acc (P : Presentation C M) (hacc : P.AscendingChainCondition) :
    WellFounded ((· > ·) : M → M → Prop) := by
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ => ?_⟩
  exact (P.acc_iff_no_chain).mp hacc ⟨f, hf⟩

/-- Proof of Cor 4.28: "among their values in `M` there is a maximal one …; otherwise,
we could build an infinite ascending chain of such terms, distinct in `M`": every non-empty
subset of `M` has a maximal element. -/
theorem exists_maximal_of_acc (P : Presentation C M) (hacc : P.AscendingChainCondition)
    {S : Set M} (hS : S.Nonempty) : ∃ a ∈ S, ∀ x ∈ S, ¬ a < x := by
  obtain ⟨a, ha, hmin⟩ := (P.wellFounded_gt_of_acc hacc).has_min S hS
  exact ⟨a, ha, fun x hx => hmin x hx⟩

/-!
## `M` is finitely generated and complete (paragraph after Cor 4.28)
-/

/-- Paragraph after Cor 4.28: "as in its proof, every non-empty set `U` of constants has
a join in `M`, equal to `ν_M(u₀)` for some finite `u₀ ⊆ U`". As in the proof of Cor 4.28:
the finite non-empty subsets of `U` are terms of `T`; among their values there is a maximal
one, `ν_M(u₀)`; for every `c ∈ U`, "`ν_M(u₀ ∪ {c}) ≥ ν_M(u₀)`, so both are equal by
maximality, that is, `M ⊨ c ≤ u₀`". Hence `ν_M(u₀)` is an upper bound of `U`, and the least
one, since every upper bound of `U` is above the constants of `u₀`. -/
theorem exists_finite_join_of_acc (P : Presentation C M) (hacc : P.AscendingChainCondition)
    {U : Set C} (hU : U.Nonempty) :
    ∃ u : Free P.T, u.constants ⊆ U ∧ u.constants.Finite ∧
      IsLUB (P.constM '' U) (P.nu u) := by
  have hSne : ({x | ∃ u : Free P.T, u.constants ⊆ U ∧ u.constants.Finite ∧ P.nu u = x} :
      Set M).Nonempty := by
    obtain ⟨c, hc⟩ := hU
    refine ⟨P.constM c, Free.const P.T c, ?_, ?_, rfl⟩
    · show ({c} : Set C) ⊆ U
      exact Set.singleton_subset_iff.mpr hc
    · show ({c} : Set C).Finite
      exact Set.finite_singleton c
  obtain ⟨x, hxS, hmax⟩ := P.exists_maximal_of_acc hacc hSne
  obtain ⟨u₀, hu₀U, hu₀fin, rfl⟩ := hxS
  refine ⟨u₀, hu₀U, hu₀fin, ?_, ?_⟩
  · -- `ν(u₀)` is an upper bound of `U`
    rintro y ⟨c, hcU, rfl⟩
    have hu₁U : (u₀ ⊔ Free.const P.T c).constants ⊆ U := by
      show u₀.constants ∪ {c} ⊆ U
      exact Set.union_subset hu₀U (Set.singleton_subset_iff.mpr hcU)
    have hu₁fin : (u₀ ⊔ Free.const P.T c).constants.Finite := by
      show (u₀.constants ∪ {c}).Finite
      exact hu₀fin.union (Set.finite_singleton c)
    have hle : P.nu u₀ ≤ P.nu (u₀ ⊔ Free.const P.T c) := P.nu_mono le_sup_left
    have hnlt : ¬ P.nu u₀ < P.nu (u₀ ⊔ Free.const P.T c) :=
      hmax _ ⟨u₀ ⊔ Free.const P.T c, hu₁U, hu₁fin, rfl⟩
    have heq : P.nu (u₀ ⊔ Free.const P.T c) = P.nu u₀ := by
      by_contra hne
      exact hnlt (lt_of_le_of_ne hle (Ne.symm hne))
    rw [← heq]
    refine P.prop_2_14_1 (u₀ ⊔ Free.const P.T c) ?_
    show c ∈ u₀.constants ∪ {c}
    exact Set.mem_union_right _ (Set.mem_singleton c)
  · -- and the least one
    intro y hy
    refine (P.isLUB_constM_image u₀).2 ?_
    rintro z ⟨c, hc, rfl⟩
    exact hy ⟨c, hu₀U hc, rfl⟩

/-- Paragraph after Cor 4.28: "hence `M` is both finitely generated and complete"
(Defs 2.1 and 2.2). -/
theorem complete_and_finitelyGenerated_of_acc (P : Presentation C M)
    (hacc : P.AscendingChainCondition) : P.Complete ∧ P.FinitelyGenerated := by
  constructor
  · intro U hU
    obtain ⟨u, -, -, hlub⟩ := P.exists_finite_join_of_acc hacc hU
    exact ⟨P.nu u, hlub⟩
  · intro x
    obtain ⟨t, rfl⟩ := P.nu_surjective x
    obtain ⟨u, -, hufin, hlub⟩ := P.exists_finite_join_of_acc hacc t.constants_nonempty
    exact ⟨u, hufin, hlub.unique (P.isLUB_constM_image t)⟩

/-!
## The first statement of Cor 4.28
-/

/-- The first statement of **Cor 4.28**: if there is no infinite ascending chain of
terms of `T`, distinct in `M`, every atom `φ ≠ ⊖_C` "is pinned by a finite term of `T`". As
in the paper: `C ∖ Uᶜ(φ)` is non-empty, and among the values of its finite non-empty subsets
"there is a maximal one, `ν_M(u₀)` … For every `c ∈ C ∖ Uᶜ(φ)`, … `M ⊨ c ≤ u₀`. Hence `u₀`
pins `φ`". (`φ ∈ Ω(M)` is not used.) -/
theorem exists_finite_pins_of_acc [Nonempty C] (P : Presentation C M)
    (hacc : P.AscendingChainCondition) {φ : Atom C} (hne : φ ≠ Atom.zero C) :
    ∃ s : Free P.T, s.constants.Finite ∧ P.Pins s φ := by
  obtain ⟨u, huU, hufin, hlub⟩ :=
    P.exists_finite_join_of_acc hacc (Atom.compl_nonempty_of_ne_zero hne)
  exact ⟨u, hufin, fun c hc => huU hc, fun c hc => hlub.1 ⟨c, hc, rfl⟩⟩

/-- If there is no infinite ascending chain of terms of `T`, distinct in `M`, every atom
of `Ω(M)` other than `⊖_C` is pinned by a term (Cor 4.28). -/
theorem pinned_of_acc [Nonempty C] (P : Presentation C M) (hacc : P.AscendingChainCondition) :
    P.Pinned := by
  intro φ _ hne
  obtain ⟨s, -, hs⟩ := P.exists_finite_pins_of_acc hacc hne
  exact ⟨s, hs⟩

/-!
## Both readings have the same compatible atoms and the same atomizations (paragraph
after Cor 4.28)
-/

/-- A duple `(c, t)` of two readings of `M` with the same constants is positive in one if
and only if it is in the other: "the value `ν_{M;T}(t)` … does not depend on `T`" (prose
after Def 2.6, `nu_eq_of_constM_eq`). -/
theorem const_term_mem_posTh_iff (P P' : Presentation C M)
    (hc : ∀ c, P.constM c = P'.constM c) {X : Set C} (hX : P.T.mem X) (hX' : P'.T.mem X)
    (c : C) :
    (({c}, X) : Duple C) ∈ P.posTh ↔ (({c}, X) : Duple C) ∈ P'.posTh := by
  constructor
  · rintro ⟨_, _, hle⟩
    have hle' : P.constM c ≤ P.nu ⟨X, hX⟩ := hle
    refine ⟨P'.T.singleton_mem c, hX', ?_⟩
    show P'.constM c ≤ P'.nu ⟨X, hX'⟩
    rw [← hc c, ← P.nu_eq_of_constM_eq P' hc hX hX']
    exact hle'
  · rintro ⟨_, _, hle⟩
    have hle' : P'.constM c ≤ P'.nu ⟨X, hX'⟩ := hle
    refine ⟨P.T.singleton_mem c, hX, ?_⟩
    show P.constM c ≤ P.nu ⟨X, hX⟩
    rw [hc c, P.nu_eq_of_constM_eq P' hc hX hX']
    exact hle'

/-- Paragraph after Cor 4.28: "both readings of `M` have the same compatible atoms", for
the reading `P₁` with finite terms and the reading `P₂` with every non-empty set of constants
as a term. As in the paper: "let `(s, t)` be a duple and let `t₀ ⊆ t` be finite with
`ν_M(t₀) = ν_M(t)`". If `(s, t)` is positive, so is the finite duple `(c, t₀)` for every
`c ∈ C(s)`; an atom compatible with `P₁` and lower than `s` is lower than some `c ∈ C(s)`,
hence lower than `t₀ ⊆ t`, and does not discriminate `(s, t)`. Conversely, a duple of `P₁` is
a duple of `P₂`, positive in one if and only if it is in the other. -/
theorem readings_Omega_eq_of_acc (P₁ P₂ : Presentation C M)
    (hc : ∀ c, P₁.constM c = P₂.constM c) (_hT₁ : P₁.T.IsFinitary)
    (hT₂ : P₂.T.IsComplete) (hacc : P₁.AscendingChainCondition) :
    P₁.Omega = P₂.Omega := by
  have hacc₂ : P₂.AscendingChainCondition :=
    (P₂.acc_iff_no_chain).mpr ((P₁.acc_iff_no_chain).mp hacc)
  apply Set.Subset.antisymm
  · intro φ hφ
    have hcomp : Compatible P₁.posTh φ := hφ
    intro r hr hlo
    by_contra hno
    obtain ⟨h1, h2, hle⟩ := hr
    obtain ⟨u, huU, hufin, hlub⟩ :=
      P₂.exists_finite_join_of_acc hacc₂ (P₂.T.nonempty_of_mem h2)
    have hu : P₂.nu u = P₂.nu ⟨r.2, h2⟩ := hlub.unique (P₂.isLUB_constM_image ⟨r.2, h2⟩)
    obtain ⟨c, hcr, hcU⟩ := hlo
    have hmem₁ : P₁.T.mem u.constants :=
      P₁.T.mem_of_finite_of_nonempty hufin u.constants_nonempty
    have hpos₂ : (({c}, u.constants) : Duple C) ∈ P₂.posTh := by
      refine ⟨P₂.T.singleton_mem c, u.2, ?_⟩
      show P₂.constM c ≤ P₂.nu u
      have h3 : P₂.constM c ≤ P₂.nu ⟨r.1, h1⟩ := P₂.prop_2_14_1 ⟨r.1, h1⟩ hcr
      exact h3.trans (hle.trans hu.symm.le)
    have hpos₁ : (({c}, u.constants) : Duple C) ∈ P₁.posTh :=
      (const_term_mem_posTh_iff P₁ P₂ hc hmem₁ u.2 c).mpr hpos₂
    have hfire : φ.loSet u.constants :=
      hcomp (({c}, u.constants) : Duple C) hpos₁ ((Atom.loSet_singleton φ c).mpr hcU)
    exact hno (Atom.loSet_mono huU hfire)
  · intro φ hφ
    have hcomp : Compatible P₂.posTh φ := hφ
    refine Compatible.anti ?_ hcomp
    rintro r ⟨h1, h2, hle⟩
    have h1' : P₂.T.mem r.1 := hT₂ _ (P₁.T.nonempty_of_mem h1)
    have h2' : P₂.T.mem r.2 := hT₂ _ (P₁.T.nonempty_of_mem h2)
    refine ⟨h1', h2', ?_⟩
    rw [← P₁.nu_eq_of_constM_eq P₂ hc h1 h1', ← P₁.nu_eq_of_constM_eq P₂ hc h2 h2']
    exact hle

/-- Paragraph after Cor 4.28: "both readings of `M` have … the same atomizations". (⇒)
`A ⊆ Ω(M)` by the first claim, (AS6) does not mention the terms, and for (AS3): if `(t, s)`
is negative in `P₂`, let `s₀ ⊆ s` be finite with `ν_M(s₀) = ν_M(s)` and `c` a constant of `t`
with `c ≰ s₀`, so that the finite duple `(c, s₀)` is negative and an atom `ψ ∈ A`
discriminates it. It is lower than `t`; if it were lower than a constant `d` of `s`, it would
discriminate the duple `(d, s₀)`, which "is positive". (⇐) "every atomization of `M` with
respect to `T′` is also an atomization of `M` with respect to `T`" (prose after Prop 2.13,
`atomizes_mono_terms`). -/
theorem readings_atomizes_iff_of_acc (P₁ P₂ : Presentation C M)
    (hc : ∀ c, P₁.constM c = P₂.constM c) (_hT₁ : P₁.T.IsFinitary)
    (hT₂ : P₂.T.IsComplete) (hacc : P₁.AscendingChainCondition) (A : Set (Atom C)) :
    Atomizes P₁ A ↔ Atomizes P₂ A := by
  have hΩ := readings_Omega_eq_of_acc P₁ P₂ hc _hT₁ hT₂ hacc
  have hacc₂ : P₂.AscendingChainCondition :=
    (P₂.acc_iff_no_chain).mpr ((P₁.acc_iff_no_chain).mp hacc)
  constructor
  · intro h₁
    have hA : A ⊆ P₂.Omega := by
      rw [← hΩ]
      exact h₁.subset_Omega
    refine atomizes_iff_as3_and_cover.mpr ⟨?_, (spawns_iff_cover P₁.T A).mp h₁.as6⟩
    intro t s
    constructor
    · intro hle ψ hψA hψt
      have hcomp : Compatible P₂.posTh ψ := hA hψA
      exact hcomp _ ((P₂.pair_mem_posTh t s).mpr hle) hψt
    · intro hord
      by_contra hnle
      obtain ⟨s₀, hs₀s, hs₀fin, hlub⟩ := P₂.exists_finite_join_of_acc hacc₂ s.constants_nonempty
      have hs₀ : P₂.nu s₀ = P₂.nu s := hlub.unique (P₂.isLUB_constM_image s)
      have hmem₁ : P₁.T.mem s₀.constants :=
        P₁.T.mem_of_finite_of_nonempty hs₀fin s₀.constants_nonempty
      -- a constant `c` of `t` with `c ≰ ν(s₀)`
      have hex : ∃ c ∈ t.constants, ¬ P₂.constM c ≤ P₂.nu s₀ := by
        by_contra hcon
        apply hnle
        rw [← hs₀]
        refine (P₂.isLUB_constM_image t).2 ?_
        rintro x ⟨c, hct, rfl⟩
        by_contra hlt
        exact hcon ⟨c, hct, hlt⟩
      obtain ⟨c, hct, hcs₀⟩ := hex
      -- the finite duple `(c, s₀)` is negative in `P₁`
      have hneg₁ : (({c}, s₀.constants) : Duple C) ∉ P₁.posTh := by
        intro hpos₁
        obtain ⟨_, _, hle⟩ := (const_term_mem_posTh_iff P₁ P₂ hc hmem₁ s₀.2 c).mp hpos₁
        have hle' : P₂.constM c ≤ P₂.nu s₀ := hle
        exact hcs₀ hle'
      -- so (AS3 for `P₁`) some `ψ ∈ A` discriminates it
      have hnord : ¬ atOrder A ({c} : Set C) s₀.constants := by
        intro hord'
        apply hneg₁
        have hle₁ : P₁.nu (Free.const P₁.T c) ≤ P₁.nu ⟨s₀.constants, hmem₁⟩ :=
          (h₁.as3 (Free.const P₁.T c) ⟨s₀.constants, hmem₁⟩).mpr hord'
        exact ⟨P₁.T.singleton_mem c, hmem₁, hle₁⟩
      have hex2 : ∃ ψ ∈ A, ψ.loSet {c} ∧ ¬ ψ.loSet s₀.constants := by
        by_contra hcon
        apply hnord
        intro ψ hψA hψc
        by_contra hno
        exact hcon ⟨ψ, hψA, hψc, hno⟩
      obtain ⟨ψ, hψA, hψc, hψs₀⟩ := hex2
      -- `ψ` is lower than `t` (at `c`), hence lower than `s` at some `d`
      have hψt : ψ.loSet t.constants := ⟨c, hct, (Atom.loSet_singleton ψ c).mp hψc⟩
      obtain ⟨d, hds, hdψ⟩ := hord ψ hψA hψt
      -- `(d, s₀)` is positive in `P₂` (`d ≤ ν(s) = ν(s₀)`), hence in `P₁`
      have hpos₂ : (({d}, s₀.constants) : Duple C) ∈ P₂.posTh := by
        refine ⟨P₂.T.singleton_mem d, s₀.2, ?_⟩
        show P₂.constM d ≤ P₂.nu s₀
        exact (P₂.prop_2_14_1 s hds).trans hs₀.symm.le
      have hpos₁ : (({d}, s₀.constants) : Duple C) ∈ P₁.posTh :=
        (const_term_mem_posTh_iff P₁ P₂ hc hmem₁ s₀.2 d).mpr hpos₂
      have hcomp₁ : Compatible P₁.posTh ψ := h₁.subset_Omega hψA
      exact hψs₀ (hcomp₁ (({d}, s₀.constants) : Duple C) hpos₁
        ((Atom.loSet_singleton ψ d).mpr hdψ))
  · intro h₂
    exact P₁.atomizes_mono_terms P₂ hc (fun X hX => hT₂ X (P₁.T.nonempty_of_mem hX)) h₂

/-- Paragraph after Cor 4.28: if there is no infinite ascending chain of terms, distinct
in `M`, "both readings of `M` have the same compatible atoms and the same atomizations". -/
theorem readings_agree_of_acc (P₁ P₂ : Presentation C M)
    (hc : ∀ c, P₁.constM c = P₂.constM c) (_hT₁ : P₁.T.IsFinitary)
    (hT₂ : P₂.T.IsComplete) (hacc : P₁.AscendingChainCondition) :
    P₁.Omega = P₂.Omega ∧ ∀ A : Set (Atom C), (Atomizes P₁ A ↔ Atomizes P₂ A) :=
  ⟨readings_Omega_eq_of_acc P₁ P₂ hc _hT₁ hT₂ hacc,
    fun A => readings_atomizes_iff_of_acc P₁ P₂ hc _hT₁ hT₂ hacc A⟩

end Presentation

