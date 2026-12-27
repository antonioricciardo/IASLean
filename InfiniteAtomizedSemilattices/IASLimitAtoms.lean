/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASLimitAtoms.lean — chains of atoms, limit atoms and Thm 4.31 (paper §4).

Formalizes Prop 4.25 (`proposition:reduntant_not_union_infinite_atom_chain`), Prop 4.26
(`proposition:ascending_chain_terms`), Cor 4.27, Cor 4.28
(`corollary:ascending_chain_least_atomization`), Prop 4.29
(`proposition:limit_atom_finite_generated`), Def 4.30, Thm 4.31
(`theorem:finitely_generated_join_redundant`) and the last statement of the proof of
Prop 4.33, "`S` itself is atomized by `NR(S)`"; Prop 4.33 itself is in IASFreestCompletion.
The text of Rem 4.32 is in a docstring at the end; its claims are proved in IASBirkhoffFrink
and in the appendix modules.

Design choices:
* "Finitely generated" is the hypothesis `hfin : T.IsFinitary`: the terms are finite, as the
  text stipulates at the beginning of §4.
* The ascending chain of atoms `φ₀ < φ₁ < ⋯` of the text (Def 3.1: `φ < ψ` if
  `Uᶜ(φ) ⊋ Uᶜ(ψ)`) is a strictly decreasing sequence of upper constant segments;
  `AscendingChain` is stated on `Uᶜ`.
* Thm 4.31 is proved as in the text, by transfinite recursion on the ordinals below the
  successor cardinal `κ` of `2^|C|`. These ordinals are the well-ordered type
  `κ.ord.ToType`, and the recursion is well-founded recursion on it (`atomChain`). The
  successor and limit steps of the text are told apart by whether the intersection of the
  upper constant segments built so far is the segment of one of the atoms built
  (`nextAtom`); the limit step uses Prop 4.29.

Choice: `Exists.choose` in `nextAtom` (the atom chosen at a successor step) and in the two
chain constructions of Prop 4.25 and Prop 4.26, where the text chooses as well;
`redundantM_notUnionNR_const` and `limit_mem_Omega_of_chain` use no choice. Cor 4.28 uses
the dependent choice of IASChainCondition.
-/
module

public import InfiniteAtomizedSemilattices.IASCompletions
public import InfiniteAtomizedSemilattices.IASChainCondition
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# IASLean §4 — chains of atoms, limit atoms and Theorem 4.31 (Prop 4.25 – Thm 4.31)

* `AscendingChain`, and decreasing sequences of sets.
* `exists_min_trace`, `chain_inter_finite_nonempty`, `exists_trace_empty_of_chain` — "the
  sets `C(t) ∩ Uᶜ(φ)` are finite, non-empty and totally ordered by inclusion, so there is a
  least one among them" (proof of Prop 4.29).
* `limit_mem_Omega_of_chain`, `limit_mem_Omega_and_wrDiscrM_of_ascendingChain` — Prop 4.29
  for a family of atoms and for an infinite ascending chain.
* `redundantM_has_narrower`, `redundantM_notUnionNR_const` — the two facts on redundant atoms
  of the proof of Thm 4.31.
* `exists_redundantM_notUnionNR_narrower`, `prop_4_25_theory` — **Prop 4.25**, carrier-free;
  `prop_4_26_theory` — **Prop 4.26**, carrier-free.
* `prop_4_29_discriminates`, `prop_4_29_mem_Omega`, `prop_4_29_wrDiscr`,
  `prop_4_29_weaklyRedundant`, `prop_4_29_theory`, `prop_4_29_ascending` — **Prop 4.29**,
  carrier-free.
* `LimitAtom` — **Def 4.30**; `LimitAtom.weaklyRedundantM`.
* `nextAtom`, `atomChain`, `atomChain_inv`, `thm_4_31_theory` — **Thm 4.31**, carrier-free;
  `isJoinOf_nrSetM_of_mem_Omega_of_finitary`.
* For a presented semilattice: `Presentation.prop_4_29_clauses`, `Presentation.prop_4_29` —
  **Prop 4.29**; `Presentation.thm_4_31` — **Thm 4.31**; `Presentation.prop_4_33_atomizes`;
  `Presentation.prop_4_25` — **Prop 4.25**; `Presentation.prop_4_26` — **Prop 4.26**;
  `Presentation.cor_4_27` — **Cor 4.27**; `Presentation.cor_4_28` — **Cor 4.28**; and the
  text of Rem 4.32.
-/

@[expose] public section

universe u v

variable {C : Type u}

/-!
## Ascending chains of atoms

An ascending chain of atoms `φ₀ < φ₁ < φ₂ < ⋯` (Def 3.1: `φ < ψ` if `Uᶜ(φ) ⊋ Uᶜ(ψ)`) is a
strictly decreasing sequence of upper constant segments.
-/

/-- An infinite ascending chain of atoms `φ₀ < φ₁ < φ₂ < ⋯` (Props 4.25 and 4.29):
`Uᶜ(φ_{i+1}) ⊊ Uᶜ(φ_i)` for every `i` (Def 3.1). -/
def AscendingChain (f : ℕ → Atom C) : Prop :=
  ∀ i, (f (i + 1)).Uc ⊂ (f i).Uc

/-- A sequence of sets with `D_{i+1} ⊆ D_i` for every `i` is decreasing. -/
theorem antitone_of_succ_subset {α : Type*} {D : ℕ → Set α}
    (hdec : ∀ i, D (i + 1) ⊆ D i) : ∀ {i j : ℕ}, i ≤ j → D j ⊆ D i := by
  have hstep : ∀ k i, D (i + k) ⊆ D i := by
    intro k
    induction k with
    | zero => exact fun i x hx => hx
    | succ k ih => exact fun i => (hdec (i + k)).trans (ih i)
  intro i j h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact hstep k i

/-- The sets of a decreasing sequence are totally ordered by inclusion. -/
theorem subset_total_of_succ_subset {α : Type*} {D : ℕ → Set α}
    (hdec : ∀ i, D (i + 1) ⊆ D i) (i j : ℕ) :
    D i ⊆ D j ∨ D j ⊆ D i := by
  rcases Nat.le_total i j with h | h
  · exact Or.inr (antitone_of_succ_subset hdec h)
  · exact Or.inl (antitone_of_succ_subset hdec h)

/-!
## Chains of finite non-empty sets

The step of the proof of Prop 4.29: "the sets `C(t) ∩ Uᶜ(φ)`, `φ ∈ Φ`, are finite and
non-empty. They are totally ordered by inclusion, because `Φ` is a chain, so there is a
least one among them, which is contained in every `Uᶜ(φ)` and hence in `U`". The least one
is found by induction on a bound of the cardinality.
-/

/-- `exists_min_trace` with a bound `n` on `|E ∩ D₀|`, for the induction. -/
theorem exists_min_trace_bounded {α : Type*} {E : Set α} (hE : E.Finite) :
    ∀ n : ℕ, ∀ 𝒮 : Set (Set α),
      (∀ D₁ ∈ 𝒮, ∀ D₂ ∈ 𝒮, D₁ ⊆ D₂ ∨ D₂ ⊆ D₁) →
      (∀ D ∈ 𝒮, (E ∩ D).Nonempty) →
      ∀ D₀ ∈ 𝒮, ∀ hfin : (E ∩ D₀).Finite, hfin.toFinset.card ≤ n →
      ∃ Dm ∈ 𝒮, ∀ D ∈ 𝒮, E ∩ Dm ⊆ E ∩ D := by
  intro n
  induction n with
  | zero =>
    intro 𝒮 _ hne D₀ hD₀ hfin hle
    obtain ⟨x, hx⟩ := hne D₀ hD₀
    have hpos : 0 < hfin.toFinset.card :=
      Finset.card_pos.mpr ⟨x, hfin.mem_toFinset.mpr hx⟩
    exact absurd (Nat.lt_of_lt_of_le hpos hle) (Nat.lt_irrefl 0)
  | succ n ih =>
    intro 𝒮 hchain hne D₀ hD₀ hfin hle
    by_cases hmin : ∀ D ∈ 𝒮, E ∩ D₀ ⊆ E ∩ D
    · exact ⟨D₀, hD₀, hmin⟩
    · have hex : ∃ D₁ ∈ 𝒮, ¬ (E ∩ D₀ ⊆ E ∩ D₁) := by
        by_contra hcon
        apply hmin
        intro D hD
        by_contra hno
        exact hcon ⟨D, hD, hno⟩
      obtain ⟨D₁, hD₁, hnsub⟩ := hex
      have hsub₁₀ : D₁ ⊆ D₀ := by
        rcases hchain D₀ hD₀ D₁ hD₁ with h | h
        · exact absurd (fun x hx => ⟨hx.1, h hx.2⟩) hnsub
        · exact h
      have htr : E ∩ D₁ ⊆ E ∩ D₀ := fun x hx => ⟨hx.1, hsub₁₀ hx.2⟩
      have htrne : E ∩ D₁ ≠ E ∩ D₀ := fun hEq =>
        hnsub fun x hx => hEq.symm ▸ hx
      have hss : E ∩ D₁ ⊂ E ∩ D₀ :=
        Set.ssubset_iff_subset_ne.mpr ⟨htr, htrne⟩
      have hfin₁ : (E ∩ D₁).Finite := hE.subset Set.inter_subset_left
      have hlt : hfin₁.toFinset.card < hfin.toFinset.card :=
        Finset.card_lt_card
          (Set.Finite.toFinset_ssubset_toFinset.mpr hss)
      exact ih 𝒮 hchain hne D₁ hD₁ hfin₁
        (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hlt hle))

/-- Proof of Prop 4.29: "the sets `C(t) ∩ Uᶜ(φ)`, `φ ∈ Φ`, are finite and non-empty.
They are totally ordered by inclusion, because `Φ` is a chain, so there is a least one among
them". Here `E` is a finite set and `𝒮` a non-empty chain of sets, each meeting `E`. -/
theorem exists_min_trace {α : Type*} {E : Set α} (hE : E.Finite)
    {𝒮 : Set (Set α)} (h𝒮 : 𝒮.Nonempty)
    (hchain : ∀ D₁ ∈ 𝒮, ∀ D₂ ∈ 𝒮, D₁ ⊆ D₂ ∨ D₂ ⊆ D₁)
    (hne : ∀ D ∈ 𝒮, (E ∩ D).Nonempty) :
    ∃ Dm ∈ 𝒮, ∀ D ∈ 𝒮, E ∩ Dm ⊆ E ∩ D := by
  obtain ⟨D₀, hD₀⟩ := h𝒮
  exact exists_min_trace_bounded hE _ 𝒮 hchain hne D₀ hD₀
    (hE.subset Set.inter_subset_left) (Nat.le_refl _)

/-- Proof of Prop 4.29: the least of the sets `E ∩ D`, `D ∈ 𝒮`, "is contained in every
`Uᶜ(φ)` and hence in `U`": the intersection of a non-empty chain of sets, each meeting a
finite set `E`, meets `E`. -/
theorem chain_inter_finite_nonempty {α : Type*} {E : Set α} (hE : E.Finite)
    {𝒮 : Set (Set α)} (h𝒮 : 𝒮.Nonempty)
    (hchain : ∀ D₁ ∈ 𝒮, ∀ D₂ ∈ 𝒮, D₁ ⊆ D₂ ∨ D₂ ⊆ D₁)
    (hne : ∀ D ∈ 𝒮, (E ∩ D).Nonempty) : (E ∩ ⋂₀ 𝒮).Nonempty := by
  obtain ⟨Dm, hDm, hmin⟩ := exists_min_trace hE h𝒮 hchain hne
  obtain ⟨x, hxE, hxD⟩ := hne Dm hDm
  refine ⟨x, hxE, ?_⟩
  intro D hD
  exact (hmin D hD ⟨hxE, hxD⟩).2

/-- The same for a family of sets indexed by a non-empty type and totally ordered by
inclusion, as it is used below: if the intersection does not meet a finite set `X`, some set
of the family does not. -/
theorem exists_trace_empty_of_chain {α : Type*} {X : Set α}
    (hXfin : X.Finite) {ι : Type*} [Nonempty ι] {D : ι → Set α}
    (hchain : ∀ i j, D i ⊆ D j ∨ D j ⊆ D i)
    (hno : ¬ (X ∩ ⋂ i, D i).Nonempty) : ∃ i, ¬ (X ∩ D i).Nonempty := by
  by_contra hcon
  apply hno
  have hall : ∀ D' ∈ Set.range D, (X ∩ D').Nonempty := by
    rintro D' ⟨i, rfl⟩
    by_contra hne'
    exact hcon ⟨i, hne'⟩
  have hchain' : ∀ D₁ ∈ Set.range D, ∀ D₂ ∈ Set.range D,
      D₁ ⊆ D₂ ∨ D₂ ⊆ D₁ := by
    rintro D₁ ⟨i, rfl⟩ D₂ ⟨j, rfl⟩
    exact hchain i j
  have hK := chain_inter_finite_nonempty hXfin (Set.range_nonempty D)
    hchain' hall
  rwa [Set.sInter_range] at hK

/-!
## Prop 4.29, compatibility, for a family of atoms
-/

/-- Prop 4.29, compatibility, for a family of atoms: if the atoms `f i ∈ Ω(S)`, `S`
finitely generated, have upper constant segments totally ordered by inclusion with non-empty
intersection `U`, the atom `ψ :< U` is compatible with `S`. If `(s, t)` is positive and
`ψ < s`, every `f i` is lower than `s`, hence than `t`, so the sets `C(t) ∩ Uᶜ(f i)` are
non-empty, and so is `C(t) ∩ U`. The intersection is given through the equation `hUeq`. -/
theorem limit_mem_Omega_of_chain {T : TermSet C} {A : Set (Atom C)}
    (hfin : T.IsFinitary) {ι : Type*} [Nonempty ι] {f : ι → Atom C}
    (hΩ : ∀ i, f i ∈ Omega T A)
    (hchain : ∀ i j, (f i).Uc ⊆ (f j).Uc ∨ (f j).Uc ⊆ (f i).Uc)
    {U : Set C} (hUeq : U = ⋂ i, (f i).Uc) (hU : U.Nonempty) :
    Atom.ofUc U hU ∈ Omega T A := by
  subst hUeq
  intro r hr hlo
  by_contra hno
  obtain ⟨c₀, hc₀r, hc₀U⟩ := hlo
  have hc₀U' : c₀ ∈ ⋂ i, (f i).Uc := hc₀U
  have hno' : ¬ (r.2 ∩ ⋂ i, (f i).Uc).Nonempty := hno
  obtain ⟨j, hj⟩ :=
    exists_trace_empty_of_chain (hfin r.2 hr.1.2) hchain hno'
  have hc₀j : c₀ ∈ (f j).Uc := Set.mem_iInter.mp hc₀U' j
  exact hj (hΩ j r hr ⟨c₀, hc₀r, hc₀j⟩)

/-! ## Prop 4.29 for an infinite ascending chain `φ₀ < φ₁ < φ₂ < ⋯` -/

/-- Engine of **Prop 4.29** for an infinite ascending chain: if the upper constant segments
of an ascending chain in `Ω(S)`, `S` finitely generated, have non-empty intersection `U`,
then `ψ :< U` is in `Ω(S)` and satisfies the first condition of weak redundancy. A duple
`(c, t)` discriminated by `ψ` is discriminated by an atom `φ_j` of the chain, which
differs from `ψ` because "every `Uᶜ(φ_i)` strictly contains `U`". The statement with
weak redundancy is `prop_4_29_ascending`, and the one for arbitrary chains
`prop_4_29_theory`, both below. -/
theorem limit_mem_Omega_and_wrDiscrM_of_ascendingChain {T : TermSet C} {A : Set (Atom C)}
    (hfin : T.IsFinitary)
    {f : ℕ → Atom C} (hchain : AscendingChain f)
    (hΩ : ∀ i, f i ∈ Omega T A) (hU : (⋂ i, (f i).Uc).Nonempty) :
    Atom.ofUc (⋂ i, (f i).Uc) hU ∈ Omega T A ∧
      WRDiscrM T A (Atom.ofUc (⋂ i, (f i).Uc) hU) := by
  have htot : ∀ i j, (f i).Uc ⊆ (f j).Uc ∨ (f j).Uc ⊆ (f i).Uc :=
    subset_total_of_succ_subset
      fun i => (Set.ssubset_iff_subset_ne.mp (hchain i)).1
  constructor
  · exact limit_mem_Omega_of_chain hfin hΩ htot rfl hU
  · intro c X hX hd
    have hcU : c ∈ ⋂ i, (f i).Uc := (Atom.loSet_singleton _ c).mp hd.1
    have hno' : ¬ (X ∩ ⋂ i, (f i).Uc).Nonempty := hd.2
    obtain ⟨j, hj⟩ := exists_trace_empty_of_chain (hfin X hX) htot hno'
    refine ⟨f j, hΩ j, ?_,
      (Atom.loSet_singleton _ c).mpr (Set.mem_iInter.mp hcU j), hj⟩
    -- `φ_j ≠ ψ`: otherwise `Uᶜ(φ_j) = U ⊆ Uᶜ(φ_{j+1})`
    intro hEq
    have h2 : (f j).Uc = ⋂ i, (f i).Uc := congrArg Atom.Uc hEq
    have h1 : (f j).Uc ⊆ (f (j + 1)).Uc := by
      rw [h2]
      exact Set.iInter_subset _ (j + 1)
    exact (Set.ssubset_iff_subset_ne.mp (hchain j)).2
      (Set.Subset.antisymm (Set.ssubset_iff_subset_ne.mp (hchain j)).1 h1)

/-!
## Two facts on redundant atoms (proof of Thm 4.31)
-/

/-- Proof of Thm 4.31: "since `φ` is redundant, we can necessarily write it as a join of
atoms in `Ω(S)` different from `φ`, from which we deduce that for every `c ∈ Uᶜ(φ)` there
must be an atom `ψ_c ∈ Ω(S)` with `φ < ψ_c < c`". -/
theorem redundantM_has_narrower {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (hred : RedundantM T A φ) {c : C} (hc : c ∈ φ.Uc) :
    ∃ ψ ∈ Omega T A, ψ.Uc ⊂ φ.Uc ∧ c ∈ ψ.Uc := by
  obtain ⟨ψ, hψΩ, -, hψss, hcψ⟩ := Reducible.exists_component hred hc
  exact ⟨ψ, hψΩ, hψss, hcψ⟩

/-- Proof of Thm 4.31: if `φ` is redundant with `S` and is not a union of atoms
non-redundant with `S`, "there is a constant `c ∈ Uᶜ(φ)` such that if `ψ ∈ Ω(S)` is an atom
with `φ < ψ < c`, then `ψ` is redundant with `S`". Otherwise, "if we were able to find one
`ψ_c` that is non-redundant with `S`, for every `c ∈ Uᶜ(φ)`, we could write `φ = ▽_c ψ_c`".
Stated for the atoms `ψ` with `Uᶜ(ψ) ⊆ Uᶜ(φ)`; no atom is chosen: the union is over the set
`{ψ ∈ NR(S) : Uᶜ(ψ) ⊆ Uᶜ(φ)}`. -/
theorem redundantM_notUnionNR_const {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (hred : RedundantM T A φ)
    (hnot : ¬ Reducible φ (NRSetM T A)) :
    ∃ c ∈ φ.Uc, ∀ ψ ∈ Omega T A, c ∈ ψ.Uc → ψ.Uc ⊆ φ.Uc →
      RedundantM T A ψ := by
  by_contra hcon
  apply hnot
  refine ⟨{ψ ∈ NRSetM T A | ψ.Uc ⊆ φ.Uc}, ?_, ?_⟩
  · rintro ψ ⟨hψNR, -⟩
    refine mem_diff_singleton_of_ne hψNR ?_
    intro hEq
    exact hψNR.2 (hEq.symm ▸ hred)
  · apply Set.Subset.antisymm
    · intro c hc
      have hex : ∃ ψ, ψ ∈ Omega T A ∧ c ∈ ψ.Uc ∧ ψ.Uc ⊆ φ.Uc ∧
          ¬ RedundantM T A ψ := by
        by_contra hcon2
        apply hcon
        refine ⟨c, hc, ?_⟩
        intro ψ hψΩ hcψ hψsub
        by_contra hψnr
        exact hcon2 ⟨ψ, hψΩ, hcψ, hψsub, hψnr⟩
      obtain ⟨ψ, hψΩ, hcψ, hψsub, hψnr⟩ := hex
      have hmem : ψ ∈ {χ ∈ NRSetM T A | χ.Uc ⊆ φ.Uc} :=
        ⟨⟨hψΩ, hψnr⟩, hψsub⟩
      exact Set.mem_biUnion hmem hcψ
    · intro c hc
      obtain ⟨ψ, hψmem, hcψ⟩ := Set.mem_iUnion₂.mp hc
      obtain ⟨-, hsub⟩ := hψmem
      exact hsub hcψ

/-!
## Prop 4.25 and Prop 4.26, carrier-free

The constructions choose, as the paper does: one atom at each step of the chain of
Prop 4.25, and one constant in each `Uᶜ(φ_i) ∖ Uᶜ(φ_{i+1})` in Prop 4.26 ("invoking the axiom
of choice").
-/

/-- The step of the proof of Prop 4.25: if `φ` is redundant with `M` and is not a union
of atoms non-redundant with `M`, "it is a union of atoms in `Ω(M)`. Since `φ` is not a union
of non-redundant atoms, at least one of these atoms must be redundant and must not be
decomposable as a union of non-redundant atoms". Otherwise `φ` would be the union of the
non-redundant atoms `χ` with `Uᶜ(χ) ⊆ Uᶜ(φ)`. -/
theorem exists_redundantM_notUnionNR_narrower {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (hred : RedundantM T A φ) (hnot : ¬ Reducible φ (NRSetM T A)) :
    ∃ ψ : Atom C, ψ.Uc ⊂ φ.Uc ∧ RedundantM T A ψ ∧ ¬ Reducible ψ (NRSetM T A) := by
  by_contra hcon
  apply hnot
  refine ⟨{χ ∈ NRSetM T A | χ.Uc ⊆ φ.Uc}, ?_, ?_⟩
  · rintro χ ⟨hχNR, -⟩
    refine mem_diff_singleton_of_ne hχNR ?_
    intro hEq
    exact hχNR.2 (hEq.symm ▸ hred)
  · apply Set.Subset.antisymm
    · intro c hc
      -- an atom `ψ ≠ φ` of the union with `c ∈ Uᶜ(ψ)`
      obtain ⟨ψ, hψΩ, -, hψss, hcψ⟩ := Reducible.exists_component hred hc
      have hψsub : ψ.Uc ⊆ φ.Uc := (Set.ssubset_iff_subset_ne.mp hψss).1
      by_cases hψred : RedundantM T A ψ
      · -- a redundant `ψ` is a union of non-redundant atoms
        have hψun : Reducible ψ (NRSetM T A) := by
          by_contra hψnot
          exact hcon ⟨ψ, hψss, hψred, hψnot⟩
        obtain ⟨χ, hχNR, -, hχss, hcχ⟩ := Reducible.exists_component hψun hcψ
        have hmem : χ ∈ {χ' ∈ NRSetM T A | χ'.Uc ⊆ φ.Uc} :=
          ⟨hχNR, (Set.ssubset_iff_subset_ne.mp hχss).1.trans hψsub⟩
        exact Set.mem_biUnion hmem hcχ
      · have hmem : ψ ∈ {χ' ∈ NRSetM T A | χ'.Uc ⊆ φ.Uc} := ⟨⟨hψΩ, hψred⟩, hψsub⟩
        exact Set.mem_biUnion hmem hcψ
    · intro c hc
      obtain ⟨χ, hχmem, hcχ⟩ := Set.mem_iUnion₂.mp hc
      exact hχmem.2 hcχ

/-- **Prop 4.25**, carrier-free. As in the paper: "call such atom `φ₁`. Then `φ₁`
satisfies the same property, so by applying this process inductively, we eventually obtain
the desired chain `φ = φ₀ < φ₁ < φ₂ < ⋯`". One atom is chosen at each step (`choose`). -/
theorem prop_4_25_theory {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (hred : RedundantM T A φ) (hnot : ¬ Reducible φ (NRSetM T A)) :
    ∃ f : ℕ → Atom C, AscendingChain f ∧ f 0 = φ ∧ ∀ i, RedundantM T A (f i) := by
  have hstep : ∀ g : {ψ : Atom C // RedundantM T A ψ ∧ ¬ Reducible ψ (NRSetM T A)},
      ∃ g' : {ψ : Atom C // RedundantM T A ψ ∧ ¬ Reducible ψ (NRSetM T A)},
        g'.1.Uc ⊂ g.1.Uc := by
    rintro ⟨ψ, hψred, hψnot⟩
    obtain ⟨χ, hχss, hχred, hχnot⟩ := exists_redundantM_notUnionNR_narrower hψred hψnot
    exact ⟨⟨χ, hχred, hχnot⟩, hχss⟩
  choose next hnext using hstep
  let g₀ : {ψ : Atom C // RedundantM T A ψ ∧ ¬ Reducible ψ (NRSetM T A)} := ⟨φ, hred, hnot⟩
  let F : ℕ → {ψ : Atom C // RedundantM T A ψ ∧ ¬ Reducible ψ (NRSetM T A)} :=
    fun n => Nat.rec
      (motive := fun _ => {ψ : Atom C // RedundantM T A ψ ∧ ¬ Reducible ψ (NRSetM T A)})
      g₀ (fun _ g => next g) n
  have hFs : ∀ n, F (n + 1) = next (F n) := fun _ => rfl
  refine ⟨fun n => (F n).1, ?_, rfl, ?_⟩
  · intro i
    show ((F (i + 1)).1).Uc ⊂ ((F i).1).Uc
    rw [hFs i]
    exact hnext (F i)
  · intro i
    exact (F i).2.1

/-- **Prop 4.26**, carrier-free: there are finite terms `t₀, t₁, …` of `T` with
`(t_i, t_{i+1})` positive and `(t_{i+1}, t_i)` negative for every `i`. As in the paper, for
the chain `φ₀ < φ₁ < ⋯` of Prop 4.25: "select `c_{i+1} ∈ Uᶜ(φ_i) ∖ Uᶜ(φ_{i+1})` and define
`t_{i+1} = t_i ⊙ c_{i+1}`. It follows that `t_i ≤ t_{i+1}` in every semilattice and, since
`φ_i < t_{i+1}` but `φ_i ≮ t_i`, then `M ⊨ (t_{i+1} ≰ t_i)`". Here `t_i = {d_0, …, d_i}` with
`d_k ∈ Uᶜ(φ_k) ∖ Uᶜ(φ_{k+1})` chosen (`choose`), and `φ_{i+1}` discriminates
`(t_{i+1}, t_i)`. -/
theorem prop_4_26_theory {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C}
    (hred : RedundantM T A φ) (hnot : ¬ Reducible φ (NRSetM T A)) :
    ∃ t : ℕ → Set C,
      (∀ i, (t i).Finite ∧ (t i).Nonempty ∧ T.mem (t i)) ∧
      ∀ i, (t i, t (i + 1)) ∈ posTh T A ∧
        (t (i + 1), t i) ∈ negTh T A := by
  classical
  obtain ⟨f, hchain, -, hfred⟩ := prop_4_25_theory hred hnot
  have hdiff : ∀ i, ((f i).Uc \ (f (i + 1)).Uc).Nonempty := by
    intro i
    obtain ⟨hsub, hne⟩ := Set.ssubset_iff_subset_ne.mp (hchain i)
    by_contra hcon
    apply hne
    apply Set.Subset.antisymm hsub
    intro x hx
    by_contra hxmem
    exact hcon ⟨x, hx, hxmem⟩
  choose d hd using hdiff
  have hanti : ∀ {k j : ℕ}, k ≤ j → (f j).Uc ⊆ (f k).Uc := by
    intro k j h
    exact antitone_of_succ_subset (D := fun i => (f i).Uc)
      (fun i => (Set.ssubset_iff_subset_ne.mp (hchain i)).1) h
  have hIicfin : ∀ i : ℕ, (Set.Iic i).Finite := by
    intro i
    refine Set.Finite.subset (Finset.range (i + 1)).finite_toSet ?_
    intro k hk
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr (Set.mem_Iic.mp hk)))
  have htfin : ∀ i, (d '' Set.Iic i).Finite :=
    fun i => (hIicfin i).image d
  have htne : ∀ i, (d '' Set.Iic i).Nonempty := fun i =>
    ⟨d 0, Set.mem_image_of_mem d (Set.mem_Iic.mpr (Nat.zero_le i))⟩
  have htmem : ∀ i, T.mem (d '' Set.Iic i) := fun i =>
    T.mem_of_finite_of_nonempty (htfin i) (htne i)
  refine ⟨fun i => d '' Set.Iic i, fun i => ⟨htfin i, htne i, htmem i⟩, ?_⟩
  intro i
  constructor
  · -- positive: t i ⊆ t (i+1)
    refine ⟨⟨htmem i, htmem (i + 1)⟩, atOrder_of_subset A ?_⟩
    exact Set.image_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ i))
  · -- negative: discriminated by f (i+1) ∈ Ω
    refine mem_Omega_iff_discriminates_neg.mp (lem_4_8_redundant (hfred (i + 1)))
      _ ⟨htmem (i + 1), htmem i⟩ ?_
    constructor
    · exact ⟨d (i + 1),
        Set.mem_image_of_mem d (Set.mem_Iic.mpr (Nat.le_refl _)),
        (hd (i + 1)).1⟩
    · rintro ⟨x, hx, hxU⟩
      obtain ⟨k, hk, rfl⟩ := hx
      have hk' : k ≤ i := hk
      exact (hd k).2 (hanti (Nat.succ_le_succ hk') hxU)

/-! # Prop 4.29 for an arbitrary chain

Prop 4.29 is about a non-empty chain `Φ ⊆ Ω(S)` with no greatest element and
`U = ⋂_{φ ∈ Φ} Uᶜ(φ)`; here `U = ⋂₀ (Atom.Uc '' Φ)`, and "no greatest element" is the
hypothesis that no atom of `Φ` has upper constant segment `U`. The form for an infinite
ascending chain is `prop_4_29_ascending` below. -/

/-- A chain of atoms for the order of `Atom C` (inclusion of upper constant segments) has
its upper constant segments totally ordered by inclusion. -/
theorem chain_Uc_of_isChain {Φ : Set (Atom C)} (h : IsChain (· ≤ ·) Φ) :
    ∀ φ ∈ Φ, ∀ ψ ∈ Φ, φ.Uc ⊆ ψ.Uc ∨ ψ.Uc ⊆ φ.Uc := by
  intro φ hφ ψ hψ
  rcases h.total hφ hψ with hle | hle
  · exact Or.inl ((Atom.le_iff_Uc_subset φ ψ).mp hle)
  · exact Or.inr ((Atom.le_iff_Uc_subset ψ φ).mp hle)

/-- **Prop 4.29**, the step of its proof: for a non-empty chain `Φ` of atoms and
`U = ⋂_{φ ∈ Φ} Uᶜ(φ) ≠ ∅`, every duple `(s, t)` of a finitely generated `S` discriminated by
`ψ :< U` is discriminated by some atom of `Φ`. As in the paper: every `φ ∈ Φ` is lower than
`s`, and "there must be an atom `η ∈ Φ` such that `η ≮ t`. Assume otherwise … Then
`C(t) ∩ Uᶜ(φ)` is non-empty, for every `φ ∈ Φ` … there is a least one among them, which is
contained in every `Uᶜ(φ)` and hence in `U`. Then `C(t) ∩ Uᶜ(ψ)` is also non-empty. But this
contradicts that `ψ ≮ t`". The atoms of `Φ` need not be compatible with `S` here. -/
theorem prop_4_29_discriminates {T : TermSet C} (hfin : T.IsFinitary)
    {Φ : Set (Atom C)} (hΦne : Φ.Nonempty)
    (hchain : ∀ φ ∈ Φ, ∀ ψ ∈ Φ, φ.Uc ⊆ ψ.Uc ∨ ψ.Uc ⊆ φ.Uc)
    (hU : (⋂₀ (Atom.Uc '' Φ)).Nonempty) {r : Duple C} (hr : IsDupleOf T r)
    (hd : Discriminates (Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU) r) :
    ∃ φ ∈ Φ, Discriminates φ r := by
  obtain ⟨c₀, hc₀r, hc₀U⟩ := hd.1
  have hc₀U' : c₀ ∈ ⋂₀ (Atom.Uc '' Φ) := hc₀U
  by_contra hcon
  have hall : ∀ D ∈ Atom.Uc '' Φ, (r.2 ∩ D).Nonempty := by
    rintro D ⟨φ, hφΦ, rfl⟩
    by_contra hne
    apply hcon
    refine ⟨φ, hφΦ, ⟨c₀, hc₀r, Set.mem_sInter.mp hc₀U' _ ⟨φ, hφΦ, rfl⟩⟩, hne⟩
  have hchain' : ∀ D₁ ∈ Atom.Uc '' Φ, ∀ D₂ ∈ Atom.Uc '' Φ, D₁ ⊆ D₂ ∨ D₂ ⊆ D₁ := by
    rintro D₁ ⟨φ, hφ, rfl⟩ D₂ ⟨ψ, hψ, rfl⟩
    exact hchain φ hφ ψ hψ
  have h𝒮ne : (Atom.Uc '' Φ).Nonempty := hΦne.image _
  have hmeet : (r.2 ∩ ⋂₀ (Atom.Uc '' Φ)).Nonempty :=
    chain_inter_finite_nonempty (hfin r.2 hr.2) h𝒮ne hchain' hall
  exact hd.2 hmeet

/-- **Prop 4.29**, compatibility: for a non-empty chain `Φ ⊆ Ω(S)` of a finitely
generated `S` with `U = ⋂_{φ ∈ Φ} Uᶜ(φ) ≠ ∅`, the atom `ψ :< U` is in `Ω(S)`: a duple
discriminated by `ψ` is discriminated by an atom of `Φ`, so it is negative. The paper obtains
it from weak redundancy and Lem 4.8, for a chain with no greatest element; that hypothesis is
not needed for this clause. -/
theorem prop_4_29_mem_Omega {T : TermSet C} {A : Set (Atom C)} (hfin : T.IsFinitary)
    {Φ : Set (Atom C)} (hΦ : Φ ⊆ Omega T A) (hΦne : Φ.Nonempty)
    (hchain : ∀ φ ∈ Φ, ∀ ψ ∈ Φ, φ.Uc ⊆ ψ.Uc ∨ ψ.Uc ⊆ φ.Uc)
    (hU : (⋂₀ (Atom.Uc '' Φ)).Nonempty) :
    Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU ∈ Omega T A := by
  refine mem_Omega_iff_discriminates_neg.mpr ?_
  intro r hr hd
  obtain ⟨φ, hφΦ, hφd⟩ := prop_4_29_discriminates hfin hΦne hchain hU hr hd
  exact mem_Omega_iff_discriminates_neg.mp (hΦ hφΦ) r hr hφd

/-- **Prop 4.29**, the first condition of weak redundancy: if `U` is the upper constant
segment of no atom of `Φ` (the chain has no greatest element), every duple `(c, t)`
discriminated by `ψ :< U` "is discriminated by some other atom in `Ω(S)`", an atom of `Φ`. -/
theorem prop_4_29_wrDiscr {T : TermSet C} {A : Set (Atom C)} (hfin : T.IsFinitary)
    {Φ : Set (Atom C)} (hΦ : Φ ⊆ Omega T A) (hΦne : Φ.Nonempty)
    (hchain : ∀ φ ∈ Φ, ∀ ψ ∈ Φ, φ.Uc ⊆ ψ.Uc ∨ ψ.Uc ⊆ φ.Uc)
    (hU : (⋂₀ (Atom.Uc '' Φ)).Nonempty) (hnot : ∀ φ ∈ Φ, φ.Uc ≠ ⋂₀ (Atom.Uc '' Φ)) :
    WRDiscrM T A (Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU) := by
  refine wrDiscrM_iff.mpr ?_
  intro r hr hd
  obtain ⟨φ, hφΦ, hφd⟩ := prop_4_29_discriminates hfin hΦne hchain hU hr hd
  refine ⟨φ, hΦ hφΦ, fun hEq => hnot φ hφΦ ?_, hφd⟩
  rw [hEq, Atom.ofUc_Uc]

/-- **Prop 4.29**, the conclusion: if `U` is the upper constant segment of no atom of `Φ`
(the chain has no greatest element), `ψ :< U` is weakly redundant with `S`. The second
condition of weak redundancy holds because every atom of `Φ` is lower than every constant
of `U` and different from `ψ`. -/
theorem prop_4_29_weaklyRedundant {T : TermSet C} {A : Set (Atom C)} (hfin : T.IsFinitary)
    {Φ : Set (Atom C)} (hΦ : Φ ⊆ Omega T A) (hΦne : Φ.Nonempty)
    (hchain : ∀ φ ∈ Φ, ∀ ψ ∈ Φ, φ.Uc ⊆ ψ.Uc ∨ ψ.Uc ⊆ φ.Uc)
    (hU : (⋂₀ (Atom.Uc '' Φ)).Nonempty) (hnot : ∀ φ ∈ Φ, φ.Uc ≠ ⋂₀ (Atom.Uc '' Φ)) :
    WeaklyRedundantM T A (Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU) := by
  refine ⟨prop_4_29_wrDiscr hfin hΦ hΦne hchain hU hnot, fun c hc => ?_⟩
  obtain ⟨φ, hφ⟩ := hΦne
  have hc' : c ∈ ⋂₀ (Atom.Uc '' Φ) := hc
  refine ⟨φ, hΦ hφ, fun hEq => hnot φ hφ ?_, hc' φ.Uc ⟨φ, hφ, rfl⟩⟩
  rw [hEq, Atom.ofUc_Uc]

/-- **Prop 4.29** · `\label{proposition:limit_atom_finite_generated}`, carrier-free, in
three clauses: for a non-empty chain `Φ ⊆ Ω(S)` with `U = ⋂ Uᶜ(φ) ≠ ∅`, the atom `ψ :< U`
is compatible with `S`; every duple it discriminates is discriminated by an atom of `Φ`;
and if `Φ` has no greatest element, `ψ` is weakly redundant with `S`. -/
theorem prop_4_29_theory {T : TermSet C} {A : Set (Atom C)} (hfin : T.IsFinitary)
    {Φ : Set (Atom C)} (hΦ : Φ ⊆ Omega T A) (hΦne : Φ.Nonempty)
    (hchain : ∀ φ ∈ Φ, ∀ ψ ∈ Φ, φ.Uc ⊆ ψ.Uc ∨ ψ.Uc ⊆ φ.Uc)
    (hU : (⋂₀ (Atom.Uc '' Φ)).Nonempty) :
    Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU ∈ Omega T A ∧
      (∀ r : Duple C, IsDupleOf T r →
        Discriminates (Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU) r → ∃ φ ∈ Φ, Discriminates φ r) ∧
      ((∀ φ ∈ Φ, φ.Uc ≠ ⋂₀ (Atom.Uc '' Φ)) →
        WeaklyRedundantM T A (Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU)) :=
  ⟨prop_4_29_mem_Omega hfin hΦ hΦne hchain hU,
    fun _ hr hd => prop_4_29_discriminates hfin hΦne hchain hU hr hd,
    fun hnot => prop_4_29_weaklyRedundant hfin hΦ hΦne hchain hU hnot⟩

/-- **Prop 4.29**, "for instance an infinite ascending chain `φ₀ < φ₁ < φ₂ < ⋯`": if the
upper constant segments of an infinite ascending chain in `Ω(S)`, `S` finitely generated,
have non-empty intersection `U`, then `ψ :< U` is in `Ω(S)` and is weakly redundant with
`S`. -/
theorem prop_4_29_ascending {T : TermSet C} {A : Set (Atom C)} (hfin : T.IsFinitary)
    {f : ℕ → Atom C} (hchain : AscendingChain f)
    (hΩ : ∀ i, f i ∈ Omega T A) (hU : (⋂ i, (f i).Uc).Nonempty) :
    Atom.ofUc (⋂ i, (f i).Uc) hU ∈ Omega T A ∧
      WeaklyRedundantM T A (Atom.ofUc (⋂ i, (f i).Uc) hU) := by
  obtain ⟨h1, h2⟩ := limit_mem_Omega_and_wrDiscrM_of_ascendingChain hfin hchain hΩ hU
  refine ⟨h1, (weaklyRedundantM_iff_wrDiscrM_of_ne_zero ?_).mpr h2⟩
  obtain ⟨d, -, hd1⟩ := Set.exists_of_ssubset (hchain 0)
  refine ⟨d, fun hd => hd1 ?_⟩
  have hd' : d ∈ ⋂ i, (f i).Uc := hd
  exact Set.mem_iInter.mp hd' 1

/-! ## Def 4.30 — limit atoms -/

/-- **Def 4.30**. "A limit atom of `M` is an atom of `Ω(M)` whose upper constant segment is
equal to the non-empty intersection of the upper constant segments of the atoms of a
non-empty chain of atoms with no greatest element." The chain is taken in `Ω(M)`, as in
Prop 4.29; "no greatest element" is the condition that the intersection is the upper
constant segment of no atom of the chain. -/
def LimitAtom (T : TermSet C) (A : Set (Atom C)) (ψ : Atom C) : Prop :=
  ψ ∈ Omega T A ∧ ∃ Φ : Set (Atom C), Φ ⊆ Omega T A ∧ Φ.Nonempty ∧
    (∀ φ ∈ Φ, ∀ χ ∈ Φ, φ.Uc ⊆ χ.Uc ∨ χ.Uc ⊆ φ.Uc) ∧
    (∀ φ ∈ Φ, φ.Uc ≠ ⋂₀ (Atom.Uc '' Φ)) ∧ ψ.Uc = ⋂₀ (Atom.Uc '' Φ)

/-- By **Prop 4.29**, a limit atom of a finitely generated semilattice is weakly redundant
with it. -/
theorem LimitAtom.weaklyRedundantM {T : TermSet C} {A : Set (Atom C)} {ψ : Atom C}
    (hfin : T.IsFinitary) (h : LimitAtom T A ψ) : WeaklyRedundantM T A ψ := by
  obtain ⟨-, Φ, hΦ, hΦne, hchain, hnot, hUc⟩ := h
  have hU : (⋂₀ (Atom.Uc '' Φ)).Nonempty := hUc ▸ ψ.Uc_nonempty
  have hEq : ψ = Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU := Atom.ext hUc
  rw [hEq]
  exact prop_4_29_weaklyRedundant hfin hΦ hΦne hchain hU hnot

/-! ## Thm 4.31 — the transfinite recursion

The proof of the text: assume that `φ` is redundant with `S` and is not a union of atoms
non-redundant with `S`. Then there is a constant `c ∈ Uᶜ(φ)` such that every `ψ ∈ Ω(S)`
with `φ < ψ < c` is redundant with `S` (`redundantM_notUnionNR_const`). Let `κ` be the
successor cardinal of `2^|C|`. By transfinite recursion one builds atoms `φ_α`, `α < κ`,
redundant with `S`, lower than `c`, with `φ_β < φ_α` for `β < α`: `φ_0 = φ`; at a successor
step a redundant atom has a strictly narrower compatible atom lower than `c`
(`redundantM_has_narrower`); at a limit step one takes the limit atom of the atoms built so
far, which is compatible with `S` by Prop 4.29. The atoms `φ_α` are pairwise different,
so there are more than `2^|C|` atoms over `C`, a contradiction.

Here the ordinals below `κ` are the well-ordered type `κ.ord.ToType`, and the recursion is
well-founded recursion on it (`atomChain`). One step is `nextAtom`, which reads the kind of
step off the set `S` of the atoms built so far: no atom yet; the intersection `U` of their
upper constant segments is the segment of one of them, which is then the last one
(successor step); or it is not (limit step). -/

section TransfiniteRecursion

variable {T : TermSet C} {A : Set (Atom C)}

open Classical in
/-- One step of the recursion in the proof of Thm 4.31. `S` is the set of the atoms built
so far and `U = ⋂_{ψ ∈ S} Uᶜ(ψ)`.
* No atom yet: the step returns `φ`.
* Successor step, the atom `:< U` is in `S`: the step returns a compatible atom lower than
  `c` and strictly narrower than it, if there is one.
* Limit step, the atom `:< U` is not in `S`: the step returns it. -/
noncomputable def nextAtom (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) (c : C)
    (S : Set (Atom C)) : Atom C :=
  if hS : S.Nonempty ∧ c ∈ ⋂₀ (Atom.Uc '' S) then
    if Atom.ofUc (⋂₀ (Atom.Uc '' S)) ⟨c, hS.2⟩ ∈ S then
      if h : ∃ ψ ∈ Omega T A, ψ.Uc ⊂ ⋂₀ (Atom.Uc '' S) ∧ c ∈ ψ.Uc then h.choose else φ
    else Atom.ofUc (⋂₀ (Atom.Uc '' S)) ⟨c, hS.2⟩
  else φ

theorem nextAtom_of_not_nonempty {φ : Atom C} {c : C} {S : Set (Atom C)}
    (hS : ¬ S.Nonempty) : nextAtom T A φ c S = φ := by
  unfold nextAtom
  rw [dite_eq_right (fun h => hS h.1)]

/-- The successor step returns a compatible atom lower than `c` and strictly narrower than
the last atom built. -/
theorem nextAtom_succ {φ : Atom C} {c : C} {S : Set (Atom C)} (hS : S.Nonempty)
    (hc : c ∈ ⋂₀ (Atom.Uc '' S))
    (hmem : Atom.ofUc (⋂₀ (Atom.Uc '' S)) ⟨c, hc⟩ ∈ S)
    (hex : ∃ ψ ∈ Omega T A, ψ.Uc ⊂ ⋂₀ (Atom.Uc '' S) ∧ c ∈ ψ.Uc) :
    nextAtom T A φ c S ∈ Omega T A ∧ (nextAtom T A φ c S).Uc ⊂ ⋂₀ (Atom.Uc '' S) ∧
      c ∈ (nextAtom T A φ c S).Uc := by
  unfold nextAtom
  rw [dite_eq_left ⟨hS, hc⟩, ite_eq_left hmem, dite_eq_left hex]
  exact hex.choose_spec

/-- The limit step returns the limit atom of the atoms built so far. -/
theorem nextAtom_limit {φ : Atom C} {c : C} {S : Set (Atom C)} (hS : S.Nonempty)
    (hc : c ∈ ⋂₀ (Atom.Uc '' S))
    (hmem : Atom.ofUc (⋂₀ (Atom.Uc '' S)) ⟨c, hc⟩ ∉ S) :
    nextAtom T A φ c S = Atom.ofUc (⋂₀ (Atom.Uc '' S)) ⟨c, hc⟩ := by
  unfold nextAtom
  rw [dite_eq_left ⟨hS, hc⟩, ite_eq_right hmem]

/-- The family `(φ_α)` of the proof of Thm 4.31, indexed by a well-ordered type: `φ_α` is
the step `nextAtom` applied to the set of the `φ_β`, `β < α`. -/
noncomputable def atomChain (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) (c : C)
    {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] : ι → Atom C :=
  WellFounded.fix (wellFounded_lt (α := ι)) fun i prev =>
    nextAtom T A φ c {ψ | ∃ j, ∃ hj : j < i, prev j hj = ψ}

theorem atomChain_eq {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] (φ : Atom C) (c : C)
    (i : ι) :
    atomChain T A φ c i = nextAtom T A φ c (atomChain T A φ c '' Set.Iio i) := by
  have h := WellFounded.fix_eq (wellFounded_lt (α := ι))
    (fun i (prev : ∀ j, j < i → Atom C) =>
      nextAtom T A φ c {ψ | ∃ j, ∃ hj : j < i, prev j hj = ψ}) i
  have hset : {ψ | ∃ j, ∃ _ : j < i, atomChain T A φ c j = ψ} =
      atomChain T A φ c '' Set.Iio i := by
    ext ψ
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
  rw [← hset]
  exact h

/-- The recursion of the proof of Thm 4.31: every `φ_α` is compatible with `S`, lower than
`c`, with `Uᶜ(φ_α) ⊆ Uᶜ(φ)`, and `φ_β < φ_α` for `β < α`. Here `φ` is redundant with `S`,
`c ∈ Uᶜ(φ)`, and every compatible atom lower than `c` whose upper constant segment is
contained in `Uᶜ(φ)` is redundant with `S`; so every `φ_α` is redundant with `S`. -/
theorem atomChain_inv {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] (hfin : T.IsFinitary)
    {φ : Atom C} (hred : RedundantM T A φ) {c : C} (hc : c ∈ φ.Uc)
    (hcR : ∀ ψ ∈ Omega T A, c ∈ ψ.Uc → ψ.Uc ⊆ φ.Uc → RedundantM T A ψ) (i : ι) :
    atomChain T A φ c i ∈ Omega T A ∧ c ∈ (atomChain T A φ c i).Uc ∧
      (atomChain T A φ c i).Uc ⊆ φ.Uc ∧
      ∀ j, j < i → (atomChain T A φ c i).Uc ⊂ (atomChain T A φ c j).Uc := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hfi : atomChain T A φ c i =
        nextAtom T A φ c (atomChain T A φ c '' Set.Iio i) := atomChain_eq φ c i
    by_cases hS : (atomChain T A φ c '' Set.Iio i).Nonempty
    · have hSΩ : atomChain T A φ c '' Set.Iio i ⊆ Omega T A := by
        rintro ψ ⟨j, hj, rfl⟩
        exact (ih j hj).1
      have hcU : c ∈ ⋂₀ (Atom.Uc '' (atomChain T A φ c '' Set.Iio i)) := by
        rintro U ⟨ψ, ⟨j, hj, rfl⟩, rfl⟩
        exact (ih j hj).2.1
      have hUsub : ∀ j, j < i →
          ⋂₀ (Atom.Uc '' (atomChain T A φ c '' Set.Iio i)) ⊆ (atomChain T A φ c j).Uc :=
        fun j hj => Set.sInter_subset_of_mem ⟨atomChain T A φ c j, ⟨j, hj, rfl⟩, rfl⟩
      have hUφ : ⋂₀ (Atom.Uc '' (atomChain T A φ c '' Set.Iio i)) ⊆ φ.Uc := by
        obtain ⟨_, j₁, hj₁, -⟩ := hS
        exact (hUsub j₁ hj₁).trans (ih j₁ hj₁).2.2.1
      by_cases hmem : Atom.ofUc (⋂₀ (Atom.Uc '' (atomChain T A φ c '' Set.Iio i))) ⟨c, hcU⟩ ∈
          atomChain T A φ c '' Set.Iio i
      · -- successor step: the last atom built is redundant, so it has a narrower one below `c`
        obtain ⟨j₀, hj₀, hj₀eq⟩ := hmem
        have hUeq : (atomChain T A φ c j₀).Uc =
            ⋂₀ (Atom.Uc '' (atomChain T A φ c '' Set.Iio i)) := by
          rw [hj₀eq]; rfl
        have hredj : RedundantM T A (atomChain T A φ c j₀) :=
          hcR _ (ih j₀ hj₀).1 (ih j₀ hj₀).2.1 (ih j₀ hj₀).2.2.1
        obtain ⟨χ, hχΩ, hχU, hχc⟩ := redundantM_has_narrower hredj (ih j₀ hj₀).2.1
        rw [hUeq] at hχU
        obtain ⟨h1, h2, h3⟩ := nextAtom_succ (T := T) (A := A) (φ := φ) hS hcU
          ⟨j₀, hj₀, hj₀eq⟩ ⟨χ, hχΩ, hχU, hχc⟩
        rw [hfi]
        exact ⟨h1, h3, h2.subset.trans hUφ, fun j hj => h2.trans_subset (hUsub j hj)⟩
      · -- limit step: the limit atom is compatible with `S` by Prop 4.29
        rw [hfi, nextAtom_limit hS hcU hmem]
        refine ⟨prop_4_29_mem_Omega hfin hSΩ hS ?_ ⟨c, hcU⟩, hcU, hUφ, fun j hj => ?_⟩
        · rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
          rcases lt_trichotomy j k with h | h | h
          · exact Or.inr ((ih k hk).2.2.2 j h).subset
          · rw [h]; exact Or.inl subset_rfl
          · exact Or.inl ((ih j hj).2.2.2 k h).subset
        · refine (hUsub j hj).ssubset_of_ne (fun heq => hmem ⟨j, hj, Atom.ext heq.symm⟩)
    · -- no atom yet: `φ_0 = φ`
      rw [hfi, nextAtom_of_not_nonempty hS]
      exact ⟨lem_4_8_redundant hred, hc, subset_rfl,
        fun j hj => absurd ⟨atomChain T A φ c j, j, hj, rfl⟩ hS⟩

end TransfiniteRecursion

/-- **Thm 4.31**, carrier-free: let `S` be finitely generated (`T.IsFinitary`). Every
atom redundant with `S` is equal to a union of atoms non-redundant with `S`. The proof is
that of the text, by transfinite recursion (see the beginning of this section): if `φ` were
not such a union, `atomChain` would be an injective family of atoms over `C` indexed by the
ordinals below the successor cardinal `κ` of `2^|C|`, and there are at most `2^|C|` atoms
over `C`. The text assumes `C` infinite; the proof does not use it. -/
theorem thm_4_31_theory {T : TermSet C} {A : Set (Atom C)} (hfin : T.IsFinitary)
    {φ : Atom C} (hred : RedundantM T A φ) : Reducible φ (NRSetM T A) := by
  by_contra hnot
  obtain ⟨c, hc, hcR⟩ := redundantM_notUnionNR_const hred hnot
  -- the family `φ_α`, `α < κ`, is injective
  have hinv := atomChain_inv (ι := (Order.succ ((2 : Cardinal.{u}) ^ Cardinal.mk C)).ord.ToType)
    hfin hred hc hcR
  have hinj : Function.Injective
      (atomChain T A φ c :
        (Order.succ ((2 : Cardinal.{u}) ^ Cardinal.mk C)).ord.ToType → Atom C) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((hinv j).2.2.2 i h).ne (by rw [hij])
    · exact ((hinv i).2.2.2 j h).ne (by rw [hij])
  -- so `κ ≤ 2^|C|`, the number of subsets of `C`
  have h1 : Cardinal.mk (Order.succ ((2 : Cardinal.{u}) ^ Cardinal.mk C)).ord.ToType ≤
      Cardinal.mk (Atom C) :=
    Cardinal.mk_le_of_injective hinj
  have h2 : Cardinal.mk (Atom C) ≤ (2 : Cardinal.{u}) ^ Cardinal.mk C := by
    rw [← Cardinal.mk_set]
    exact Cardinal.mk_le_of_injective Atom.Uc_injective
  rw [Cardinal.mk_ord_toType] at h1
  exact absurd (h1.trans h2) (not_le.mpr (Order.lt_succ _))

/-- Every atom compatible with a finitely generated `S` is a join of atoms non-redundant
with `S`: "every atom of `Ω(S)` is either non-redundant with `S` or redundant with `S`, and
in the latter case it is a join of atoms of `NR(S)` by Thm 4.31" (proof of Prop 4.33). -/
theorem isJoinOf_nrSetM_of_mem_Omega_of_finitary {T : TermSet C} {A : Set (Atom C)}
    (hfin : T.IsFinitary) {φ : Atom C} (hφ : φ ∈ Omega T A) :
    IsJoinOfAtoms φ (NRSetM T A) := by
  by_cases hred : RedundantM T A φ
  · exact (thm_4_31_theory hfin hred).isJoinOf
  · exact ⟨{φ}, Set.singleton_subset_iff.mpr ⟨hφ, hred⟩, by simp⟩

/-!
## Prop 4.29, Thm 4.31 and the last statement of the proof of Prop 4.33, for a presented
semilattice
-/

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-- **Prop 4.29** in three clauses, for a presented semilattice: for a finitely generated
`S`, a non-empty chain `Φ ⊆ Ω(S)` and `U = ⋂_{φ ∈ Φ} Uᶜ(φ) ≠ ∅`, the atom `ψ :< U` is
compatible with `S`, every duple discriminated by `ψ` is discriminated by some atom of
`Φ`, and if `U` is the upper constant segment of no atom of `Φ`, `ψ` is weakly redundant
with `S`. (The first clause, without the hypothesis on the greatest element, is what
Rem 4.32 uses.) -/
theorem prop_4_29_clauses (P : Presentation C M) (hfin : P.T.IsFinitary) {Φ : Set (Atom C)}
    (hΦ : Φ ⊆ P.Omega) (hΦne : Φ.Nonempty) (hchain : IsChain (· ≤ ·) Φ)
    (hU : (⋂₀ (Atom.Uc '' Φ)).Nonempty) :
    Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU ∈ P.Omega ∧
      (∀ r : Duple C, IsDupleOf P.T r →
        Discriminates (Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU) r → ∃ φ ∈ Φ, Discriminates φ r) ∧
      ((∀ φ ∈ Φ, φ.Uc ≠ ⋂₀ (Atom.Uc '' Φ)) →
        Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU ∈ P.WRM) := by
  have hΦ' : Φ ⊆ _root_.Omega P.T P.Omega := by
    rw [← P.atomizes_Omega.Omega_eq]
    exact hΦ
  have hchain' := chain_Uc_of_isChain hchain
  obtain ⟨h1, h2, h3⟩ := prop_4_29_theory hfin hΦ' hΦne hchain' hU
  refine ⟨?_, h2, fun hnot => ?_⟩
  · rw [P.atomizes_Omega.Omega_eq]
    exact h1
  · rw [wrM_eq P.atomizes_Omega]
    exact h3 hnot

/-- **Prop 4.29** · `\label{proposition:limit_atom_finite_generated}`. Let `S` be finitely
generated and let `Φ` be "a non-empty chain of atoms in `Ω(S)` with no greatest element".
"If `U = ⋂_{φ ∈ Φ} Uᶜ(φ) ≠ ∅`, then `ψ :< U` is in `Ω(S)` and is weakly redundant with
`S`." The chain is one for the order of `Atom C` (inclusion of upper constant segments,
the reverse of the paper's `<`), in which the paper's greatest element is the atom of `Φ`
whose upper constant segment is contained in all the others (`hno`). -/
theorem prop_4_29 (P : Presentation C M) (hfin : P.T.IsFinitary) {Φ : Set (Atom C)}
    (hΦ : Φ ⊆ P.Omega) (hΦne : Φ.Nonempty) (hchain : IsChain (· ≤ ·) Φ)
    (hno : ¬ ∃ μ ∈ Φ, ∀ χ ∈ Φ, μ.Uc ⊆ χ.Uc) (hU : (⋂₀ (Atom.Uc '' Φ)).Nonempty) :
    Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU ∈ P.Omega ∧
      Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU ∈ P.WRM := by
  obtain ⟨h1, -, h3⟩ := P.prop_4_29_clauses hfin hΦ hΦne hchain hU
  refine ⟨h1, h3 fun φ hφ hEq => hno ⟨φ, hφ, fun χ hχ => ?_⟩⟩
  rw [hEq]
  exact Set.sInter_subset_of_mem ⟨χ, hχ, rfl⟩

/-- **Thm 4.31** · `\label{theorem:finitely_generated_join_redundant}`. "Let `S` be a
finitely generated atomized semilattice over an infinite set of constants `C`. Every atom
redundant with `S` is equal to a union of atoms non-redundant with `S`." Proof:
`thm_4_31_theory`. That `C` is infinite is not used. -/
theorem thm_4_31 (P : Presentation C M) (hfin : P.T.IsFinitary) {φ : Atom C}
    (hred : φ ∈ P.RM) : Reducible φ P.NRM := by
  have hred' : RedundantM P.T P.Omega φ := by
    show Reducible φ (_root_.Omega P.T P.Omega)
    rw [← P.atomizes_Omega.Omega_eq]
    exact hred
  rw [nrM_eq P.atomizes_Omega]
  exact thm_4_31_theory hfin hred'

/-- Proof of Prop 4.33, last statement: "in particular, since `Ω(S)` atomizes `S`, `S`
itself is atomized by `NR(S)`, Proposition 4.1", for a finitely generated `S`: every atom of
`Ω(S)` is a join of atoms of `NR(S)`, by Thm 4.31. -/
theorem prop_4_33_atomizes (P : Presentation C M) (hfin : P.T.IsFinitary) :
    Atomizes P P.NRM := by
  refine prop_4_1_general P.atomizes_Omega (irrSet_subset P.Omega) ?_
  intro φ hφ
  have hφ' : φ ∈ _root_.Omega P.T P.Omega := by
    rw [← P.atomizes_Omega.Omega_eq]
    exact hφ
  have hjoin := isJoinOf_nrSetM_of_mem_Omega_of_finitary hfin hφ'
  rw [← nrM_eq P.atomizes_Omega] at hjoin
  exact hjoin

/-! ## Prop 4.25, Prop 4.26, Cor 4.27 and Cor 4.28 for a presented semilattice -/

/-- **Prop 4.25** · `\label{proposition:reduntant_not_union_infinite_atom_chain}`. "If `φ`
is redundant with `M` but not equal to a union of atoms non-redundant with `M`, then there
is an infinite ascending chain `φ = φ₀ < φ₁ < φ₂ < ⋯` of distinct redundant atoms with
`M`." -/
theorem prop_4_25 (P : Presentation C M) {φ : Atom C} (hred : φ ∈ P.RM)
    (hnot : ¬ Reducible φ P.NRM) :
    ∃ f : ℕ → Atom C, AscendingChain f ∧ f 0 = φ ∧ ∀ i, f i ∈ P.RM := by
  have h := P.atomizes_Omega
  have hred' : RedundantM P.T P.Omega φ := by
    show Reducible φ (_root_.Omega P.T P.Omega)
    rw [← h.Omega_eq]
    exact hred
  rw [nrM_eq h] at hnot
  obtain ⟨f, hf, hf0, hfr⟩ := prop_4_25_theory hred' hnot
  refine ⟨f, hf, hf0, fun i => ?_⟩
  rw [rM_eq h]
  exact hfr i

/-- **Prop 4.26** · `\label{proposition:ascending_chain_terms}`. "If `φ` is redundant with
`M` but not equal to a union of atoms non-redundant with `M`, there is an infinite
ascending chain of terms of `T`, distinct in `M`, such that `t₁ < t₂ < t₃ < ⋯`." -/
theorem prop_4_26 (P : Presentation C M) {φ : Atom C} (hred : φ ∈ P.RM)
    (hnot : ¬ Reducible φ P.NRM) :
    ∃ t : ℕ → Free P.T, ∀ i, P.nu (t i) < P.nu (t (i + 1)) := by
  have h := P.atomizes_Omega
  have hred' : RedundantM P.T P.Omega φ := by
    show Reducible φ (_root_.Omega P.T P.Omega)
    rw [← h.Omega_eq]
    exact hred
  rw [nrM_eq h] at hnot
  obtain ⟨t, ht, hchain⟩ := prop_4_26_theory hred' hnot
  refine ⟨fun i => ⟨t i, (ht i).2.2⟩, fun i => ?_⟩
  obtain ⟨hpos, hneg⟩ := hchain i
  rw [← h.posTh_eq] at hpos
  rw [← h.negTh_eq] at hneg
  refine lt_of_le_not_ge ?_ ?_
  · exact (P.pair_mem_posTh ⟨t i, (ht i).2.2⟩ ⟨t (i + 1), (ht (i + 1)).2.2⟩).mp hpos
  · intro hle
    exact hneg.2
      ((P.pair_mem_posTh ⟨t (i + 1), (ht (i + 1)).2.2⟩ ⟨t i, (ht i).2.2⟩).mpr hle)

/-- **Cor 4.27**. "If there is no infinite ascending chain of terms of `T`, distinct in
`M`, `t₀ < t₁ < t₂ < ⋯`, every redundant atom with `M` is a union of atoms non-redundant
with `M`." Immediate from Prop 4.26. -/
theorem cor_4_27 (P : Presentation C M) (hacc : P.AscendingChainCondition) {φ : Atom C}
    (hred : φ ∈ P.RM) : Reducible φ P.NRM := by
  by_contra hnot
  exact hacc (P.prop_4_26 hred hnot)

/-- **Cor 4.28** · `\label{corollary:ascending_chain_least_atomization}`. Assume there is
no infinite ascending chain of terms of `T`, distinct in `M`. "Then every atom `φ ∈ Ω(M)`,
`φ ≠ ⊖_C`, is pinned by a finite term of `T`. Consequently, `R(M) = WR(M)`,
`NR(M) = NWR(M)`, and `NR(M)` is the least atomization of `M`." As in the paper: the term is
a finite subset of `C ∖ Uᶜ(φ)` of maximal value (`exists_finite_pins_of_acc`,
IASChainCondition); the two equalities follow from Prop 4.11 and the note after Def 4.7; "by
the previous corollary, every atom of `Ω(M)` is a union of atoms of `NR(M)`, so `NR(M)`
atomizes `M`, Proposition 4.1. By Corollary 4.10, it is the least atomization of `M`". -/
theorem cor_4_28 [Nonempty C] (P : Presentation C M) (hacc : P.AscendingChainCondition) :
    (∀ φ ∈ P.Omega, φ ≠ Atom.zero C →
        ∃ s : Free P.T, s.constants.Finite ∧ P.Pins s φ) ∧
      P.RM = P.WRM ∧ P.NRM = P.NWRM ∧ P.IsLeastAtomization P.NRM := by
  have hpin : P.Pinned := P.pinned_of_acc hacc
  have hNR : P.NRM = P.NWRM := nrM_eq_nwrM_of_pinned hpin
  have hat : Atomizes P P.NRM := by
    refine prop_4_1_general P.atomizes_Omega (irrSet_subset P.Omega) ?_
    intro φ hφ
    by_cases hr : φ ∈ P.RM
    · exact (P.cor_4_27 hacc hr).isJoinOf
    · exact isJoinOf_self_of_mem (mem_IrrSet.mpr ⟨hφ, hr⟩)
  refine ⟨fun φ _ hne => P.exists_finite_pins_of_acc hacc hne, rM_eq_wrM_of_pinned hpin,
    hNR, ⟨hat, fun B hB => ?_⟩⟩
  rw [hNR]
  exact cor_4_10_subset hB

end Presentation

/-! ## Rem 4.32 — Birkhoff–Frink (`\label{remark:Birkhoff_Frink}`)

Thm 4.31 "can also be proved from the theorem of Birkhoff and Frink that every element of
the lattice of subalgebras of an algebra with finitary operations, an algebraic lattice,
is a meet of completely meet-irreducible elements". The claims of the remark are proved in
IASBirkhoffFrink (the closed sets; `φ ∈ Ω(S)` exactly when `F_φ` is closed),
IASBirkhoffFrinkAtoms (joins of atoms and intersections of closed sets; non-redundant
atoms and completely meet-irreducible closed sets; Prop 4.29 as "the union of a chain of
closed sets is closed") and IASBirkhoffFrinkLattice (Thm 4.31 from the
decomposition theorem). -/
