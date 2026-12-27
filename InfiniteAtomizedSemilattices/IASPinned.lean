/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASPinned.lean — terms pinning an atom, and semilattices whose atoms are pinned (paper §4).

Formalizes "a term `s ∈ T` pins `φ`" (prose after Def 4.2), Thm 4.3
(`theorem:complete_semilattice_atom_join`), Prop 4.5 (`proposition:redundancy_if_complete`),
Prop 4.11 (2) (`proposition:redundancy_and_weak_redundancy`) and the prose after Prop 4.11
(the complete case), and the hypothesis of Cors 4.27 and 4.28, "there is no infinite
ascending chain of terms of `T`, distinct in `M`". Cor 4.28 itself is in IASLimitAtoms, with
its first part in IASChainCondition.

Design choices:
* "`s` pins `φ`" is `P.Pins s φ` for a term `s : Free P.T`: `C(s) ∩ Uᶜ(φ) = ∅`, stated as
  `∀ c ∈ C(s), c ∉ Uᶜ(φ)`, and `M ⊨ c ≤ s` for every `c ∈ C ∖ Uᶜ(φ)`. No term pins `⊖_C`
  (`not_pins_zero`).
* The pinning term `T_φ` is the set of constants `φ.Ucᶜ`; "if `T_φ ∈ T`, it pins `φ`" is
  `fullPin_pins`.
* `Pinned P` says that every atom of `Ω(M)` other than `⊖_C` is pinned by some term of `T`.
  The paper has no name for it: it is what completeness (prose after Prop 4.11) and the
  absence of infinite ascending chains (Cor 4.28) provide, and the hypothesis under which
  `R(M) = WR(M)` and `NR(M) = NWR(M)`. It mentions `⊖_C`, hence `[Nonempty C]`.
* `AscendingChainCondition P` is the hypothesis of Cors 4.27 and 4.28: there are no terms
  `t₀, t₁, …` with `ν(t₀) < ν(t₁) < ⋯`. `acc_iff_no_chain`: it does not depend on `T`.
* `P.pinAtom b hb` is the atom `φ :< K`, `K = {c : c ≰ b}`, of the proofs of Lem 3.18 and
  Prop 4.12, for an element `b` of `M` not above every constant (`hb`).

Choice: `acc_iff_no_chain` (→) chooses a term for each element of a chain in `M` (`choose`
on `nu_surjective`).
-/
module

public import InfiniteAtomizedSemilattices.IASRemovability

/-!
# IASLean §4 — terms pinning an atom (prose after Def 4.2 – Prop 4.11)

* `Pins`, `Pinned`, `fullPin_pins`, `not_pins_zero`, `nu_eq_of_pins` — prose after
  Def 4.2.
* `AscendingChainCondition`, `acc_iff_no_chain` — the hypothesis of Cors 4.27 and 4.28.
* `fullPin_pins_of_isComplete`, `pinned_of_isComplete` — pinning terms "always exist in
  complete semilattices".
* `pinAtom`, `pinAtom_mem_Omega`, `pins_pinAtom` — the atom `φ :< {c : c ≰ b}`.
* `reducible_of_pins_of_wrDiscr` — the engine of Prop 4.11 (2);
  `removable_iff_reducible_of_pins`, `remSet_eq_rdcSet_of_pinned`, `rdcSet_eq_rM_of_pinned`
  — Thm 4.3 and Prop 4.5 when the atoms are pinned.
* `thm_4_3` — **Thm 4.3**; `prop_4_5` — **Prop 4.5**; `prop_4_11_2` — **Prop 4.11 (2)**.
* Prose after Prop 4.11: `rM_eq_wrM_of_pinned`, `nrM_eq_nwrM_of_pinned`,
  `nrM_subset_of_atomizes`, and for a complete `M`:
  `rM_eq_wrM_of_isComplete`, `nrM_eq_nwrM_of_isComplete`,
  `nrM_subset_of_atomizes_of_isComplete`, `exists_isLeastAtomization_iff_of_isComplete`.
-/

@[expose] public section

universe u v

variable {C : Type u}

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-!
## Terms pinning an atom (prose after Def 4.2)
-/

/-- Prose after Def 4.2: "a term `s ∈ T` *pins* `φ` if `C(s) ∩ Uᶜ(φ) = ∅` and
`M ⊨ c ≤ s` for every `c ∈ C ∖ Uᶜ(φ)`". -/
def Pins (P : Presentation C M) (s : Free P.T) (φ : Atom C) : Prop :=
  (∀ c ∈ s.constants, c ∉ φ.Uc) ∧ ∀ c, c ∉ φ.Uc → P.constM c ≤ P.nu s

/-- Every atom of `Ω(M)` other than `⊖_C` is pinned by some term of `T`. This holds if
`M` is complete (`pinned_of_isComplete`) and if `M` has no infinite ascending chain of terms
(Cor 4.28; `pinned_of_acc`, IASChainCondition). -/
def Pinned [Nonempty C] (P : Presentation C M) : Prop :=
  ∀ φ ∈ P.Omega, φ ≠ Atom.zero C → ∃ s : Free P.T, P.Pins s φ

/-- No term pins `⊖_C`: the constants of a term are in `Uᶜ(⊖_C) = C`. -/
theorem not_pins_zero [Nonempty C] (P : Presentation C M) (s : Free P.T) :
    ¬ P.Pins s (Atom.zero C) := by
  intro h
  obtain ⟨c, hc⟩ := s.constants_nonempty
  exact h.1 c hc (Set.mem_univ c)

/-- Prose after Def 4.2: "if `T_φ ∈ T`, it pins `φ`". -/
theorem fullPin_pins {P : Presentation C M} {φ : Atom C} (h : P.T.mem φ.Ucᶜ) :
    P.Pins ⟨φ.Ucᶜ, h⟩ φ := by
  refine ⟨fun c hc => hc, fun c hc => ?_⟩
  exact P.prop_2_14_1 ⟨φ.Ucᶜ, h⟩ hc

/-!
## No infinite ascending chain of terms (hypothesis of Cors 4.27 and 4.28)
-/

/-- The hypothesis of Cors 4.27 and 4.28: "there is no infinite ascending chain of terms
of `T`, distinct in `M`, `t₀ < t₁ < t₂ < ⋯`". -/
def AscendingChainCondition (P : Presentation C M) : Prop :=
  ¬ ∃ t : ℕ → Free P.T, ∀ i, P.nu (t i) < P.nu (t (i + 1))

/-- The condition does not depend on `T`: it says that `M` has no infinite strictly
ascending sequence, every element of `M` being the value of a term. (→) chooses a term for
each element of the sequence (`choose` on `nu_surjective`). -/
theorem acc_iff_no_chain (P : Presentation C M) :
    P.AscendingChainCondition ↔ ¬ ∃ f : ℕ → M, ∀ i, f i < f (i + 1) := by
  constructor
  · intro hacc hf
    apply hacc
    obtain ⟨f, hf⟩ := hf
    choose t ht using fun i => P.nu_surjective (f i)
    refine ⟨t, fun i => ?_⟩
    rw [ht i, ht (i + 1)]
    exact hf i
  · intro hno ht
    apply hno
    obtain ⟨t, ht⟩ := ht
    exact ⟨fun i => P.nu (t i), ht⟩

/-!
## Complete semilattices: the pinning term exists
-/

/-- Prose after Prop 4.11: "if `M` is a complete semilattice … pinning terms exist for
every atom other than `⊖_C`": `T_φ` pins `φ`. -/
theorem fullPin_pins_of_isComplete [Nonempty C] {P : Presentation C M} (hT : P.T.IsComplete)
    {φ : Atom C} (hne : φ ≠ Atom.zero C) :
    P.Pins ⟨φ.Ucᶜ, hT _ (Atom.compl_nonempty_of_ne_zero hne)⟩ φ :=
  fullPin_pins _

/-- If `M` is complete, every atom other than `⊖_C` is pinned by a term, its pinning
term `T_φ`. -/
theorem pinned_of_isComplete [Nonempty C] {P : Presentation C M} (hT : P.T.IsComplete) :
    P.Pinned :=
  fun _ _ hne => ⟨_, fullPin_pins_of_isComplete hT hne⟩

/-!
## The atom `φ :< {c : c ≰ b}`
-/

/-- If `s` pins `φ`, `ν_M(s)` is the join of the constants not in `Uᶜ(φ)`: it is above
them by definition, and its own constants are among them. -/
theorem pins_isLUB {P : Presentation C M} {s : Free P.T} {φ : Atom C}
    (h : P.Pins s φ) : IsLUB (P.constM '' φ.Ucᶜ) (P.nu s) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨c, hc, rfl⟩
    exact h.2 c hc
  · intro u hu
    refine (P.nu_isLUB s).2 ?_
    rintro x ⟨c, hc, rfl⟩
    exact hu ⟨c, h.1 c hc, rfl⟩

/-- Prose after Def 4.2: "every term pinning `φ` has the same value as `T_φ`": two terms
pinning `φ` have the same value. -/
theorem nu_eq_of_pins {P : Presentation C M} {s s' : Free P.T} {φ : Atom C}
    (h : P.Pins s φ) (h' : P.Pins s' φ) : P.nu s = P.nu s' :=
  (pins_isLUB h).unique (pins_isLUB h')

/-- The atom `φ :< K`, `K = {c ∈ C : c ≰ b}`, for an element `b` of `M` not above every
constant (`hb`): the atom of the proofs of Lem 3.18 and Prop 4.12, for `b = ν_M(t)`. -/
def pinAtom (P : Presentation C M) (b : M) (hb : ∃ c, ¬ P.constM c ≤ b) : Atom C :=
  Atom.ofUc {c | ¬ P.constM c ≤ b} hb

@[simp] theorem pinAtom_Uc (P : Presentation C M) (b : M) (hb : ∃ c, ¬ P.constM c ≤ b) :
    (P.pinAtom b hb).Uc = {c | ¬ P.constM c ≤ b} := rfl

/-- The atom `φ :< {c : c ≰ b}` is compatible with `M`, "as in the proof of Lemma 3.18"
(proof of Prop 4.12): if it discriminates `(u, v)`, every constant of `v` is below `b` and
some constant of `u` is not, so `(u, v)` is negative. -/
theorem pinAtom_mem_Omega (P : Presentation C M) (b : M)
    (hb : ∃ c, ¬ P.constM c ≤ b) : P.pinAtom b hb ∈ P.Omega := by
  intro r hr hlo
  obtain ⟨h1, h2, hle⟩ := hr
  obtain ⟨c, hcr, hcK⟩ := hlo
  have hcK' : ¬ P.constM c ≤ b := hcK
  by_contra hno
  have hub : b ∈ upperBounds ((fun d => P.nu (Free.const P.T d)) '' r.2) := by
    rintro x ⟨d, hd, rfl⟩
    by_contra hdb
    exact hno ⟨d, hd, hdb⟩
  have h2b : P.nu ⟨r.2, h2⟩ ≤ b := (P.nu_isLUB ⟨r.2, h2⟩).2 hub
  have hc1 : P.constM c ≤ P.nu ⟨r.1, h1⟩ := P.prop_2_14_1 ⟨r.1, h1⟩ hcr
  exact hcK' (hc1.trans (hle.trans h2b))

/-- Every term `t` with `ν_M(t) = b` pins the atom `φ :< {c : c ≰ b}` (proof of
Prop 4.12: "`M ⊨ d ≤ t` for every `d ∈ C ∖ Uᶜ(φ)`. Thus `t` pins `φ`"). -/
theorem pins_pinAtom (P : Presentation C M) (b : M) (hb : ∃ c, ¬ P.constM c ≤ b)
    {t : Free P.T} (ht : P.nu t = b) : P.Pins t (P.pinAtom b hb) := by
  refine ⟨?_, ?_⟩
  · intro c hc hcK
    have hcK' : ¬ P.constM c ≤ b := hcK
    apply hcK'
    rw [← ht]
    exact P.prop_2_14_1 t hc
  · intro c hcK
    have hle : P.constM c ≤ b := by
      by_contra hlt
      exact hcK hlt
    rw [ht]
    exact hle

/-!
## The engine of Prop 4.11 (2)
-/

/-- The engine of Prop 4.11 (2), for a set of atoms `A ⊆ Ω(M)` and the first condition
relative to `A`: if `s` pins `φ`, "for every `c ∈ Uᶜ(φ)` there is an atom `ψ_c` such that
`ψ_c ≠ φ`, `ψ_c < c`, `ψ_c ≮ s`. This last inequality implies that `Uᶜ(ψ_c) ⊆ Uᶜ(φ)`: if
`d ∈ Uᶜ(ψ_c) ∖ Uᶜ(φ)`, then `ψ_c < d ≤ s`. We then have that `φ = ▽_{c∈Uᶜ(φ)} ψ_c`". The
atoms `ψ_c` are not chosen. -/
theorem reducible_of_pins_of_wrDiscr {P : Presentation C M} {A : Set (Atom C)} (hA : A ⊆ P.Omega)
    {t : Free P.T} {φ : Atom C} (ht : P.Pins t φ) (hred : WRDiscr P.T A φ) :
    Reducible φ A := by
  refine ⟨{ψ ∈ A | ψ ≠ φ ∧ ψ.Uc ⊆ φ.Uc}, ?_, ?_⟩
  · rintro ψ ⟨hψA, hψne, -⟩
    exact mem_diff_singleton_of_ne hψA hψne
  · apply Set.Subset.antisymm
    · intro c hc
      -- `φ` discriminates `(c, t)`
      have hdup : IsDupleOf P.T (({c} : Set C), t.constants) := ⟨P.T.singleton_mem c, t.2⟩
      have hd : Discriminates φ ({c}, t.constants) :=
        ⟨(Atom.loSet_singleton φ c).mpr hc, fun hlo => by
          obtain ⟨d, hdt, hdU⟩ := hlo
          exact ht.1 d hdt hdU⟩
      obtain ⟨ψ, hψA, hψne, hψd⟩ := hred _ hdup hd
      have hcψ : c ∈ ψ.Uc := (Atom.loSet_singleton ψ c).mp hψd.1
      have hsub : ψ.Uc ⊆ φ.Uc := by
        intro d hdψ
        by_contra hdφ
        -- `d ≤ ν(t)`, so `(d, t)` is positive and `ψ` fires on `t`
        have hpos : (({d}, t.constants) : Duple C) ∈ P.posTh :=
          ⟨P.T.singleton_mem d, t.2, ht.2 d hdφ⟩
        have hcomp : Compatible P.posTh ψ := hA hψA
        have hfire : ψ.loSet t.constants :=
          hcomp (({d}, t.constants) : Duple C) hpos ((Atom.loSet_singleton ψ d).mpr hdψ)
        exact hψd.2 hfire
      have hmem : ψ ∈ {χ ∈ A | χ ≠ φ ∧ χ.Uc ⊆ φ.Uc} := ⟨hψA, hψne, hsub⟩
      exact Set.mem_biUnion hmem hcψ
    · intro c hc
      obtain ⟨ψ, hψmem, hcψ⟩ := Set.mem_iUnion₂.mp hc
      obtain ⟨-, -, hsub⟩ := hψmem
      exact hsub hcψ

/-!
## Thm 4.3 and Prop 4.5 when the atoms are pinned
-/

/-- Thm 4.3 for an atom pinned by a term, in any semilattice: if `A` atomizes `M`,
`A ∖ {φ}` and `A ∪ {φ}` both atomize `M` if and only if `φ` is a union of atoms of `A`
different from `φ`. -/
theorem removable_iff_reducible_of_pins {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) {t : Free P.T} {φ : Atom C} (ht : P.Pins t φ) :
    P.Removable A φ ↔ Reducible φ A := by
  have hne : φ.Ucᶜ.Nonempty := by
    obtain ⟨c, hc⟩ := t.constants_nonempty
    exact ⟨c, ht.1 c hc⟩
  rw [removable_iff_wrDiscr h hne]
  exact ⟨fun hred => reducible_of_pins_of_wrDiscr h.subset_Omega ht hred,
    fun hr => wrDiscr_of_reducible P.T hr⟩

/-- Thm 4.3 when every atom of `Ω(M)` other than `⊖_C` is pinned: for an atomization
`A`, the atoms `φ` such that `A ∖ {φ}` and `A ∪ {φ}` both atomize `M` are the unions of atoms
of `A` different from themselves. For `⊖_C`: `zero_removable_iff_reducible`. -/
theorem remSet_eq_rdcSet_of_pinned [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (hpin : P.Pinned) (h : Atomizes P A) : P.RemSet A = RdcSet A := by
  ext φ
  by_cases hφ0 : φ = Atom.zero C
  · subst hφ0
    exact zero_removable_iff_reducible h
  · by_cases hφΩ : φ ∈ P.Omega
    · obtain ⟨t, ht⟩ := hpin φ hφΩ hφ0
      exact removable_iff_reducible_of_pins h ht
    · constructor
      · intro hrem
        have hrem' : P.Removable A φ := hrem
        exact absurd (hrem'.2.subset_Omega (Set.mem_insert φ A)) hφΩ
      · intro hred
        exact absurd (P.lem_4_8_redundant (rdcSet_mono h.subset_Omega hred)) hφΩ

/-- Prop 4.5 when every atom of `Ω(M)` other than `⊖_C` is pinned: the unions of atoms
of `A` different from themselves are the atoms redundant with `M`. As in the paper: an atom
`ψ_i ∉ A` of the union can be added to `A`, "furthermore, `A ∖ {ψ_i} = A` also atomizes `M`.
Then by Theorem 4.3, `ψ_i = ▽_j ϕ_j`, where each `ϕ_j ∈ A`". -/
theorem rdcSet_eq_rM_of_pinned [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (hpin : P.Pinned) (h : Atomizes P A) : RdcSet A = P.RM := by
  apply Set.Subset.antisymm
  · exact rdcSet_subset_rM h
  · intro φ hφ
    have hφ' : Reducible φ P.Omega := hφ
    obtain ⟨S, hSsub, hUc⟩ := hφ'
    refine ⟨{χ ∈ A | χ ≠ φ ∧ χ.Uc ⊆ φ.Uc}, ?_, ?_⟩
    · rintro χ ⟨hχA, hχne, -⟩
      exact mem_diff_singleton_of_ne hχA hχne
    · apply Set.Subset.antisymm
      · intro c hc
        have hc' := hc
        rw [hUc] at hc'
        obtain ⟨ψ, hψS, hcψ⟩ := Set.mem_iUnion₂.mp hc'
        have hψΩ : ψ ∈ P.Omega := mem_of_mem_diff_singleton (hSsub hψS)
        have hψne : ψ ≠ φ := ne_of_mem_diff_singleton (hSsub hψS)
        have hψsub : ψ.Uc ⊆ φ.Uc := by
          intro d hd
          rw [hUc]
          exact Set.mem_biUnion hψS hd
        by_cases hψA : ψ ∈ A
        · have hmem : ψ ∈ {χ ∈ A | χ ≠ φ ∧ χ.Uc ⊆ φ.Uc} := ⟨hψA, hψne, hψsub⟩
          exact Set.mem_biUnion hmem hcψ
        · -- `ψ ∈ Ω(M) ∖ A` can be added to and removed from `A`, hence is a union of atoms of `A`
          have hrem : ψ ∈ P.RemSet A := by
            show P.Removable A ψ
            refine ⟨?_, (h.atomizes_insert_iff ψ).mpr hψΩ⟩
            rw [Set.sdiff_singleton_eq_self hψA]
            exact h
          have hred : ψ ∈ RdcSet A := by
            rw [← remSet_eq_rdcSet_of_pinned hpin h]
            exact hrem
          have hred' : Reducible ψ A := hred
          obtain ⟨S₂, hS₂sub, hUc₂⟩ := hred'
          have hcψ₂ := hcψ
          rw [hUc₂] at hcψ₂
          obtain ⟨χ, hχS₂, hcχ⟩ := Set.mem_iUnion₂.mp hcψ₂
          have hχA : χ ∈ A := mem_of_mem_diff_singleton (hS₂sub hχS₂)
          have hχsubψ : χ.Uc ⊆ ψ.Uc := by
            intro d hd
            rw [hUc₂]
            exact Set.mem_biUnion hχS₂ hd
          have hχne : χ ≠ φ := by
            intro hEq
            apply hψne
            apply Atom.ext
            apply Set.Subset.antisymm hψsub
            rw [← hEq]
            exact hχsubψ
          have hmem : χ ∈ {χ' ∈ A | χ' ≠ φ ∧ χ'.Uc ⊆ φ.Uc} :=
            ⟨hχA, hχne, hχsubψ.trans hψsub⟩
          exact Set.mem_biUnion hmem hcχ
      · intro c hc
        obtain ⟨χ, hχmem, hcχ⟩ := Set.mem_iUnion₂.mp hc
        obtain ⟨-, -, hsub⟩ := hχmem
        exact hsub hcχ

end Presentation

/-!
# Thm 4.3, Prop 4.5, Prop 4.11 (2) and the prose after Prop 4.11
-/

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-- **Thm 4.3** · `\label{theorem:complete_semilattice_atom_join}`. Let `M` be a complete
atomized semilattice, atomized by `A`. "Then, the sets `A ∖ {φ}` and `A ∪ {φ}` both atomize
`M` if and only if `φ` is a union of atoms of `A` different from `φ`." Paper proof: right
to left is Prop 4.1; left to right, for `⊖_C` by (AS6), and for `φ ≠ ⊖_C` because the
pinning term of `φ` exists and every pinning duple `(c, T_φ)` is discriminated by an atom
of `A ∖ {φ}` (`remSet_eq_rdcSet_of_pinned`, with `pinned_of_isComplete`). -/
theorem thm_4_3 {P : Presentation C M} (hT : P.T.IsComplete) {A : Set (Atom C)}
    (h : Atomizes P A) (φ : Atom C) : P.Removable A φ ↔ Reducible φ A := by
  obtain ⟨c0, -⟩ := φ.Uc_nonempty
  have : Nonempty C := ⟨c0⟩
  exact Set.ext_iff.mp (remSet_eq_rdcSet_of_pinned (pinned_of_isComplete hT) h) φ

/-- **Prop 4.5** · `\label{proposition:redundancy_if_complete}`. Let `M` be a complete
semilattice atomized by `A`, and let `φ` be an atom. "Then `φ` is a union of atoms of `A`
different from `φ` if and only if `φ` is a union of atoms of `Ω(M)` different from `φ`."
Paper proof: a component `ψ_i ∉ A` can be added to `A`, so by Thm 4.3 it is a union of
atoms of `A`, each different from `φ` (`rdcSet_eq_rM_of_pinned`). -/
theorem prop_4_5 {P : Presentation C M} (hT : P.T.IsComplete) {A : Set (Atom C)}
    (h : Atomizes P A) (φ : Atom C) : Reducible φ A ↔ Reducible φ P.Omega := by
  obtain ⟨c0, -⟩ := φ.Uc_nonempty
  have : Nonempty C := ⟨c0⟩
  exact Set.ext_iff.mp (rdcSet_eq_rM_of_pinned (pinned_of_isComplete hT) h) φ

/-- **Prop 4.11 (2)** · `\label{proposition:redundancy_and_weak_redundancy}`. "If `φ` is
weakly redundant and some term of `T` pins `φ`, it is redundant." Paper proof: for every
`c ∈ Uᶜ(φ)` an atom `ψ_c ≠ φ` discriminates `(c, s)`, and `ψ_c ≮ s` gives
`Uᶜ(ψ_c) ⊆ Uᶜ(φ)`, so `φ = ▽_c ψ_c` (`reducible_of_pins_of_wrDiscr`; only the first
condition of weak redundancy is used). -/
theorem prop_4_11_2 {P : Presentation C M} {s : Free P.T} {φ : Atom C} (hs : P.Pins s φ)
    (h : φ ∈ P.WRM) : φ ∈ P.RM :=
  reducible_of_pins_of_wrDiscr (Set.Subset.refl _) hs (WeaklyRedundant.wrDiscr h)

/-- **Prose after Prop 4.11**: when every atom of `Ω(M)` other than `⊖_C` is pinned by a
term, "an atom is redundant in `M` if and only if it is weakly redundant; for `⊖_C` this
holds in every semilattice, as shown after Definition 4.7". -/
theorem rM_eq_wrM_of_pinned [Nonempty C] {P : Presentation C M} (hpin : P.Pinned) :
    P.RM = P.WRM := by
  apply Set.Subset.antisymm P.prop_4_11_1
  intro φ hφ
  by_cases h0 : φ = Atom.zero C
  · rw [h0] at hφ ⊢
    exact P.zero_mem_WRM_iff_mem_RM.mp hφ
  · obtain ⟨s, hs⟩ := hpin φ (P.lem_4_8_weaklyRedundant hφ) h0
    exact prop_4_11_2 hs hφ

/-- **Prose after Prop 4.11**: "thus, if `M` is complete, `NR(M) = NWR(M)`", for every `M`
whose atoms other than `⊖_C` are pinned. -/
theorem nrM_eq_nwrM_of_pinned [Nonempty C] {P : Presentation C M} (hpin : P.Pinned) :
    P.NRM = P.NWRM := by
  have h := rM_eq_wrM_of_pinned hpin
  ext φ
  constructor
  · intro hφ
    obtain ⟨hΩ, hnr⟩ := mem_IrrSet.mp hφ
    exact ⟨hΩ, fun hwr => hnr ((Set.ext_iff.mp h φ).mpr hwr)⟩
  · rintro ⟨hΩ, hnwr⟩
    exact mem_IrrSet.mpr ⟨hΩ, fun hr => hnwr ((Set.ext_iff.mp h φ).mp hr)⟩

/-- Prose after Prop 4.11, when every atom of `Ω(M)` other than `⊖_C` is pinned:
"`NR(M)` is contained in every atomization of `M`", by `NR(M) = NWR(M)` and Cor 4.10. -/
theorem nrM_subset_of_atomizes [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (hpin : P.Pinned) (h : Atomizes P A) : P.NRM ⊆ A := by
  rw [nrM_eq_nwrM_of_pinned hpin]
  exact cor_4_10_subset h

/-- **Prose after Prop 4.11**: "if `M` is a complete semilattice … an atom is redundant in
`M` if and only if it is weakly redundant". -/
theorem rM_eq_wrM_of_isComplete [Nonempty C] {P : Presentation C M} (hT : P.T.IsComplete) :
    P.RM = P.WRM :=
  rM_eq_wrM_of_pinned (pinned_of_isComplete hT)

/-- **Prose after Prop 4.11**: "thus, if `M` is complete, `NR(M) = NWR(M)`". -/
theorem nrM_eq_nwrM_of_isComplete [Nonempty C] {P : Presentation C M}
    (hT : P.T.IsComplete) : P.NRM = P.NWRM :=
  nrM_eq_nwrM_of_pinned (pinned_of_isComplete hT)

/-- **Prose after Prop 4.11**: if `M` is complete, "`NR(M)` is contained in every
atomization of `M`", by Cor 4.10. -/
theorem nrM_subset_of_atomizes_of_isComplete [Nonempty C] {P : Presentation C M}
    (hT : P.T.IsComplete) {A : Set (Atom C)} (h : Atomizes P A) : P.NRM ⊆ A := by
  rw [nrM_eq_nwrM_of_isComplete hT]
  exact cor_4_10_subset h

/-- **Prose after Prop 4.11**: if `M` is complete, "`M` has a least atomization if and only
if `NR(M)` atomizes `M`, as in the finite case". -/
theorem exists_isLeastAtomization_iff_of_isComplete [Nonempty C] {P : Presentation C M}
    (hT : P.T.IsComplete) :
    (∃ A : Set (Atom C), P.IsLeastAtomization A) ↔ Atomizes P P.NRM := by
  rw [nrM_eq_nwrM_of_isComplete hT]
  exact P.cor_4_10_least

end Presentation
