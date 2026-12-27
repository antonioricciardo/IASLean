/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASBirkhoffFrink.lean — closed sets of constants (paper §4, Remark 4.32).

Rem 4.32 (`remark:Birkhoff_Frink`) derives Thm 4.31 from the theorem of Birkhoff and Frink
on the lattice of the closed sets of constants of a finitely generated semilattice `S`.
This file defines the closed sets and proves the claim "`φ ∈ Ω(S)` exactly when `F_φ` is
closed". The other claims are in IASBirkhoffFrinkAtoms and IASBirkhoffFrinkLattice.

Design choice: `IsClosedC` is the definition of the remark for any set of terms. That the
terms are finite is used where the remark uses it: "since the terms of `S` are finite,
closedness is a closure property of finite character" (`closureC_isFinitary`,
IASBirkhoffFrinkLattice).

No choice is used in this file.
-/
module

public import InfiniteAtomizedSemilattices.IASAxiomLemmas

/-!
# IASLean §4 — Rem 4.32: closed sets of constants
-/

@[expose] public section

universe u v

variable {C : Type u}

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-- **Rem 4.32**: "call a set `F ⊆ C` closed if `c ∈ F` whenever `S ⊨ (c ≤ t)` for a term
`t` with `C(t) ⊆ F`". -/
def IsClosedC (P : Presentation C M) (F : Set C) : Prop :=
  ∀ s : Free P.T, s.constants ⊆ F → ∀ c, P.constM c ≤ P.nu s → c ∈ F

/-- **Rem 4.32** · `\label{remark:Birkhoff_Frink}`: "`φ ∈ Ω(S)` exactly when `F_φ` is
closed", `F_φ = C ∖ Uᶜ(φ)`. (⇒) a constant `c ∉ F_φ` with `S ⊨ (c ≤ t)`, `C(t) ⊆ F_φ`, would
make `φ` discriminate the positive duple `(c, t)`; (⇐) a positive duple `(t, s)` discriminated
by `φ` has `C(s) ⊆ F_φ` and a constant of `t` outside `F_φ` below `ν_S(s)`. The remark is
about a finitely generated `S`; that hypothesis is not used here. -/
theorem rem_4_32_compatible_iff_closed (P : Presentation C M) (_hfin : P.T.IsFinitary)
    (φ : Atom C) : φ ∈ P.Omega ↔ P.IsClosedC φ.Ucᶜ := by
  constructor
  · intro hφ s hsub c hc
    by_cases hcU : c ∈ φ.Uc
    · exfalso
      have hcomp : Compatible P.posTh φ := hφ
      have hpos : (({c}, s.constants) : Duple C) ∈ P.posTh := by
        refine ⟨P.T.singleton_mem c, s.2, ?_⟩
        show P.constM c ≤ P.nu s
        exact hc
      obtain ⟨d, hd, hdU⟩ := hcomp _ hpos ⟨c, Set.mem_singleton c, hcU⟩
      exact hsub hd hdU
    · exact hcU
  · intro hF r hr hlo
    obtain ⟨h1, h2, hle⟩ := hr
    obtain ⟨c, hc1, hcU⟩ := hlo
    by_contra hno
    have hsub : r.2 ⊆ φ.Ucᶜ :=
      fun d hd => (show d ∉ φ.Uc from fun hdU => hno ⟨d, hd, hdU⟩)
    have hcle : P.constM c ≤ P.nu ⟨r.2, h2⟩ := (P.prop_2_14_1 ⟨r.1, h1⟩ hc1).trans hle
    exact hF ⟨r.2, h2⟩ hsub c hcle hcU

end Presentation
