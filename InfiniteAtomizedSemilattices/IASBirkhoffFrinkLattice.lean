/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASBirkhoffFrinkLattice.lean — Thm 4.31 from the theorem of Birkhoff and Frink (paper §4,
Remark 4.32).

Rem 4.32 (`remark:Birkhoff_Frink`): "Theorem 4.31 can also be proved from the theorem of
Birkhoff and Frink that every element of the lattice of subalgebras of an algebra with
finitary operations, an algebraic lattice, is a meet of completely meet-irreducible
elements". This file carries out that proof.

The general theorem is in IASMathlibCompletelyIrreducible
(`exists_sInfIrred_decomposition`); that the closed sets of a closure property of finite
character form an algebraic lattice is in IASMathlibFinitaryClosure
(`ClosureOperator.IsFinitary.isCompactlyGenerated_closeds`). Both files depend on Mathlib
only. Here they are applied to the closed sets of the remark:

* `closureC` — the closure operator on `Set C` whose closed sets are the closed sets of the
  remark (`IsClosedC`, IASBirkhoffFrink); `closureC_isFinitary` — "closedness is a closure
  property of finite character";
* `closureC_isCompactlyGenerated` — the closed sets form under inclusion an algebraic
  lattice; `coe_sInf_closureC` — its meets are intersections;
* `sInfIrred_closeds_iff` — its completely meet-irreducible elements are the completely
  meet-irreducible closed sets of IASBirkhoffFrinkAtoms (`IsCMIClosedC`);
* `rem_4_32_birkhoffFrink` — "by the theorem of Birkhoff and Frink, `F_φ` is an intersection
  of completely meet-irreducible closed sets";
* `rem_4_32_thm_4_31_birkhoffFrink` — "so `φ = ▽_i ψ_i` with every `ψ_i` non-redundant with
  `S`": Thm 4.31.

Design choices:
* "The lattice of subalgebras of an algebra with finitary operations" is not constructed:
  the closure operator takes the place of the algebra, and "algebraic lattice" is stated as
  "compactly generated complete lattice", the hypothesis of the decomposition theorem.
* `rem_4_32_thm_4_31_birkhoffFrink` is a second proof of Thm 4.31. It uses neither
  `thm_4_31_theory` nor Prop 4.29; the proof of the paper is `Presentation.thm_4_31`
  (IASLimitAtoms).

No declaration of the library depends on this file.
Choice: Zorn's lemma, in `IsCompactElement.exists_sInfIrred_of_not_le`.
-/
module

public import InfiniteAtomizedSemilattices.IASBirkhoffFrinkAtoms
public import InfiniteAtomizedSemilattices.IASMathlibCompletelyIrreducible
public import InfiniteAtomizedSemilattices.IASMathlibFinitaryClosure

/-!
# IASLean §4 — Rem 4.32: Thm 4.31 from the theorem of Birkhoff and Frink
-/

@[expose] public section

universe u v

variable {C : Type u}

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-!
## The closed sets are the closed elements of a finitary closure operator
-/

/-- **Rem 4.32**: the closure operator on `Set C` whose closed sets are the closed sets
of the remark (`IsClosedC`). The closure of a set is the intersection of the closed sets
containing it. -/
noncomputable def closureC (P : Presentation C M) : ClosureOperator (Set C) :=
  ClosureOperator.ofCompletePred P.IsClosedC (fun _ hK => P.isClosedC_sInter hK)

theorem closureC_isClosed_iff (P : Presentation C M) (F : Set C) :
    P.closureC.IsClosed F ↔ P.IsClosedC F :=
  Iff.rfl

/-- **Rem 4.32** · `\label{remark:Birkhoff_Frink}`: "since the terms of `S` are finite,
closedness is a closure property of finite character": the union of a non-empty directed
family of closed sets is closed, as a term, being finite, with its constants in the union
has them in one set of the family. -/
theorem closureC_isFinitary (P : Presentation C M) (hfin : P.T.IsFinitary) :
    P.closureC.IsFinitary := by
  intro D hne hdir hcl
  show P.IsClosedC (sSup D)
  intro s hsub c hc
  have hsfin : s.constants.Finite := hfin _ s.2
  have hsub' : s.constants ⊆ ⋃₀ D := hsub
  have hdir' : DirectedOn (· ⊆ ·) D := hdir
  obtain ⟨F, hFD, hsF⟩ :=
    hdir'.exists_mem_subset_of_finite_of_subset_sUnion hne hsfin hsub'
  have hF : P.IsClosedC F := hcl F hFD
  have hcF : c ∈ F := hF s hsF c hc
  have hcU : c ∈ ⋃₀ D := Set.mem_sUnion.mpr ⟨F, hFD, hcF⟩
  exact hcU

/-- **Rem 4.32** · `\label{remark:Birkhoff_Frink}`: the closed sets form under inclusion
an algebraic lattice: a compactly generated complete lattice. -/
theorem closureC_isCompactlyGenerated (P : Presentation C M) (hfin : P.T.IsFinitary) :
    IsCompactlyGenerated P.closureC.Closeds :=
  haveI : IsCompactlyGenerated (Set C) := Set.isCompactlyGenerated C
  (P.closureC_isFinitary hfin).isCompactlyGenerated_closeds

/-- The meets of the lattice of closed sets are intersections. -/
theorem coe_sInf_closureC (P : Presentation C M) (S : Set P.closureC.Closeds) :
    ((sInf S : P.closureC.Closeds) : Set C) = ⋂₀ (Subtype.val '' S) :=
  ClosureOperator.coe_sInf_closeds (c := P.closureC) S

/-!
## Completely meet-irreducible elements of the lattice of closed sets
-/

/-- An element of the lattice of closed sets is completely meet-irreducible (`sInfIrred`,
IASMathlibCompletelyIrreducible) exactly when it is a completely meet-irreducible closed set
in the sense of the remark (`IsCMIClosedC`, IASBirkhoffFrinkAtoms). -/
theorem sInfIrred_closeds_iff (P : Presentation C M) (F : P.closureC.Closeds) :
    sInfIrred F ↔ P.IsCMIClosedC (F : Set C) := by
  constructor
  · intro hF
    have hFcl : P.IsClosedC (F : Set C) := F.2
    refine ⟨hFcl, ?_⟩
    intro K hK hEq
    -- the family `K`, as a set of elements of the lattice of closed sets, has infimum `F`
    have h1 : ((sInf {G : P.closureC.Closeds | (G : Set C) ∈ K} : P.closureC.Closeds) : Set C) =
        ⋂₀ (Subtype.val '' {G : P.closureC.Closeds | (G : Set C) ∈ K}) :=
      P.coe_sInf_closureC _
    have h2 : ⋂₀ (Subtype.val '' {G : P.closureC.Closeds | (G : Set C) ∈ K}) = ⋂₀ K := by
      ext c
      constructor
      · intro hc
        refine Set.mem_sInter.mpr (fun G hG => ?_)
        have hGmem : G ∈ Subtype.val '' {G : P.closureC.Closeds | (G : Set C) ∈ K} :=
          ⟨⟨G, hK G hG⟩, hG, rfl⟩
        exact Set.mem_sInter.mp hc G hGmem
      · intro hc
        refine Set.mem_sInter.mpr ?_
        rintro _ ⟨G, hG, rfl⟩
        have hG' : (G : Set C) ∈ K := hG
        exact Set.mem_sInter.mp hc (G : Set C) hG'
    have hInf : sInf {G : P.closureC.Closeds | (G : Set C) ∈ K} = F := by
      apply Subtype.ext
      exact h1.trans (h2.trans hEq.symm)
    have hmem : F ∈ {G : P.closureC.Closeds | (G : Set C) ∈ K} := hF hInf
    exact hmem
  · rintro ⟨-, hcmi⟩ S hS
    have hK : ∀ G ∈ Subtype.val '' S, P.IsClosedC G := by
      rintro _ ⟨G, -, rfl⟩
      exact G.2
    have h1 : ((sInf S : P.closureC.Closeds) : Set C) = ⋂₀ (Subtype.val '' S) :=
      P.coe_sInf_closureC S
    have h2 : ((sInf S : P.closureC.Closeds) : Set C) = (F : Set C) := congrArg Subtype.val hS
    have hEq : (F : Set C) = ⋂₀ (Subtype.val '' S) := h2.symm.trans h1
    obtain ⟨G, hGS, hGF⟩ := hcmi (Subtype.val '' S) hK hEq
    have hGF' : G = F := Subtype.ext hGF
    rw [← hGF']
    exact hGS

/-!
## The decomposition, and Thm 4.31
-/

/-- **Rem 4.32** · `\label{remark:Birkhoff_Frink}`: "by the theorem of Birkhoff and
Frink, `F_φ` is an intersection of completely meet-irreducible closed sets". Every closed
set is, by `exists_sInfIrred_decomposition` in the lattice of closed sets; `C` is the
intersection of the empty family. -/
theorem rem_4_32_birkhoffFrink (P : Presentation C M) (hfin : P.T.IsFinitary) {F : Set C}
    (hF : P.IsClosedC F) : ∃ K : Set (Set C), (∀ G ∈ K, P.IsCMIClosedC G) ∧ F = ⋂₀ K := by
  have : IsCompactlyGenerated P.closureC.Closeds := P.closureC_isCompactlyGenerated hfin
  obtain ⟨S, hS, hirr⟩ := exists_sInfIrred_decomposition (⟨F, hF⟩ : P.closureC.Closeds)
  refine ⟨Subtype.val '' S, ?_, ?_⟩
  · rintro _ ⟨G, hG, rfl⟩
    exact (P.sInfIrred_closeds_iff G).mp (hirr hG)
  · have h1 : ((sInf S : P.closureC.Closeds) : Set C) = ⋂₀ (Subtype.val '' S) :=
      P.coe_sInf_closureC S
    have h2 : ((sInf S : P.closureC.Closeds) : Set C) = F := congrArg Subtype.val hS
    exact h2.symm.trans h1

/-- **Rem 4.32** · `\label{remark:Birkhoff_Frink}`: "Theorem 4.31 can also be proved from
the theorem of Birkhoff and Frink": in a finitely generated `S`, every atom redundant with
`S` is a union of atoms non-redundant with `S`. `F_φ` is closed
(`rem_4_32_compatible_iff_closed`), hence an intersection of completely meet-irreducible
closed sets (`rem_4_32_birkhoffFrink`); each of them is `F_ψ` for an atom `ψ` non-redundant
with `S` (`rem_4_32_nr_iff`), "so `φ = ▽_i ψ_i` with every `ψ_i` non-redundant with `S`"; and
`φ`, being redundant, is none of the `ψ_i`. -/
theorem rem_4_32_thm_4_31_birkhoffFrink (P : Presentation C M) (hfin : P.T.IsFinitary)
    {φ : Atom C} (hred : φ ∈ P.RM) : Reducible φ P.NRM := by
  have hφΩ : φ ∈ P.Omega := P.lem_4_8_redundant hred
  have hφcl : P.IsClosedC φ.Ucᶜ := (P.rem_4_32_compatible_iff_closed hfin φ).mp hφΩ
  obtain ⟨K, hK, hEq⟩ := P.rem_4_32_birkhoffFrink hfin hφcl
  refine ⟨{ψ : Atom C | ψ ∈ P.NRM ∧ ψ.Ucᶜ ∈ K}, ?_, ?_⟩
  · rintro ψ ⟨hψirr, -⟩
    refine mem_diff_singleton_of_ne hψirr ?_
    intro hEqψ
    have hφirr : φ ∈ P.NRM := by
      rw [← hEqψ]
      exact hψirr
    have hφirr' : φ ∈ P.Omega ∧ ¬ Reducible φ P.Omega := hφirr
    exact hφirr'.2 hred
  · apply Set.Subset.antisymm
    · intro c hc
      -- some set of `K` does not contain `c`; it is `F_ψ` for a non-redundant `ψ` lower than `c`
      have hcF : c ∉ ⋂₀ K := by
        rw [← hEq]
        exact fun h => h hc
      have hex : ∃ G ∈ K, c ∉ G := by
        by_contra hno
        apply hcF
        refine Set.mem_sInter.mpr (fun G hG => ?_)
        by_contra hcG
        exact hno ⟨G, hG, hcG⟩
      obtain ⟨G, hGK, hcG⟩ := hex
      have hGcmi : P.IsCMIClosedC G := hK G hGK
      obtain ⟨ψ, -, hψF, hcψ⟩ := P.exists_atom_of_isClosedC hfin hGcmi.1 hcG
      have hψcmi : P.IsCMIClosedC ψ.Ucᶜ := by
        rw [hψF]
        exact hGcmi
      have hψirr : ψ ∈ P.NRM := (P.rem_4_32_nr_iff hfin ψ).mpr hψcmi
      have hmem : ψ ∈ {ψ : Atom C | ψ ∈ P.NRM ∧ ψ.Ucᶜ ∈ K} := by
        refine ⟨hψirr, ?_⟩
        rw [hψF]
        exact hGK
      exact Set.mem_biUnion hmem hcψ
    · intro c hc
      obtain ⟨ψ, hψmem, hcψ⟩ := Set.mem_iUnion₂.mp hc
      obtain ⟨-, hψK⟩ := hψmem
      by_contra hcφ
      have hcF : c ∈ ⋂₀ K := by
        rw [← hEq]
        exact hcφ
      have hcG : c ∈ ψ.Ucᶜ := Set.mem_sInter.mp hcF (ψ.Ucᶜ) hψK
      exact hcG hcψ

end Presentation

