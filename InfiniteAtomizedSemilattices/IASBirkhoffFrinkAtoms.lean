/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASBirkhoffFrinkAtoms.lean — atoms and closed sets of constants (paper §4, Remark 4.32).

Rem 4.32 (`remark:Birkhoff_Frink`) derives Thm 4.31 from the theorem of Birkhoff and Frink
through a dictionary between the atoms compatible with a finitely generated semilattice `S`
and the closed sets of constants. IASBirkhoffFrink defines the closed sets and proves
"`φ ∈ Ω(S)` exactly when `F_φ` is closed" (`rem_4_32_compatible_iff_closed`). This file
proves the other claims of the dictionary, for a presented semilattice with finite terms
(`P.T.IsFinitary`), with `F_φ = C ∖ Uᶜ(φ)` written `φ.Ucᶜ`:

* `rem_4_32_discriminates_iff` — "the atom `φ` discriminates `(t, s)` exactly when
  `C(s) ⊆ F_φ` and `C(t) ⊄ F_φ`";
* `isClosedC_ne_univ_iff`, `rem_4_32_existsUnique` — "every closed set other than `C` is
  `F_φ` for a unique `φ ∈ Ω(S)`";
* `rem_4_32_join` — "joins of atoms correspond to intersections,
  `F_{▽_i φ_i} = ⋂_i F_{φ_i}`";
* `rem_4_32_nr_iff` — "`φ` is non-redundant with `S` exactly when `F_φ` is completely
  meet-irreducible, that is, not an intersection of closed sets different from `F_φ`"
  (`IsCMIClosedC`);
* `rem_4_32_prop_4_29` — "Proposition 4.29 … says that the union of a chain of closed sets
  is closed", proved from Prop 4.29.

The proof of Thm 4.31 from the theorem of Birkhoff and Frink is in IASBirkhoffFrinkLattice.

Design choices:
* A closed set is completely meet-irreducible (`IsCMIClosedC`) if it belongs to every family
  of closed sets whose intersection it is. The empty family has intersection `C`, so `C` is
  not completely meet-irreducible.
* Families of closed sets are sets `K : Set (Set C)`, with intersection `⋂₀ K`; a chain of
  closed sets is given by `∀ F ∈ K, ∀ G ∈ K, F ⊆ G ∨ G ⊆ F`.

Only IASBirkhoffFrinkLattice depends on this file. No choice is used in it.
-/
module

public import InfiniteAtomizedSemilattices.IASBirkhoffFrink
public import InfiniteAtomizedSemilattices.IASLimitAtoms

/-!
# IASLean §4 — Rem 4.32: atoms and closed sets of constants
-/

@[expose] public section

universe u v

variable {C : Type u}

/-!
## Discrimination and joins in terms of `F_φ = C ∖ Uᶜ(φ)`
-/

/-- **Rem 4.32** · `\label{remark:Birkhoff_Frink}`: "the atom `φ` discriminates `(t, s)`
exactly when `C(s) ⊆ F_φ` and `C(t) ⊄ F_φ`", `F_φ = C ∖ Uᶜ(φ)`. -/
theorem rem_4_32_discriminates_iff (φ : Atom C) (r : Duple C) :
    Discriminates φ r ↔ r.2 ⊆ φ.Ucᶜ ∧ ¬ r.1 ⊆ φ.Ucᶜ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Atom.not_loSet_iff_subset_compl φ r.2).mp h2,
      fun hsub => (Atom.not_loSet_iff_subset_compl φ r.1).mpr hsub h1⟩
  · rintro ⟨h2, h1⟩
    refine ⟨?_, (Atom.not_loSet_iff_subset_compl φ r.2).mpr h2⟩
    by_contra hno
    exact h1 ((Atom.not_loSet_iff_subset_compl φ r.1).mp hno)

/-- **Rem 4.32** · `\label{remark:Birkhoff_Frink}`: "joins of atoms correspond to
intersections, `F_{▽_i φ_i} = ⋂_i F_{φ_i}`" (the join of a family of atoms, Def 3.2:
`Atom.iJoin`). -/
theorem rem_4_32_join {ι : Sort*} [Nonempty ι] (f : ι → Atom C) :
    (Atom.iJoin f).Ucᶜ = ⋂ i, (f i).Ucᶜ := by
  rw [Atom.iJoin_Uc, Set.compl_iUnion]

/-- The same for `Uᶜ(φ) = ⋃_{ψ ∈ S} Uᶜ(ψ)`, as `Reducible` and `IsJoinOfAtoms` state that
`φ` is a union of the atoms of `S`: `F_φ = ⋂ {F_ψ : ψ ∈ S}`. -/
theorem Atom.compl_Uc_eq_sInter_of_Uc_eq_biUnion {φ : Atom C} {S : Set (Atom C)}
    (h : φ.Uc = ⋃ ψ ∈ S, ψ.Uc) :
    φ.Ucᶜ = ⋂₀ {G : Set C | ∃ ψ ∈ S, ψ.Ucᶜ = G} := by
  ext c
  constructor
  · intro hc
    have hc' : c ∉ φ.Uc := hc
    refine Set.mem_sInter.mpr (fun G hG => ?_)
    obtain ⟨ψ, hψS, rfl⟩ := hG
    show c ∉ ψ.Uc
    intro hcψ
    apply hc'
    rw [h]
    exact Set.mem_biUnion hψS hcψ
  · intro hc
    show c ∉ φ.Uc
    intro hcU
    rw [h] at hcU
    obtain ⟨ψ, hψS, hcψ⟩ := Set.mem_iUnion₂.mp hcU
    have hG : ψ.Ucᶜ ∈ {G : Set C | ∃ ψ ∈ S, ψ.Ucᶜ = G} := ⟨ψ, hψS, rfl⟩
    have hcG : c ∈ ψ.Ucᶜ := Set.mem_sInter.mp hc (ψ.Ucᶜ) hG
    exact hcG hcψ

namespace Presentation

variable {M : Type v} [SemilatticeSup M]

/-!
## Intersections of closed sets are closed
-/

/-- `C` is closed. -/
theorem isClosedC_univ (P : Presentation C M) : P.IsClosedC (Set.univ : Set C) :=
  fun _ _ c _ => Set.mem_univ c

/-- An intersection of closed sets is closed: under inclusion the closed sets form a
complete lattice, whose meets are intersections. -/
theorem isClosedC_sInter (P : Presentation C M) {K : Set (Set C)}
    (hK : ∀ G ∈ K, P.IsClosedC G) : P.IsClosedC (⋂₀ K) := by
  intro s hsub c hc
  refine Set.mem_sInter.mpr (fun G hG => ?_)
  exact hK G hG s (fun d hd => Set.mem_sInter.mp (hsub hd) G hG) c hc

/-!
## The closed sets other than `C` are the sets `F_φ`, `φ ∈ Ω(S)`
-/

/-- A closed set `F` without a constant `c` is `F_φ` for an atom `φ ∈ Ω(S)` with
`c ∈ Uᶜ(φ)`: the atom `φ :< C ∖ F` (`rem_4_32_compatible_iff_closed`). -/
theorem exists_atom_of_isClosedC (P : Presentation C M) (hfin : P.T.IsFinitary)
    {F : Set C} (hF : P.IsClosedC F) {c : C} (hc : c ∉ F) :
    ∃ φ : Atom C, φ ∈ P.Omega ∧ φ.Ucᶜ = F ∧ c ∈ φ.Uc := by
  obtain ⟨φ, hφUc⟩ : ∃ φ : Atom C, φ.Uc = Fᶜ := ⟨Atom.ofUc Fᶜ ⟨c, hc⟩, rfl⟩
  have hφF : φ.Ucᶜ = F := by
    rw [hφUc, compl_compl]
  refine ⟨φ, ?_, hφF, ?_⟩
  · rw [P.rem_4_32_compatible_iff_closed hfin φ, hφF]
    exact hF
  · rw [hφUc]
    exact hc

/-- **Rem 4.32**: "every closed set other than `C` is `F_φ` for a … `φ ∈ Ω(S)`", and
conversely: the closed sets other than `C` are the sets `F_φ` of the atoms compatible with
`S`. -/
theorem isClosedC_ne_univ_iff (P : Presentation C M) (hfin : P.T.IsFinitary)
    (F : Set C) :
    (P.IsClosedC F ∧ F ≠ Set.univ) ↔ ∃ φ : Atom C, φ ∈ P.Omega ∧ φ.Ucᶜ = F := by
  constructor
  · rintro ⟨hF, hne⟩
    obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem F).mp hne
    obtain ⟨φ, hφΩ, hφF, -⟩ := P.exists_atom_of_isClosedC hfin hF hc
    exact ⟨φ, hφΩ, hφF⟩
  · rintro ⟨φ, hφΩ, rfl⟩
    refine ⟨(P.rem_4_32_compatible_iff_closed hfin φ).mp hφΩ, ?_⟩
    intro hEq
    obtain ⟨c, hc⟩ := φ.Uc_nonempty
    have hcF : c ∈ φ.Ucᶜ := by
      rw [hEq]
      exact Set.mem_univ c
    exact hcF hc

/-- **Rem 4.32** · `\label{remark:Birkhoff_Frink}`: "every closed set other than `C` is
`F_φ` for a unique `φ ∈ Ω(S)`". -/
theorem rem_4_32_existsUnique (P : Presentation C M) (hfin : P.T.IsFinitary) {F : Set C}
    (hF : P.IsClosedC F) (hne : F ≠ Set.univ) :
    ∃! φ : Atom C, φ ∈ P.Omega ∧ φ.Ucᶜ = F := by
  obtain ⟨φ, hφ, hφF⟩ := (P.isClosedC_ne_univ_iff hfin F).mp ⟨hF, hne⟩
  refine ⟨φ, ⟨hφ, hφF⟩, ?_⟩
  rintro ψ ⟨-, hψF⟩
  exact Atom.ext (compl_injective (hψF.trans hφF.symm))

/-!
## Non-redundant atoms and completely meet-irreducible closed sets
-/

/-- **Rem 4.32**: a closed set `F` is *completely meet-irreducible*, "that is, not an
intersection of closed sets different from `F`": it belongs to every family of closed sets
whose intersection it is. The empty family has intersection `C`, so `C` is not completely
meet-irreducible. -/
def IsCMIClosedC (P : Presentation C M) (F : Set C) : Prop :=
  P.IsClosedC F ∧ ∀ K : Set (Set C), (∀ G ∈ K, P.IsClosedC G) → F = ⋂₀ K → F ∈ K

/-- **Rem 4.32** · `\label{remark:Birkhoff_Frink}`: "`φ` is non-redundant with `S` exactly
when `F_φ` is completely meet-irreducible". (⇒) if `F_φ = ⋂ K` with `F_φ ∉ K`, the atoms `ψ`
with `F_ψ ∈ K` are compatible with `S` and different from `φ`, and `φ` is their union: a
constant of `Uᶜ(φ)` is missing from some set of `K`, which is closed and not `C`, hence some
`F_ψ`. (⇐) if `φ` is a union of atoms `ψ ∈ S ⊆ Ω(S)` different from `φ`, then
`F_φ = ⋂ {F_ψ : ψ ∈ S}` is an intersection of closed sets, so `F_φ = F_ψ` for some `ψ ∈ S`,
that is, `φ = ψ` ((AS5)). -/
theorem rem_4_32_nr_iff (P : Presentation C M) (hfin : P.T.IsFinitary) (φ : Atom C) :
    φ ∈ P.NRM ↔ P.IsCMIClosedC φ.Ucᶜ := by
  constructor
  · intro hφ
    have hφ' : φ ∈ P.Omega ∧ ¬ Reducible φ P.Omega := hφ
    obtain ⟨hφΩ, hnred⟩ := hφ'
    refine ⟨(P.rem_4_32_compatible_iff_closed hfin φ).mp hφΩ, ?_⟩
    intro K hK hEq
    by_contra hnot
    apply hnred
    refine ⟨{ψ : Atom C | ψ ∈ P.Omega ∧ ψ.Ucᶜ ∈ K}, ?_, ?_⟩
    · rintro ψ ⟨hψΩ, hψK⟩
      refine mem_diff_singleton_of_ne hψΩ ?_
      intro hEqψ
      apply hnot
      rw [← hEqψ]
      exact hψK
    · apply Set.Subset.antisymm
      · intro c hc
        -- some set of `K` does not contain `c`; it is `F_ψ` for a compatible `ψ` lower than `c`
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
        obtain ⟨ψ, hψΩ, hψF, hcψ⟩ := P.exists_atom_of_isClosedC hfin (hK G hGK) hcG
        have hmem : ψ ∈ {ψ : Atom C | ψ ∈ P.Omega ∧ ψ.Ucᶜ ∈ K} := by
          refine ⟨hψΩ, ?_⟩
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
  · rintro ⟨hF, hcmi⟩
    have hφΩ : φ ∈ P.Omega := (P.rem_4_32_compatible_iff_closed hfin φ).mpr hF
    refine ⟨hφΩ, ?_⟩
    intro hred
    have hred' : Reducible φ P.Omega := hred
    obtain ⟨S, hSsub, hUc⟩ := hred'
    have hK : ∀ G ∈ {G : Set C | ∃ ψ ∈ S, ψ.Ucᶜ = G}, P.IsClosedC G := by
      rintro G ⟨ψ, hψS, rfl⟩
      exact (P.rem_4_32_compatible_iff_closed hfin ψ).mp (mem_of_mem_diff_singleton (hSsub hψS))
    have hmem : φ.Ucᶜ ∈ {G : Set C | ∃ ψ ∈ S, ψ.Ucᶜ = G} :=
      hcmi _ hK (Atom.compl_Uc_eq_sInter_of_Uc_eq_biUnion hUc)
    obtain ⟨ψ, hψS, hψF⟩ := hmem
    have hUcEq : ψ.Uc = φ.Uc := compl_injective hψF
    exact ne_of_mem_diff_singleton (hSsub hψS) (Atom.ext hUcEq)

/-!
## Prop 4.29 in terms of closed sets
-/

/-- **Rem 4.32** · `\label{remark:Birkhoff_Frink}`: "Proposition 4.29, used in the limit
step of the proof above, says that the union of a chain of closed sets is closed". Proved
from Prop 4.29: if the union is not `C`, the sets of the chain are the `F_φ` of a chain `Φ`
of atoms compatible with `S` with `⋂_{φ ∈ Φ} Uᶜ(φ) ≠ ∅`; the atom `ψ :< ⋂ Uᶜ(φ)` is
compatible with `S` (`prop_4_29_clauses`), and `F_ψ` is the union. The empty chain has union
`∅`, closed because terms are non-empty; and `C` is closed. -/
theorem rem_4_32_prop_4_29 (P : Presentation C M) (hfin : P.T.IsFinitary)
    {K : Set (Set C)} (hK : ∀ F ∈ K, P.IsClosedC F)
    (hchain : ∀ F ∈ K, ∀ G ∈ K, F ⊆ G ∨ G ⊆ F) : P.IsClosedC (⋃₀ K) := by
  by_cases hKne : K.Nonempty
  · by_cases huniv : ⋃₀ K = Set.univ
    · rw [huniv]
      exact P.isClosedC_univ
    · -- a constant outside the union lies above every atom of the chain
      obtain ⟨c₀, hc₀⟩ := (Set.ne_univ_iff_exists_notMem (⋃₀ K)).mp huniv
      have hc₀F : ∀ F ∈ K, c₀ ∉ F :=
        fun F hF hcF => hc₀ (Set.mem_sUnion.mpr ⟨F, hF, hcF⟩)
      -- the chain of compatible atoms `Φ = {φ | F_φ ∈ K}`
      have hΦΩ : {φ : Atom C | φ.Ucᶜ ∈ K} ⊆ P.Omega := by
        intro φ hφ
        have hφ' : φ.Ucᶜ ∈ K := hφ
        exact (P.rem_4_32_compatible_iff_closed hfin φ).mpr (hK _ hφ')
      have hΦne : {φ : Atom C | φ.Ucᶜ ∈ K}.Nonempty := by
        obtain ⟨F, hF⟩ := hKne
        obtain ⟨φ, -, hφF, -⟩ := P.exists_atom_of_isClosedC hfin (hK F hF) (hc₀F F hF)
        refine ⟨φ, ?_⟩
        show φ.Ucᶜ ∈ K
        rw [hφF]
        exact hF
      have hΦchain : IsChain (· ≤ ·) {φ : Atom C | φ.Ucᶜ ∈ K} := by
        intro φ hφ ψ hψ _
        have hφ' : φ.Ucᶜ ∈ K := hφ
        have hψ' : ψ.Ucᶜ ∈ K := hψ
        show φ ≤ ψ ∨ ψ ≤ φ
        rcases hchain _ hφ' _ hψ' with h | h
        · exact Or.inr ((Atom.le_iff_Uc_subset ψ φ).mpr (Set.compl_subset_compl.mp h))
        · exact Or.inl ((Atom.le_iff_Uc_subset φ ψ).mpr (Set.compl_subset_compl.mp h))
      have hU : (⋂₀ (Atom.Uc '' {φ : Atom C | φ.Ucᶜ ∈ K})).Nonempty := by
        refine ⟨c₀, Set.mem_sInter.mpr ?_⟩
        rintro U ⟨φ, hφ, rfl⟩
        have hφ' : φ.Ucᶜ ∈ K := hφ
        by_contra hcφ
        exact hc₀F _ hφ' hcφ
      -- Prop 4.29: `ψ :< ⋂ Uᶜ(φ)` is compatible with `S`, so `F_ψ` is closed
      have hlim := (P.prop_4_29_clauses hfin hΦΩ hΦne hΦchain hU).1
      have hcl := (P.rem_4_32_compatible_iff_closed hfin _).mp hlim
      -- and `F_ψ` is the union of the chain
      have hEq : (⋂₀ (Atom.Uc '' {φ : Atom C | φ.Ucᶜ ∈ K}))ᶜ = ⋃₀ K := by
        ext c
        constructor
        · intro hc
          have hc' : c ∉ ⋂₀ (Atom.Uc '' {φ : Atom C | φ.Ucᶜ ∈ K}) := hc
          by_contra hcK
          apply hc'
          refine Set.mem_sInter.mpr ?_
          rintro U ⟨φ, hφ, rfl⟩
          have hφ' : φ.Ucᶜ ∈ K := hφ
          by_contra hcφ
          exact hcK (Set.mem_sUnion.mpr ⟨φ.Ucᶜ, hφ', hcφ⟩)
        · intro hcK
          obtain ⟨F, hF, hcF⟩ := Set.mem_sUnion.mp hcK
          obtain ⟨φ, -, hφF, -⟩ :=
            P.exists_atom_of_isClosedC hfin (hK F hF) (hc₀F F hF)
          have hφmem : φ ∈ {φ : Atom C | φ.Ucᶜ ∈ K} := by
            show φ.Ucᶜ ∈ K
            rw [hφF]
            exact hF
          have hφU : φ.Uc ∈ Atom.Uc '' {φ : Atom C | φ.Ucᶜ ∈ K} := ⟨φ, hφmem, rfl⟩
          show c ∉ ⋂₀ (Atom.Uc '' {φ : Atom C | φ.Ucᶜ ∈ K})
          intro hcU
          have hcφ : c ∈ φ.Uc := Set.mem_sInter.mp hcU (φ.Uc) hφU
          rw [← hφF] at hcF
          exact hcF hcφ
      rw [← hEq]
      exact hcl
  · -- the empty chain: `⋃₀ K = ∅`, closed because terms are non-empty
    intro s hsub c _
    exfalso
    obtain ⟨d, hd⟩ := s.constants_nonempty
    obtain ⟨F, hF, -⟩ := Set.mem_sUnion.mp (hsub hd)
    exact hKne ⟨F, hF⟩

end Presentation

