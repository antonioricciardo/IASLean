/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASCrossingSets.lean — crossing a set of duples, atomizability, freest models (paper §3).

Formalizes Def 3.17 (`definition:full_crossing_infinite`), Lem 3.18
(`lemma:compatible_atom_exists`), Thm 3.19 (`theorem:every_semilattice_atomizable`), Prop 3.20
(`proposition:full_crossing_freest`) and Cor 3.21 (`corollary:freest_models`).

Design choices:
* Lem 3.18 is proved with the paper's witness `φ :< K`, `K = {c | M ⊨ (c ≰ s_R)}`, for a
  semilattice with no atomization assumed.
* Thm 3.19 is proved as in the paper: the set `A = {φ_s : M ⊨ s⁻} ∪ {⊖_C}`, with `φ_s`
  chosen by Lem 3.18, atomizes `M` (`Presentation.chosenAtoms`). `Presentation.atomizes_Omega`
  ("`Ω(M)` atomizes `M`", prose after Def 2.16) follows, with no atomization assumed, unlike
  `Atomizes.omega_atomizes` (IASCompatibleAtoms).
* In the proof of Thm 3.19 `⊖_C` is given by its upper constant segment, so `[Nonempty C]`
  is not assumed.
* The freest model `F_{C;T}(R)` of Cor 3.21 (1) is the semilattice spawned by
  `crossSet univ R` (Prop 2.21).

Choice: `Presentation.chosenAtoms` chooses `φ_s` for each negative duple `s`
(`Classical.choose`), as the paper's proof does.
-/
module

public import InfiniteAtomizedSemilattices.IASFullCrossing
public import InfiniteAtomizedSemilattices.IASSpawned

/-!
# IASLean §3 — crossing a set of duples, atomizability, freest models (Def 3.17,
Lem 3.18, Thm 3.19, Prop 3.20, Cor 3.21)

* `crossSet W R` — **Def 3.17**: `W ∖ disSet W R`; `fullCross_omega_eq` (prose before
  Def 3.17: `□_r M` is atomized by `Ω(M) ∖ dis_M(r)`).
* `Presentation.lem_3_18` — **Lem 3.18**, with the witness `φ :< K`.
* `Presentation.zero_compatible` — `⊖_C` is compatible with `M`.
* `Presentation.chosenAtoms`, `Presentation.thm_3_19` — **Thm 3.19**;
  `Presentation.atomizes_Omega` — `Ω(M)` atomizes `M`.
* `crossSet_spawns`, `prop_3_20` — **Prop 3.20**: `□_R M` is the freest model of
  `Th₀⁺(M) ∪ R⁺`.
* `crossSet_posTh_eq_crossList` — Defs 3.16 and 3.17 for a finite list, both from `Ω(M)`.
* **Cor 3.21**: `Omega_univ_eq`, `crossSet_univ_isFreest`, `zero_mem_crossSet_univ`,
  `cor_3_21_1_models`, `cor_3_21_1_freest`, `cor_3_21_1_unique` (`F_{C;T}(R)` is
  `spawned T (crossSet univ R)`), `cor_3_21_2`, `cor_3_21_2_iso` (for a finite `R`, Defs 3.16
  and 3.17 give the same semilattice; Def 3.16 from any set of atoms atomizing `M`).
-/

@[expose] public section

universe u v w

variable {C : Type u} {M : Type v} [SemilatticeSup M]

/-!
## Def 3.17 — the full crossing of a set of duples
-/

/-- **Def 3.17** · `\label{definition:full_crossing_infinite}`: the *full crossing*
`□_R M` of a set `R` of duples, "the model with admissible terms `T` atomized by
`Ω(M) ∖ dis_M(R)`", stated for a set of atoms `W` in place of `Ω(M)`; the use is
`W = Omega T A`. The semilattice is the one spawned by this set (Prop 2.21), which contains
`⊖_C` (`crossSet_spawns`). -/
def crossSet (W : Set (Atom C)) (R : Set (Duple C)) : Set (Atom C) :=
  W \ disSet W R

theorem crossSet_subset (W : Set (Atom C)) (R : Set (Duple C)) :
    crossSet W R ⊆ W :=
  Set.sdiff_subset

theorem mem_crossSet {W : Set (Atom C)} {R : Set (Duple C)} {φ : Atom C} :
    φ ∈ crossSet W R ↔ φ ∈ W ∧ ∀ r ∈ R, φ ∉ dis W r := by
  constructor
  · rintro ⟨hW, hnd⟩
    exact ⟨hW, fun r hr hmem => hnd (mem_disSet.mpr ⟨r, hr, hmem⟩)⟩
  · rintro ⟨hW, hnd⟩
    refine ⟨hW, fun hd => ?_⟩
    obtain ⟨r, hr, hmem⟩ := mem_disSet.mp hd
    exact hnd r hr hmem

/-- Prose before Def 3.17: for the full atomization, "`H ▽ B ⊆ Ω(M) ∖ dis_M(r)`. Thus,
`□_r M` is atomized by `Ω(M) ∖ dis_M(r)`": `fullCross` on `Ω(M)` is `crossSet` on `Ω(M)` for
the single duple `r`. -/
theorem fullCross_omega_eq (T : TermSet C) (A : Set (Atom C)) (r : Duple C) :
    fullCross (Omega T A) r = crossSet (Omega T A) {r} := by
  -- crossSet over the singleton {r} is Ω ∖ dis Ω r
  have hcross : crossSet (Omega T A) {r} = Omega T A \ dis (Omega T A) r := by
    ext φ
    rw [mem_crossSet]
    constructor
    · rintro ⟨hΩ, hnd⟩
      exact ⟨hΩ, hnd r rfl⟩
    · rintro ⟨hΩ, hnd⟩
      refine ⟨hΩ, fun r' hr' => ?_⟩
      rw [Set.mem_singleton_iff] at hr'
      exact hr' ▸ hnd
  rw [hcross]
  -- fullCross = (Ω ∖ H) ∪ (H ▽ B); the join set H ▽ B ⊆ Ω ∖ H, so it
  -- collapses to Ω ∖ H.  H = dis Ω r, B = La Ω r.2.
  unfold fullCross
  apply Set.union_eq_self_of_subset_right
  -- goal: joinSet (dis Ω r) (La Ω r.2) ⊆ Omega T A \ dis Ω r
  rintro χ hχ
  obtain ⟨φ, hφH, ψ, hψB, rfl⟩ := mem_joinSet.mp hχ
  refine ⟨?_, ?_⟩
  · -- φ ⊔ ψ ∈ Ω: both factors compatible (φ ∈ dis ⊆ Ω, ψ ∈ La ⊆ Ω)
    have hφΩ : φ ∈ Omega T A := (dis_subset (Omega T A) r) hφH
    have hψΩ : ψ ∈ Omega T A := (La_subset (Omega T A) r.2) hψB
    exact mem_Omega.mpr
      (cor_3_4_pair (mem_Omega.mp hφΩ) (mem_Omega.mp hψΩ))
  · -- φ ⊔ ψ ∉ dis Ω r: ψ ∈ La Ω r.2 fires r.2, so φ ⊔ ψ fires r.2 (loSet_join)
    intro hd
    obtain ⟨_, _, hn2⟩ := mem_dis.mp hd
    exact hn2 ((Atom.loSet_join φ ψ r.2).mpr (Or.inr hψB.2))

/-!
## Lem 3.18 — a compatible atom discriminating a negative duple
-/

namespace Presentation

variable (P : Presentation C M)

/-- **Lem 3.18** · `\label{lemma:compatible_atom_exists}`: "Let `s` be a duple of `M`
such that `M ⊨ s⁻`. Then, there exists an atom `φ` compatible with `M` such that `φ`
discriminates `s`." No atomization of `M` is assumed.

As in the paper, the atom is `φ :< K` with `K = {c ∈ C : M ⊨ (c ≰ s_R)}`: `K` is non-empty
and meets `C(s_L)`, otherwise `M ⊨ s⁺`; no constant of `s_R` is in `K`; and if `φ`
discriminates `r`, then `M ⊨ r_R ≤ s_R` and `M ⊨ r_L ≰ s_R`, so `M ⊨ r⁻`. -/
theorem lem_3_18 {s : Duple C} (hs : s ∈ P.negTh) :
    ∃ φ : Atom C, Compatible P.posTh φ ∧ Discriminates φ s := by
  obtain ⟨⟨h1, h2⟩, hnp⟩ := hs
  -- xR := ν(s_R)
  set xR := P.nu ⟨s.2, h2⟩ with hxR
  -- K = constants NOT below xR
  set K : Set C := {c | ¬ P.constM c ≤ xR} with hK
  -- K nonempty: else all constants of s.1 are ≤ xR, so ν s.1 ≤ xR = M ⊨ s⁺
  have hKne : K.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    -- every c ∈ C(s.1) is ≤ xR, so ν s.1 ≤ xR = M ⊨ s⁺, contradicting hnp
    have hle : P.nu ⟨s.1, h1⟩ ≤ xR := by
      refine (P.isLUB_constM_image ⟨s.1, h1⟩).2 ?_
      rintro y ⟨c, _hc, rfl⟩
      by_contra hy
      exact (Set.eq_empty_iff_forall_notMem.mp hempty c) hy
    exact hnp ((P.pair_mem_posTh ⟨s.1, h1⟩ ⟨s.2, h2⟩).mpr hle)
  -- the witness atom
  refine ⟨Atom.ofUc K hKne, ?_, ?_⟩
  · -- Compatible: contrapositive — a discriminated duple is negative
    rw [compatible_iff_not_discriminates]
    intro r hr hd
    obtain ⟨h1r, h2r, hle_r⟩ := hr
    -- ¬ fires r.2 ⟹ every c ∈ C(r.2) is ≤ xR ⟹ ν r.2 ≤ xR
    have hr2 : P.nu ⟨r.2, h2r⟩ ≤ xR := by
      apply (P.isLUB_constM_image ⟨r.2, h2r⟩).2
      rintro y ⟨c, hc, rfl⟩
      by_contra hy
      -- c ∈ K, and c ∈ C(r.2) ∩ Uᶜ(φ) = fires r.2, contradicting hd.2
      refine hd.2 ((Atom.loSet_iff_exists _ r.2).mpr ⟨c, hc, ?_⟩)
      rw [Atom.ofUc_Uc]; exact hy
    -- fires r.1 ⟹ some c ∈ C(r.1) ∩ K
    obtain ⟨c, hcr1, hcK⟩ := (Atom.loSet_iff_exists _ r.1).mp hd.1
    rw [Atom.ofUc_Uc] at hcK
    -- constM c ≤ ν r.1 ≤ ν r.2 ≤ xR, contradicting c ∈ K
    have hchain : P.constM c ≤ xR :=
      le_trans (P.prop_2_14_1 ⟨r.1, h1r⟩ hcr1) (le_trans hle_r hr2)
    exact (hcK : ¬ P.constM c ≤ xR) hchain
  · -- Discriminates: fires s.1, not s.2
    constructor
    · -- fires s.1: some c ∈ C(s.1) ∩ K, else M ⊨ s⁺
      by_contra hns1
      -- ¬ fires s.1 ⟹ every c ∈ C(s.1) is ≤ xR ⟹ ν s.1 ≤ xR ⟹ posTh
      have hle : P.nu ⟨s.1, h1⟩ ≤ xR := by
        refine (P.isLUB_constM_image ⟨s.1, h1⟩).2 ?_
        rintro y ⟨c, hc, rfl⟩
        by_contra hy
        exact hns1 ((Atom.loSet_iff_exists _ s.1).mpr
          ⟨c, hc, by rw [Atom.ofUc_Uc]; exact hy⟩)
      exact hnp ((P.pair_mem_posTh ⟨s.1, h1⟩ ⟨s.2, h2⟩).mpr hle)
    · -- ¬ fires s.2: every c ∈ C(s.2) is ≤ xR = ν s.2, so ∉ K
      intro hfire2
      obtain ⟨c, hcs2, hcK⟩ := (Atom.loSet_iff_exists _ s.2).mp hfire2
      rw [Atom.ofUc_Uc] at hcK
      exact hcK (P.prop_2_14_1 ⟨s.2, h2⟩ hcs2)

/-!
## Thm 3.19 — every semilattice is atomizable
-/

/-- `⊖_C` is compatible with `M`: it is lower than every term, so it discriminates no
duple. -/
theorem zero_compatible [Nonempty C] : Compatible P.posTh (Atom.zero C) := by
  rw [compatible_iff_not_discriminates]
  intro r hr hd
  obtain ⟨h1, h2, _⟩ := hr
  -- ⊖ fires r.2 since r.2 is admissible ⟹ nonempty
  exact hd.2 ((Atom.zero_loSet r.2).mpr (P.T.nonempty_of_mem h2))

/-- Proof of Thm 3.19: the set `A = {φ_s : M ⊨ s⁻} ∪ {⊖_C}`, where `φ_s` is "an atom
discriminating `s` and compatible with `M`, which exists as a consequence of Lemma 3.18". The
zero atom is given by its upper constant segment, so `C` is not assumed non-empty. -/
def chosenAtoms : Set (Atom C) :=
  {φ | ∃ (s : Duple C) (hs : s ∈ P.negTh), φ = Classical.choose (P.lem_3_18 hs)} ∪
    {φ | φ.Uc = Set.univ}

/-- Proof of Thm 3.19: "`A` is a set of atoms compatible with `M`, the zero atom
discriminating no duple at all". -/
theorem chosenAtoms_compatible {φ : Atom C} (hφ : φ ∈ P.chosenAtoms) :
    Compatible P.posTh φ := by
  rcases hφ with ⟨s, hs, rfl⟩ | hφ
  · exact (Classical.choose_spec (P.lem_3_18 hs)).1
  · intro r hr _
    obtain ⟨c, hc⟩ := P.T.nonempty_of_mem (P.isDupleOf_of_mem_posTh hr).2
    have hcU : c ∈ φ.Uc := by
      have h : φ.Uc = Set.univ := hφ
      rw [h]
      exact Set.mem_univ c
    exact ⟨c, hc, hcU⟩

/-- Proof of Thm 3.19: "`A` must atomize `M`". (AS3): "if `M ⊨ s⁻`, there must exist an
atom in `A` discriminating `s` by construction. On the other hand, since every atom in `A` is
compatible with `M`, if `M ⊨ s⁺`, there cannot be any atoms discriminating `s`". (AS6) "holds
because `⊖_C` is lower than every regular element". -/
theorem atomizes_chosenAtoms : Atomizes P P.chosenAtoms where
  as3 := by
    intro t s
    constructor
    · intro hle φ hφ hlo
      exact P.chosenAtoms_compatible hφ _ ((P.pair_mem_posTh t s).mpr hle) hlo
    · intro hord
      by_contra hnle
      have hneg : ((t : Set C), (s : Set C)) ∈ P.negTh :=
        ⟨⟨t.2, s.2⟩, fun hp => hnle ((P.pair_mem_posTh t s).mp hp)⟩
      have hd := (Classical.choose_spec (P.lem_3_18 hneg)).2
      exact hd.2 (hord _ (Or.inl ⟨_, hneg, rfl⟩) hd.1)
  as6 := by
    intro X hX
    obtain ⟨c, hc⟩ := P.T.nonempty_of_mem hX
    exact ⟨Atom.ofUc Set.univ ⟨c, Set.mem_univ c⟩, Or.inr rfl, c, hc, Set.mem_univ c⟩

/-- **Thm 3.19** · `\label{theorem:every_semilattice_atomizable}`: "Let `C` be a set of
constants and let `M` be a semilattice over `C` with terms `T`. Then `M` is atomizable." -/
theorem thm_3_19 : ∃ A : Set (Atom C), Atomizes P A :=
  ⟨P.chosenAtoms, P.atomizes_chosenAtoms⟩

/-- Prose after Def 2.16: "`Ω(M)` atomizes `M`, since every semilattice is atomizable,
Theorem 3.19". No atomization is assumed, unlike in `Atomizes.omega_atomizes`. -/
theorem atomizes_Omega : Atomizes P P.Omega :=
  P.atomizes_chosenAtoms.omega_atomizes

end Presentation

/-!
## Prop 3.20 — `□_R M` is the freest model
-/

/-- (AS6) for `Ω(M) ∖ dis_M(R)`: it "contains `⊖_C`, since `⊖_C` discriminates no duple,
and thus atomizes a semilattice by Proposition 2.21" (Def 3.17). -/
theorem crossSet_spawns [Nonempty C] {T : TermSet C} {A : Set (Atom C)}
    {R : Set (Duple C)} (hR : ∀ r ∈ R, T.mem r.2) :
    Spawns T (crossSet (Omega T A) R) := by
  intro X hX
  refine ⟨Atom.zero C, ?_, (Atom.zero_loSet X).mpr (T.nonempty_of_mem hX)⟩
  rw [mem_crossSet]
  refine ⟨zero_mem_Omega T A, fun r hr hd => ?_⟩
  -- ⊖ ∈ dis would mean ⊖ discriminates r, but ⊖ fires r.2 (admissible)
  obtain ⟨_, _, hnr2⟩ := mem_dis.mp hd
  exact hnr2 ((Atom.zero_loSet r.2).mpr (T.nonempty_of_mem (hR r hr)))

/-- **Prop 3.20** · `\label{proposition:full_crossing_freest}`: "`□_R M` is the freest
semilattice model of `Th₀⁺(M) ∪ R⁺` with terms `T`":
`IsFreest T (posTh T A ∪ R) (crossSet (Omega T A) R)`, where `posTh T (Omega T A) = posTh T A`.

As in the paper: the atoms of `□_R M` are in `Ω(M)` and not in `dis_M(R)`, so
`□_R M ⊨ Th₀⁺(M) ∪ R⁺`; and if `N ⊨ Th₀⁺(M) ∪ R⁺` and `N ⊨ s⁻`, an atom of `N` discriminating
`s` is in `Ω(M) ∖ dis_M(R)`, so `□_R M ⊨ s⁻`. -/
theorem prop_3_20 {T : TermSet C} {A : Set (Atom C)} {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) :
    IsFreest T (posTh T A ∪ R) (crossSet (Omega T A) R) := by
  have hsubΩ : crossSet (Omega T A) R ⊆ Omega T A := crossSet_subset _ R
  refine ⟨?_, ?_⟩
  · -- membership: posTh T A ∪ R ⊆ posTh T (crossSet)
    rintro d (hdA | hdR)
    · -- posTh T A ⊆ posTh T (crossSet): anti + Omega alignment
      have hstep : posTh T (Omega T A) ⊆ posTh T (crossSet (Omega T A) R) :=
        posTh_anti hsubΩ T
      rw [posTh_Omega] at hstep
      exact hstep hdA
    · -- R ⊆ posTh T (crossSet): no crossing atom discriminates d
      refine ⟨hR d hdR, fun φ hφ hfire1 => ?_⟩
      by_contra hnfire2
      -- φ ∈ crossSet discriminates d ∈ R ⟹ φ ∈ dis (Ω) d ⟹ φ removed
      rw [mem_crossSet] at hφ
      exact hφ.2 d hdR (mem_dis.mpr ⟨hφ.1, hfire1, hnfire2⟩)
  · -- minimality
    intro B hB s hs
    -- hs : s ∈ posTh T (crossSet); want s ∈ posTh T B
    refine ⟨hs.1, ?_⟩
    by_contra hnord
    -- ¬ atOrder B s.1 s.2 ⟹ some φ ∈ B discriminates s
    rw [show atOrder B s.1 s.2 = ∀ φ ∈ B, φ.loSet s.1 → φ.loSet s.2 from rfl]
      at hnord
    push Not at hnord
    obtain ⟨φ, hφB, hfire1, hnfire2⟩ := hnord
    -- φ discriminates nothing positive in B (B models posTh T A ∪ R)
    -- so φ ∈ Ω(M): it discriminates no duple of posTh T A
    have hφΩ : φ ∈ Omega T A := by
      rw [mem_Omega_iff_discriminates_neg]
      intro r hrD hdisc
      -- must show r ∈ negTh T A, i.e. ¬ atOrder A r.1 r.2
      refine ⟨hrD, fun hord => ?_⟩
      -- if atOrder A held, r ∈ posTh T A ⊆ posTh T B; but φ ∈ B discriminates r
      have hrposA : r ∈ posTh T A := ⟨hrD, hord⟩
      have hrB : r ∈ posTh T B := hB (Or.inl hrposA)
      exact hdisc.2 (hrB.2 φ hφB hdisc.1)
    -- φ ∉ disSet (Ω) R: it discriminates no r ∈ R (⊆ posTh T B)
    have hφnd : ∀ r ∈ R, φ ∉ dis (Omega T A) r := by
      intro r hrR hdis
      obtain ⟨_, hf1, hf2⟩ := mem_dis.mp hdis
      have hrB : r ∈ posTh T B := hB (Or.inr hrR)
      exact hf2 (hrB.2 φ hφB hf1)
    -- so φ ∈ crossSet and discriminates s ⟹ contradicts hs positivity
    have hφcross : φ ∈ crossSet (Omega T A) R := mem_crossSet.mpr ⟨hφΩ, hφnd⟩
    exact hnfire2 (hs.2 φ hφcross hfire1)

/-!
## Defs 3.16 and 3.17 for a finite list
-/

/-- For a finite list, the crossing of Def 3.17 has the positive theory of the crossing
of Def 3.16 taken from `Ω(M)`: both are the freest model of `Th₀⁺(M) ∪ R⁺` (`prop_3_20`,
`crossList_isFreest`). This is the case `A = Ω(M)` of `cor_3_21_2`. -/
theorem crossSet_posTh_eq_crossList {T : TermSet C} {A : Set (Atom C)}
    {L : List (Duple C)} (hL : ∀ r ∈ L, IsDupleOf T r) :
    posTh T (crossSet (Omega T A) {d | d ∈ L}) =
      posTh T (crossList (Omega T A) L) := by
  have h1 := prop_3_20 (A := A) (R := {d : Duple C | d ∈ L})
    (fun r hr => hL r hr)
  have h2 := crossList_isFreest (A := Omega T A) hL
  rw [posTh_Omega, Set.union_comm {d : Duple C | d ∈ L} (posTh T A)] at h2
  exact h1.posTh_eq h2

/-!
## Cor 3.21 — freest models exist; Defs 3.16 and 3.17 agree
-/

/-- Proof of Cor 3.21 (1): "every atom over `C` is compatible with `M`, Proposition 2.17,
so `Ω(M)` is the set of all atoms over `C`", for `M = F_{C;T}(∅)` atomized by all the atoms. -/
theorem Omega_univ_eq (T : TermSet C) :
    Omega T (Set.univ : Set (Atom C)) = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_Omega T Set.univ)

/-- **Cor 3.21 (1)** · `\label{corollary:freest_models}`, carrier-free: the atoms over `C` that
discriminate no duple of `R` atomize a freest model of `R⁺`. As in the paper: Prop 3.20 for
`M = F_{C;T}(∅)`, whose positive duples, "the pairs `(t, s)` with `C(t) ⊆ C(s)`", are
positive in every semilattice over `C` with terms `T`, "so the models of `Th₀⁺(M) ∪ R⁺` are
those of `R⁺`". -/
theorem crossSet_univ_isFreest {T : TermSet C} {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) :
    IsFreest T R (crossSet (Set.univ : Set (Atom C)) R) := by
  have h := prop_3_20 (A := (Set.univ : Set (Atom C))) hR
  rw [Omega_univ_eq] at h
  refine ⟨fun r hr => h.models (Or.inr hr), ?_⟩
  intro B hB
  refine h.freest ?_
  rintro d (hd | hd)
  · exact posTh_anti (Set.subset_univ B) T hd
  · exact hB hd

/-- **Cor 3.21 (1)**: "`⊖_C` among them": the zero atom discriminates no duple of `R`. -/
theorem zero_mem_crossSet_univ [Nonempty C] {T : TermSet C} {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) :
    Atom.zero C ∈ crossSet (Set.univ : Set (Atom C)) R := by
  rw [mem_crossSet]
  refine ⟨Set.mem_univ _, fun r hr hd => ?_⟩
  obtain ⟨_, _, hn2⟩ := mem_dis.mp hd
  exact hn2 ((Atom.zero_loSet r.2).mpr (T.nonempty_of_mem (hR r hr).2))

/-- **Cor 3.21 (1)** · `\label{corollary:freest_models}`, existence: the semilattice "spawned with
terms `T`, Proposition 2.21, by all the atoms over `C` that discriminate no duple of `R`"
models `R⁺`. This `spawned T (crossSet univ R)` is `F_{C;T}(R)`. -/
theorem cor_3_21_1_models {T : TermSet C} {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) :
    R ⊆ (spawned T (crossSet (Set.univ : Set (Atom C)) R)).posTh := by
  rw [spawned_posTh]
  exact (crossSet_univ_isFreest hR).models

/-- **Cor 3.21 (1)**, existence: `F_{C;T}(R)` is freer or as free as every semilattice `N`
over `C` with terms `T` that models `R⁺`: `N` is atomized by `Ω(N)` (Thm 3.19),
`crossSet_univ_isFreest` gives the inclusion of positive theories, and Prop 3.6 the
homomorphism. -/
theorem cor_3_21_1_freest {T : TermSet C} {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) {N : Type w} [SemilatticeSup N]
    (Q : Presentation C N) (hT : Q.T = T) (hQ : R ⊆ Q.posTh) :
    FreerOrAsFree (spawned T (crossSet (Set.univ : Set (Atom C)) R)) Q := by
  have hT' : (spawned T (crossSet (Set.univ : Set (Atom C)) R)).T = Q.T := by
    rw [spawned_T, hT]
  rw [freerOrAsFree_iff_posTh_subset hT', spawned_posTh]
  -- Q's theory is that of its full atomization, read over `T`
  have hΩ : Q.posTh = posTh T Q.Omega := by
    rw [Q.atomizes_Omega.posTh_eq, hT]
  have hQ' : R ⊆ posTh T Q.Omega := by
    rw [← hΩ]; exact hQ
  rw [hΩ]
  exact (crossSet_univ_isFreest hR).freest hQ'

/-- **Cor 3.21 (1)**, uniqueness "up to an interpretation-preserving isomorphism": "two
freest models of `R⁺` are each freer or as free as the other, so by Proposition 3.6 they have
the same positive duples, and the surjective, interpretation-preserving homomorphisms between
them are mutually inverse". -/
theorem cor_3_21_1_unique {T : TermSet C} {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) {N : Type w} [SemilatticeSup N]
    (P : Presentation C N) (hT : P.T = T) (hP : R ⊆ P.posTh)
    (hfreest : FreerOrAsFree P
      (spawned T (crossSet (Set.univ : Set (Atom C)) R))) :
    Presentation.InterpIso P (spawned T (crossSet (Set.univ : Set (Atom C)) R)) := by
  have hT' : P.T = (spawned T (crossSet (Set.univ : Set (Atom C)) R)).T := by
    rw [spawned_T, hT]
  exact interpIso_of_freerOrAsFree_both hT' hfreest (cor_3_21_1_freest hR P hT hP)

/-- **Cor 3.21 (2)** · `\label{corollary:freest_models}`: for a finite set `R` of duples of `M`,
given by a list, "Definitions 3.16 and 3.17 give the same semilattice `□_R M`, the freest
model of `Th₀⁺(M) ∪ R⁺`": the positive theories are equal. The crossing of Def 3.16 is taken
from any set of atoms `A` that atomizes `M`, as that definition allows, and the crossing of
Def 3.17 from `Ω(M)`. "Both are the freest model of `Th₀⁺(M) ∪ R⁺` with terms `T`, by
Corollary 3.15 and Proposition 3.20 respectively". -/
theorem cor_3_21_2 {T : TermSet C} {A : Set (Atom C)} {R : Set (Duple C)}
    {L : List (Duple C)} (hL : ∀ r ∈ L, IsDupleOf T r)
    (hRL : R = {d | d ∈ L}) :
    posTh T (crossSet (Omega T A) R) = posTh T (crossList A L) := by
  subst hRL
  have h1 := prop_3_20 (A := A) (R := {d : Duple C | d ∈ L})
    (fun r hr => hL r hr)
  have h2 := crossList_isFreest (A := A) hL
  rw [Set.union_comm {d : Duple C | d ∈ L} (posTh T A)] at h2
  exact h1.posTh_eq h2

/-- **Cor 3.21 (2)** for the spawned semilattices (Prop 2.21): they are isomorphic by an
interpretation-preserving isomorphism. -/
theorem cor_3_21_2_iso {T : TermSet C} {A : Set (Atom C)} {R : Set (Duple C)}
    {L : List (Duple C)} (hL : ∀ r ∈ L, IsDupleOf T r)
    (hRL : R = {d | d ∈ L}) :
    Presentation.InterpIso (spawned T (crossSet (Omega T A) R))
      (spawned T (crossList A L)) := by
  refine interpIso_of_posTh_eq ?_ ?_
  · rw [spawned_T, spawned_T]
  · rw [spawned_posTh, spawned_posTh]
    exact cor_3_21_2 hL hRL
