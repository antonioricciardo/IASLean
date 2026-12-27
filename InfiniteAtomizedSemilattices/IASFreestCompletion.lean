/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASFreestCompletion.lean — completions and the freest completion (paper §4, Prop 4.19,
Prop 4.21, Thm 4.22, Cor 4.23, Prop 4.33).

Formalizes Prop 4.19, the freest completion of the paragraph before Thm 4.22, Thm 4.22,
Cor 4.23, and the statements of Prop 4.21 and Prop 4.33, for presented semilattices.

Design choices:
* A completion is Def 2.9: `HasCompletion P Q := ∃ f : InterpHom P Q, f.IsCompletion`
  (IASInterpHom). "`M` a complete semilattice over `C`" of Prop 4.19 is the hypothesis that
  the terms of `M` are all non-empty subsets of `C`, `Q.T.IsComplete`, as fixed at the
  beginning of §4.
* Two sets of terms that contain all non-empty subsets of `C` are equal
  (`TermSet.eq_of_isComplete`), as Prop 3.6 requires of the two semilattices it compares.
* `IsFreestCompletion P Q`: `Q` is a completion of `P`, freer or as free (Def 3.5) than
  every completion of `P` whose carrier lies in the universe of `C`. Nothing is lost: the
  complete semilattice spawned by `Ω(S)` lies in that universe, and
  `IsFreestCompletion.freerOrAsFree` proves the property for completions in any universe.
* The complete semilattice `M_Ω` spawned by `Ω(S)` (Thm 4.22) is
  `spawned (TermSet.all C) P.Omega`, and the one spawned by an atomization `A` is
  `spawned (TermSet.all C) A`: the construction of Prop 2.21 with all non-empty subsets
  of `C` as terms.

Choice: `completionMap` (Prop 4.19 (1), ⇐) chooses a term for each element (`Exists.choose`
on `nu_surjective`), the paper's "define `i(ν_S(t)) = ν_M(t)`".
-/
module

public import InfiniteAtomizedSemilattices.IASCompletions
public import InfiniteAtomizedSemilattices.IASLimitAtoms

/-!
# IASLean §4 — completions and the freest completion (Prop 4.19, Thm 4.22, Cor 4.23)

Contents:

* `TermSet.eq_of_isComplete`; `InterpHom.le_iff_of_injective`.
* **Prop 4.19 (1)**: `prop_4_19_1`, with `posTh_agree_of_isCompletion` (⇒) and
  `completionMap`, `completionHomOfAgree` (⇐). **Prop 4.19 (2)**: `prop_4_19_2`.
  `omega_subset_of_hasCompletion`: every atom compatible with a completion of `S` is
  compatible with `S`.
* **The freest completion**: `IsFreestCompletion`, with `IsFreestCompletion.posTh_eq`,
  `IsFreestCompletion.freerOrAsFree` and the uniqueness `IsFreestCompletion.interpIso`.
* **Thm 4.22**: `thm_4_22` (the complete semilattice spawned by `Ω(S)` is the freest
  completion of `S`), `thm_4_22_Omega_atomizes`, `IsFreestCompletion.atomizes_Omega`.
* **Cor 4.23**: `cor_4_23`, `cor_4_23_spawned`, `IsFreestCompletion.nrM_eq`.
* `hasCompletion_spawned`: the complete semilattice spawned by an atomization of `S` is a
  completion of `S` (first step of the proof of Prop 4.21). **Prop 4.21**: `prop_4_21`.
* **Prop 4.33**: `prop_4_33`.
-/

@[expose] public section

universe u v w w'

variable {C : Type u}

/-! ## Two sets of terms with all non-empty subsets are equal -/

/-- A set of terms that contains all non-empty subsets of `C` is determined: two such sets
of terms are equal. -/
theorem TermSet.eq_of_isComplete {T T' : TermSet C} (h : T.IsComplete)
    (h' : T'.IsComplete) : T = T' := by
  obtain ⟨m, hs, hu, hn⟩ := T
  obtain ⟨m', hs', hu', hn'⟩ := T'
  have hmem : m = m' := by
    funext X
    exact propext ⟨fun hX => h' X (hn hX), fun hX => h X (hn' hX)⟩
  subst hmem
  rfl

/-! ## Injective homomorphisms reflect the order -/

namespace InterpHom

variable {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
  {P : Presentation C M} {Q : Presentation C N}

/-- An injective homomorphism of semilattices reflects the order (used in the proof of
Prop 4.19 (1): "since `i` is an injective homomorphism"). -/
theorem le_iff_of_injective (f : InterpHom P Q) (hf : Function.Injective f.toFun)
    {x y : M} : f.toFun x ≤ f.toFun y ↔ x ≤ y := by
  constructor
  · intro h
    have hEq : f.toFun (x ⊔ y) = f.toFun y := by
      rw [f.map_sup, sup_eq_right.mpr h]
    exact sup_eq_right.mp (hf hEq)
  · exact fun h => f.mono h

end InterpHom

namespace Presentation

variable {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]

/-! ## Prop 4.19 (1) -/

/-- **Prop 4.19 (1)**, (⇒): a completion `M` of `S` has the same positive duples over `T`
as `S`. Paper proof: `S ⊨ r⁺` iff `ν_S(r_R) = ν_S(r_L) ⊙ ν_S(r_R)`; "since `i` is an
injective homomorphism with `i(ν_S(t)) = ν_M(t)` for `t ∈ T`", iff
`ν_M(r_R) = ν_M(r_L) ⊙ ν_M(r_R)`. -/
theorem posTh_agree_of_isCompletion {P : Presentation C M} {Q : Presentation C N}
    {f : InterpHom P Q} (hf : f.IsCompletion) :
    ∀ r : Duple C, IsDupleOf P.T r → (r ∈ P.posTh ↔ r ∈ Q.posTh) := by
  intro r hr
  obtain ⟨h1, h2⟩ := hr
  constructor
  · rintro ⟨_, _, hle⟩
    refine ⟨hf.subset _ h1, hf.subset _ h2, ?_⟩
    rw [← f.map_nu r.1 h1 (hf.subset _ h1), ← f.map_nu r.2 h2 (hf.subset _ h2)]
    exact f.mono hle
  · rintro ⟨h1', h2', hle⟩
    refine ⟨h1, h2, ?_⟩
    have e1 := f.map_nu r.1 h1 h1'
    have e2 := f.map_nu r.2 h2 h2'
    have hfle : f.toFun (P.nu ⟨r.1, h1⟩) ≤ f.toFun (P.nu ⟨r.2, h2⟩) := by
      rw [e1, e2]
      exact hle
    exact (f.le_iff_of_injective hf.injective).mp hfle

/-- Under agreement on the positive duples over `T`, the order of the terms of `T` is the
same in `S` and in `M` ("`ν_S(t) = ν_S(s)` if and only if `S ⊨ (t ≤ s)` and
`S ⊨ (s ≤ t)`, which holds if and only if the same holds in `M`"). -/
theorem nu_le_iff_of_agree {P : Presentation C M} {Q : Presentation C N}
    (hTT : ∀ X : Set C, P.T.mem X → Q.T.mem X)
    (hagree : ∀ r : Duple C, IsDupleOf P.T r → (r ∈ P.posTh ↔ r ∈ Q.posTh))
    (t s : Free P.T) :
    P.nu t ≤ P.nu s ↔ Q.nu (Free.lift hTT t) ≤ Q.nu (Free.lift hTT s) := by
  rw [← P.pair_mem_posTh t s, ← Q.pair_mem_posTh (Free.lift hTT t) (Free.lift hTT s)]
  exact hagree ((t : Set C), (s : Set C)) ⟨t.2, s.2⟩

/-- The map of **Prop 4.19 (1)**, (⇐): "define `i : S → M` by `i(ν_S(t)) = ν_M(t)`", through
a chosen term for each element. -/
noncomputable def completionMap (P : Presentation C M) (Q : Presentation C N)
    (hTT : ∀ X : Set C, P.T.mem X → Q.T.mem X) : M → N :=
  fun x => Q.nu (Free.lift hTT (P.nu_surjective x).choose)

/-- `i(ν_S(t)) = ν_M(t)` for every `t ∈ T` ("so `i` is well defined"). -/
theorem completionMap_nu {P : Presentation C M} {Q : Presentation C N}
    (hTT : ∀ X : Set C, P.T.mem X → Q.T.mem X)
    (hagree : ∀ r : Duple C, IsDupleOf P.T r → (r ∈ P.posTh ↔ r ∈ Q.posTh))
    (t : Free P.T) : completionMap P Q hTT (P.nu t) = Q.nu (Free.lift hTT t) := by
  have hc : P.nu (P.nu_surjective (P.nu t)).choose = P.nu t :=
    (P.nu_surjective (P.nu t)).choose_spec
  show Q.nu (Free.lift hTT (P.nu_surjective (P.nu t)).choose) = Q.nu (Free.lift hTT t)
  exact le_antisymm ((nu_le_iff_of_agree hTT hagree _ _).mp hc.le)
    ((nu_le_iff_of_agree hTT hagree _ _).mp hc.ge)

/-- **Prop 4.19 (1)**, (⇐): if `S` and `M` have the same positive duples over `T`, the
map `i` is an interpretation-preserving homomorphism ("it is a homomorphism because
`t ∪ s ∈ T` for `t, s ∈ T` … by construction, `i` is interpretation-preserving"). -/
noncomputable def completionHomOfAgree {P : Presentation C M} {Q : Presentation C N}
    (hTT : ∀ X : Set C, P.T.mem X → Q.T.mem X)
    (hagree : ∀ r : Duple C, IsDupleOf P.T r → (r ∈ P.posTh ↔ r ∈ Q.posTh)) :
    InterpHom P Q where
  toFun := completionMap P Q hTT
  map_sup x y := by
    obtain ⟨t, rfl⟩ := P.nu_surjective x
    obtain ⟨s, rfl⟩ := P.nu_surjective y
    have hl : Free.lift hTT (t ⊔ s) = Free.lift hTT t ⊔ Free.lift hTT s := Subtype.ext rfl
    rw [← P.nu_sup, completionMap_nu hTT hagree, completionMap_nu hTT hagree,
      completionMap_nu hTT hagree, hl, Q.nu_sup]
  map_nu X h1 _ := completionMap_nu hTT hagree ⟨X, h1⟩

/-- "So `i` is well defined and injective." -/
theorem completionHomOfAgree_injective {P : Presentation C M} {Q : Presentation C N}
    (hTT : ∀ X : Set C, P.T.mem X → Q.T.mem X)
    (hagree : ∀ r : Duple C, IsDupleOf P.T r → (r ∈ P.posTh ↔ r ∈ Q.posTh)) :
    Function.Injective (completionHomOfAgree hTT hagree).toFun := by
  intro x y hxy
  obtain ⟨t, rfl⟩ := P.nu_surjective x
  obtain ⟨s, rfl⟩ := P.nu_surjective y
  have hxy' : Q.nu (Free.lift hTT t) = Q.nu (Free.lift hTT s) := by
    rw [← completionMap_nu hTT hagree t, ← completionMap_nu hTT hagree s]
    exact hxy
  exact le_antisymm ((nu_le_iff_of_agree hTT hagree t s).mpr hxy'.le)
    ((nu_le_iff_of_agree hTT hagree s t).mpr hxy'.ge)

/-- **Prop 4.19 (1)** · `\label{proposition:completion_atomization_base}`. Let `S` have
terms `T` and let `M` be a complete semilattice over `C` (its terms are all non-empty
subsets of `C`). Then `M` is a completion of `S` if and only if `S` and `M` have the same
positive duples over `T`. -/
theorem prop_4_19_1 {P : Presentation C M} {Q : Presentation C N} (hT : Q.T.IsComplete) :
    P.HasCompletion Q ↔ ∀ r : Duple C, IsDupleOf P.T r → (r ∈ P.posTh ↔ r ∈ Q.posTh) := by
  constructor
  · rintro ⟨f, hf⟩
    exact posTh_agree_of_isCompletion hf
  · intro hagree
    have hTT : ∀ X : Set C, P.T.mem X → Q.T.mem X :=
      fun X hX => hT X (P.T.nonempty_of_mem hX)
    exact ⟨completionHomOfAgree hTT hagree,
      ⟨completionHomOfAgree_injective hTT hagree, hT⟩⟩

/-! ## Prop 4.19 (2) -/

/-- **Prop 4.19 (2)** · `\label{proposition:completion_atomization_base}`. If `M` is a
completion of `S`, any atomization of `M` is also an atomization of `S`. Paper proof: "by
(1), the duples of `S` are positive if and only if they are also positive in `M`"; so the
positive theory of `S` is the part over `T` of the theory of `B`, and the upper constant
segments of `B` cover `C`. -/
theorem prop_4_19_2 {P : Presentation C M} {Q : Presentation C N}
    (hc : P.HasCompletion Q) {B : Set (Atom C)} (hB : Atomizes Q B) : Atomizes P B := by
  obtain ⟨f, hf⟩ := hc
  have hagree := posTh_agree_of_isCompletion hf
  refine atomizes_iff_posTh_eq.mpr ⟨?_, ?_⟩
  · ext r
    constructor
    · intro hr
      have hdup := P.isDupleOf_of_mem_posTh hr
      have hrQ : r ∈ Q.posTh := (hagree r hdup).mp hr
      rw [hB.posTh_eq] at hrQ
      exact ⟨hdup, hrQ.2⟩
    · rintro ⟨hdup, hord⟩
      refine (hagree r hdup).mpr ?_
      rw [hB.posTh_eq]
      exact ⟨⟨hf.subset _ hdup.1, hf.subset _ hdup.2⟩, hord⟩
  · intro X hX
    exact hB.as6 X (hf.subset X hX)

/-- "Every atom compatible with `M` is compatible with `S`", for a completion `M` of `S`
(proofs of Prop 4.21, Thm 4.22 and Cor 4.23): a duple positive in `S` is positive in `M`,
Prop 4.19 (1), so an atom that discriminates no duple positive in `M` discriminates no
duple positive in `S`. -/
theorem omega_subset_of_hasCompletion {P : Presentation C M} {Q : Presentation C N}
    (hc : P.HasCompletion Q) : Q.Omega ⊆ P.Omega := by
  obtain ⟨f, hf⟩ := hc
  intro φ hφ r hr hlo
  exact hφ r ((posTh_agree_of_isCompletion hf r (P.isDupleOf_of_mem_posTh hr)).mp hr) hlo

/-! ## The freest completion -/

/-- **The freest completion** (paragraph before Thm 4.22): "a completion of `S` is the
freest completion of `S` if it is freer or as free as every completion of `S`,
Definition 3.5". The completions it is compared with range over carriers in the universe
of `C` (see the file header; `IsFreestCompletion.freerOrAsFree` gives every universe). -/
def IsFreestCompletion (P : Presentation C M) (Q : Presentation C N) : Prop :=
  P.HasCompletion Q ∧
    ∀ (N' : Type u) [SemilatticeSup N'] (Q' : Presentation C N'),
      P.HasCompletion Q' → FreerOrAsFree Q Q'

/-! ## Thm 4.22 — the complete semilattice spawned by `Ω(S)` -/

/-- **Thm 4.22**, "the complete semilattice `M_Ω` over `C` spawned by `Ω(S)`, Prop 2.21,
which applies since `⊖_C ∈ Ω(S)`": `Ω(S)` atomizes it. -/
theorem thm_4_22_Omega_atomizes [Nonempty C] (P : Presentation C M) :
    Atomizes (spawned (TermSet.all C) P.Omega) P.Omega :=
  atomizes_spawned_of_spawns (spawns_of_zero_mem P.zero_mem_Omega)

/-- **Thm 4.22**, proof: "since `Ω(S)` atomizes `S`, the semilattices `S` and `M_Ω` have the
same positive duples over `T`, namely those discriminated by no atom of `Ω(S)`". -/
theorem posTh_agree_spawned_Omega (P : Presentation C M) :
    ∀ r : Duple C, IsDupleOf P.T r →
      (r ∈ P.posTh ↔ r ∈ (spawned (TermSet.all C) P.Omega).posTh) := by
  intro r hr
  rw [spawned_posTh, P.atomizes_Omega.posTh_eq]
  constructor
  · rintro ⟨-, hord⟩
    exact ⟨⟨P.T.nonempty_of_mem hr.1, P.T.nonempty_of_mem hr.2⟩, hord⟩
  · rintro ⟨-, hord⟩
    exact ⟨hr, hord⟩

/-- **Thm 4.22**, proof: "so `M_Ω` is a completion of `S` by Prop 4.19 (1)". -/
theorem thm_4_22_hasCompletion (P : Presentation C M) :
    P.HasCompletion (spawned (TermSet.all C) P.Omega) :=
  (prop_4_19_1 (P := P) (Q := spawned (TermSet.all C) P.Omega)
    TermSet.all_isComplete).mpr P.posTh_agree_spawned_Omega

/-- **Thm 4.22**, proof: `M_Ω` is freer or as free as every completion `M'` of `S`. Paper
proof: a duple `r` with `M' ⊨ r⁻` is discriminated by some `φ ∈ Ω(M')`; "a duple positive
in `S` is positive in `M'`, so `φ` discriminates no duple positive in `S`, that is,
`φ ∈ Ω(S)`, and `M_Ω ⊨ r⁻`. By Prop 3.6, `M_Ω` is freer or as free as `M'`." -/
theorem thm_4_22_freer (P : Presentation C M) {N' : Type w'} [SemilatticeSup N']
    (Q' : Presentation C N') (hc : P.HasCompletion Q') :
    FreerOrAsFree (spawned (TermSet.all C) P.Omega) Q' := by
  have hT' : Q'.T.IsComplete := hc.allTerms
  have hT : (spawned (TermSet.all C) P.Omega).T = Q'.T :=
    TermSet.eq_of_isComplete TermSet.all_isComplete hT'
  refine (freerOrAsFree_iff_posTh_subset hT).mpr ?_
  have hsub : Q'.Omega ⊆ P.Omega := omega_subset_of_hasCompletion hc
  rw [spawned_posTh, Q'.atomizes_Omega.posTh_eq]
  rintro r ⟨hdup, hord⟩
  exact ⟨⟨hT' _ hdup.1, hT' _ hdup.2⟩, fun φ hφ hlo => hord φ (hsub hφ) hlo⟩

/-- **Thm 4.22** · `\label{theorem:freest_completion}`. The complete semilattice over `C`
spawned by `Ω(S)` is the freest completion of `S`; with `thm_4_22_Omega_atomizes`,
"`Ω(S)` is an atomization for the freest completion of `S`". -/
theorem thm_4_22 (P : Presentation C M) :
    IsFreestCompletion P (spawned (TermSet.all C) P.Omega) := by
  refine ⟨P.thm_4_22_hasCompletion, ?_⟩
  intro N' _ Q' hc
  exact P.thm_4_22_freer Q' hc

/-- A freest completion of `S` has the positive theory of `M_Ω`. -/
theorem IsFreestCompletion.posTh_eq {P : Presentation C M} {Q : Presentation C N}
    (h : IsFreestCompletion P Q) :
    Q.posTh = (spawned (TermSet.all C) P.Omega).posTh := by
  have hT : Q.T = (spawned (TermSet.all C) P.Omega).T :=
    TermSet.eq_of_isComplete h.1.allTerms TermSet.all_isComplete
  apply Set.Subset.antisymm
  · exact (freerOrAsFree_iff_posTh_subset hT).mp
      (h.2 _ (spawned (TermSet.all C) P.Omega) P.thm_4_22_hasCompletion)
  · exact (freerOrAsFree_iff_posTh_subset hT.symm).mp (P.thm_4_22_freer Q h.1)

/-- A freest completion is freer or as free as every completion of `S`, whatever the
universe of its carrier. -/
theorem IsFreestCompletion.freerOrAsFree {P : Presentation C M} {Q : Presentation C N}
    (h : IsFreestCompletion P Q) {N' : Type w'} [SemilatticeSup N']
    (Q' : Presentation C N') (hc : P.HasCompletion Q') :
    FreerOrAsFree Q Q' := by
  have hT : Q.T = Q'.T := TermSet.eq_of_isComplete h.1.allTerms hc.allTerms
  have hT₀ : (spawned (TermSet.all C) P.Omega).T = Q'.T :=
    TermSet.eq_of_isComplete TermSet.all_isComplete hc.allTerms
  refine (freerOrAsFree_iff_posTh_subset hT).mpr ?_
  rw [h.posTh_eq]
  exact (freerOrAsFree_iff_posTh_subset hT₀).mp (P.thm_4_22_freer Q' hc)

/-- **The freest completion** "is unique up to an interpretation-preserving isomorphism, as
in the proof of Cor 3.21". -/
theorem IsFreestCompletion.interpIso {P : Presentation C M} {Q₁ : Presentation C N}
    {N₂ : Type w'} [SemilatticeSup N₂] {Q₂ : Presentation C N₂}
    (h₁ : IsFreestCompletion P Q₁) (h₂ : IsFreestCompletion P Q₂) :
    InterpIso Q₁ Q₂ :=
  interpIso_of_posTh_eq (TermSet.eq_of_isComplete h₁.1.allTerms h₂.1.allTerms)
    (h₁.posTh_eq.trans h₂.posTh_eq.symm)

/-- **Thm 4.22** · `\label{theorem:freest_completion}`, for any freest completion `M` of
`S`: `Ω(S)` is an atomization of `M`. -/
theorem IsFreestCompletion.atomizes_Omega [Nonempty C] {P : Presentation C M}
    {Q : Presentation C N} (h : IsFreestCompletion P Q) : Atomizes Q P.Omega := by
  have hT : Q.T = TermSet.all C :=
    TermSet.eq_of_isComplete h.1.allTerms TermSet.all_isComplete
  refine atomizes_iff_posTh_eq.mpr ⟨?_, spawns_of_zero_mem P.zero_mem_Omega⟩
  rw [h.posTh_eq, spawned_posTh, hT]

/-! ## Cor 4.23 -/

/-- Equal positive theories, equal compatible atoms. -/
theorem omega_congr_posTh {N' : Type w'} [SemilatticeSup N']
    {Q : Presentation C N} {Q' : Presentation C N'} (h : Q.posTh = Q'.posTh) :
    Q.Omega = Q'.Omega := by
  show {φ | Compatible Q.posTh φ} = {φ | Compatible Q'.posTh φ}
  rw [h]

/-- **Cor 4.23** at `M_Ω`: `Ω(M_Ω) = Ω(S)`. Paper proof: `Ω(S)` atomizes `M_Ω`
(Thm 4.22), so `Ω(S) ⊆ Ω(M_Ω)`; and an atom not in `Ω(S)` discriminates a duple positive in
`S`, which is positive in the completion `M_Ω`, so it is not in `Ω(M_Ω)`. -/
theorem cor_4_23_spawned [Nonempty C] (P : Presentation C M) :
    (spawned (TermSet.all C) P.Omega).Omega = P.Omega :=
  Set.Subset.antisymm (omega_subset_of_hasCompletion P.thm_4_22_hasCompletion)
    P.thm_4_22_Omega_atomizes.subset_Omega

/-- **Cor 4.23** · `\label{corollary:freest_completion_same_atoms}`. Let `M` be the freest
completion of `S`. Then `Ω(M) = Ω(S)`. -/
theorem cor_4_23 [Nonempty C] {P : Presentation C M} {Q : Presentation C N}
    (h : IsFreestCompletion P Q) : Q.Omega = P.Omega :=
  (omega_congr_posTh h.posTh_eq).trans P.cor_4_23_spawned

/-- By **Cor 4.23**, `S` and its freest completion have the same non-redundant atoms
(used in Ex 4.24: "`φ₀` is also non-redundant with the freest completion of `S`"). -/
theorem IsFreestCompletion.nrM_eq [Nonempty C] {P : Presentation C M}
    {Q : Presentation C N} (h : IsFreestCompletion P Q) : Q.NRM = P.NRM := by
  show IrrSet Q.Omega = IrrSet P.Omega
  rw [cor_4_23 h]

/-! ## The complete semilattice spawned by an atomization -/

/-- For an atomization `A` of `S`, `S` and the complete semilattice spawned by `A` have
the same positive duples over `T`: those discriminated by no atom of `A`. -/
theorem posTh_agree_spawned {P : Presentation C M} {A : Set (Atom C)}
    (hA : Atomizes P A) :
    ∀ r : Duple C, IsDupleOf P.T r →
      (r ∈ P.posTh ↔ r ∈ (spawned (TermSet.all C) A).posTh) := by
  intro r hr
  rw [spawned_posTh, hA.posTh_eq]
  constructor
  · rintro ⟨-, hord⟩
    exact ⟨⟨P.T.nonempty_of_mem hr.1, P.T.nonempty_of_mem hr.2⟩, hord⟩
  · rintro ⟨-, hord⟩
    exact ⟨hr, hord⟩

/-- **Prop 4.21**, proof: "let `M` be the complete model atomized by `A₁`, a completion of
`S` by Prop 4.19 (1), since `A₁` also atomizes `S`". -/
theorem hasCompletion_spawned {P : Presentation C M} {A : Set (Atom C)}
    (hA : Atomizes P A) : P.HasCompletion (spawned (TermSet.all C) A) :=
  (prop_4_19_1 (P := P) (Q := spawned (TermSet.all C) A)
    TermSet.all_isComplete).mpr (posTh_agree_spawned hA)

/-! ## Prop 4.21 -/

/-- **Prop 4.21**. "Let `A₁` and `A₂` be completely equivalent atomizations of `S`. Then,
`A₁ ∩ NR(S) = A₂ ∩ NR(S)` and `A₁ ∩ NWR(S) = A₂ ∩ NWR(S)`." The first equality is
`prop_4_21_theory`; the second is "immediate, since `NWR(S) ⊆ NR(S)`". -/
theorem prop_4_21 {P : Presentation C M} {A₁ A₂ : Set (Atom C)} (h₁ : Atomizes P A₁)
    (h₂ : Atomizes P A₂) (heq : CompletelyEquivalent A₁ A₂) :
    A₁ ∩ P.NRM = A₂ ∩ P.NRM ∧ A₁ ∩ P.NWRM = A₂ ∩ P.NWRM := by
  have hNR : A₁ ∩ P.NRM = A₂ ∩ P.NRM := by
    rw [nrM_eq h₁]
    exact (prop_4_21_theory h₁.as6 h₂.as6 heq).1
  have hsub : P.NWRM ⊆ P.NRM := by
    rw [nwrM_eq_nremM]
    exact P.nremM_subset_nrM
  refine ⟨hNR, ?_⟩
  ext φ
  constructor
  · rintro ⟨hA, hN⟩
    exact ⟨((Set.ext_iff.mp hNR φ).mp ⟨hA, hsub hN⟩).1, hN⟩
  · rintro ⟨hA, hN⟩
    exact ⟨((Set.ext_iff.mp hNR φ).mpr ⟨hA, hsub hN⟩).1, hN⟩

/-! ## Prop 4.33 -/

/-- **Prop 4.33** · `\label{proposition:completion_finitely_generated_NR}`. "Every atom of
a completion of a finitely generated semilattice `S` is obtainable as a join of the
non-redundant atoms of `S`." Paper proof: `Ω(M) ⊆ Ω(S)` for a completion `M` of `S`
(`omega_subset_of_hasCompletion`), and an atom of `Ω(S)` is non-redundant with `S` or, by
Thm 4.31, a join of atoms of `NR(S)`. ("In particular, `S` itself is atomized by
`NR(S)`": `prop_4_33_atomizes`, IASLimitAtoms.) -/
theorem prop_4_33 (P : Presentation C M) (hfin : P.T.IsFinitary) {Q : Presentation C N}
    (hc : P.HasCompletion Q) {φ : Atom C} (hφ : φ ∈ Q.Omega) : IsJoinOfAtoms φ P.NRM := by
  have h := P.atomizes_Omega
  have hφ' : φ ∈ _root_.Omega P.T P.Omega := by
    rw [← h.Omega_eq]
    exact omega_subset_of_hasCompletion hc hφ
  have hjoin := isJoinOf_nrSetM_of_mem_Omega_of_finitary hfin hφ'
  rw [← nrM_eq h] at hjoin
  exact hjoin

end Presentation
