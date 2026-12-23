/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASAlignment.lean — aligned congruences and full crossing as a quotient (paper §3).

Formalizes Lem 3.24 (`lemma:aligned`), Lem 3.25 (`lemma:principal_aligned`), Thm 3.26
(`theorem:congruences`) and Cor 3.27 (`corollary:compactness`). Def 3.23, the congruence
`θ_R`, the homomorphism `h_R` and its kernel are in IASCongruences; the generic part of
Lem 3.25 (1) and the Correspondence Theorem are in IASSupCongruence.

Correspondence with the text:
* The statements about `ker h_R` are given twice: with the element-wise kernel
  `kerCongruence` (IASCongruences), and, in the forms named `_hR`, with the kernel of the
  homomorphism `h_R` (`crossHom`) literally.
* "`□_R M = M/θ`" is the equality `θ = ker h_R`. Thm 3.26 (1) and (3) are also stated in
  the form "the quotient is atomized by the atoms of the crossing", for the crossing of
  Def 3.10 and Def 3.16 that the text names there.
* The proofs follow the text. Thm 3.26 (2) is proved by induction on the finite set `R`,
  through the quotient `M/θ'`, Lem 3.25 in that quotient and the Correspondence Theorem;
  the minimality of `ker h_R` uses the atomization of `M/θ` by all its compatible atoms
  where the text names the homomorphism `g : □_R M → M/θ`.
-/

import InfiniteAtomizedSemilattices.IASCongruences

/-!
# IASLean §3 — Lem 3.24, Lem 3.25, Thm 3.26, Cor 3.27

* `SupCongruence.sup'_rel_squeeze` — a finite join of elements below `y` modulo `θ`.
* Lem 3.24: `lem_3_24_ab`, `projHom` (+ `_toFun`, `_ker`), `lem_3_24_bc`, `lem_3_24_ca`,
  `lem_3_24_freer`, `lem_3_24_posTh`, `lem_3_24_finitary`.
* Lem 3.25: `SupCongruence.lem_3_25_1` and `lem_3_25_1_greatest` (IASSupCongruence),
  `lem_3_25_2`, `lem_3_25`.
* Thm 3.26: `quot_models_of_thetaR_le`, `thm_3_26_min`, `thm_3_26` (+ `_hR`),
  `thm_3_26_iff` (+ `_hR`); (1) `thm_3_26_1_aligned`, `thm_3_26_1`; (2)
  `aligned_join_principal`, `thm_3_26_2_aligned`, `thm_3_26_2` (+ `_hR`, `_atomizes`),
  `pairDuples`, `fgCongruence`, `thm_3_26_2_fg`; (3) `thm_3_26_3_aligned`,
  `thm_3_26_3_crossSet`, `thm_3_26_3`.
* Cor 3.27: `crossingCongruence_rel_iff_exists_finite`, `cor_3_27_mpr`, `cor_3_27_mp`,
  `cor_3_27`.
-/

universe u v w

variable {C : Type u} {M : Type v} [SemilatticeSup M]

/-! ## A finite join modulo a congruence (used by `lem_3_24_finitary`) -/

namespace SupCongruence

/-- If `f i ⊙ y θ y` for every `i ∈ s` (`s` finite and non-empty), then
`(⨆ i ∈ s, f i) ⊙ y θ y`: a homomorphism preserves finite joins. -/
theorem sup'_rel_squeeze {ι : Type*} (θ : SupCongruence M) (s : Finset ι)
    (hne : s.Nonempty) (f : ι → M) (y : M)
    (hf : ∀ i ∈ s, θ.rel (f i ⊔ y) y) :
    θ.rel (s.sup' hne f ⊔ y) y := by
  refine Finset.sup'_induction (p := fun x => θ.rel (x ⊔ y) y) hne f ?_ hf
  intro a₁ h₁ a₂ h₂
  -- `(a₁ ⊔ y) ⊔ (a₂ ⊔ y)  θ  y ⊔ y = y`
  have key : θ.rel ((a₁ ⊔ y) ⊔ (a₂ ⊔ y)) y := by
    have hcg := θ.rel_sup_congr h₁ h₂    -- θ.rel ((a₁⊔y)⊔(a₂⊔y)) (y ⊔ y)
    rwa [sup_idem y] at hcg
  -- rearrange the LHS: `(a₁ ⊔ a₂) ⊔ y = (a₁ ⊔ y) ⊔ (a₂ ⊔ y)`
  have hEq : (a₁ ⊔ a₂) ⊔ y = (a₁ ⊔ y) ⊔ (a₂ ⊔ y) := by
    rw [sup_sup_sup_comm, sup_idem y]
  rw [hEq]; exact key

end SupCongruence

namespace Presentation

variable (P : Presentation C M)

/-! ## Lem 3.24 — the three equivalent conditions and their consequences -/

/-- **Lem 3.24 (a)⇒(b)** · `\label{lemma:aligned}`: if `θ` is `T`-aligned, `M/θ` is a
semilattice over `C` through `π_θ`, `T` is a set of terms for `M/θ`, and
`ν_{M/θ} = π_θ ∘ ν_M`. The witness is `P.quot θ halign`: every element of `M/θ` is
`π_θ(ν_M(t))`, and alignment makes it the least upper bound of the classes of the constants
of `t`. -/
theorem lem_3_24_ab (θ : SupCongruence M) (halign : P.Aligned θ) :
    ∃ Q : Presentation C θ.Quot, Q.T = P.T ∧
      ∀ (X : Set C) (h1 : P.T.mem X) (h2 : Q.T.mem X),
        Q.nu ⟨X, h2⟩ = θ.proj (P.nu ⟨X, h1⟩) :=
  ⟨P.quot θ halign, rfl, fun _ _ _ => rfl⟩

/-- **Lem 3.24 (b)⇒(c)**, the map: `π_θ : M → M/θ` as a surjective interpretation-preserving
homomorphism onto a presentation `Q` of `M/θ` with `ν_Q = π_θ ∘ ν_M`. -/
def projHom (θ : SupCongruence M) (Q : Presentation C θ.Quot)
    (hnu : ∀ (X : Set C) (h1 : P.T.mem X) (h2 : Q.T.mem X),
      Q.nu ⟨X, h2⟩ = θ.proj (P.nu ⟨X, h1⟩)) : FreerHom P Q where
  toFun := θ.proj
  map_sup := θ.proj_sup
  map_nu := fun X h1 h2 => (hnu X h1 h2).symm
  surjective := θ.proj_surjective

@[simp] theorem projHom_toFun (θ : SupCongruence M) (Q : Presentation C θ.Quot)
    (hnu : ∀ (X : Set C) (h1 : P.T.mem X) (h2 : Q.T.mem X),
      Q.nu ⟨X, h2⟩ = θ.proj (P.nu ⟨X, h1⟩)) :
    (P.projHom θ Q hnu).toFun = θ.proj := rfl

/-- `ker π_θ = θ`. -/
theorem projHom_ker (θ : SupCongruence M) (Q : Presentation C θ.Quot)
    (hnu : ∀ (X : Set C) (h1 : P.T.mem X) (h2 : Q.T.mem X),
      Q.nu ⟨X, h2⟩ = θ.proj (P.nu ⟨X, h1⟩)) :
    (P.projHom θ Q hnu).ker = θ :=
  SupCongruence.ext fun x y => (θ.proj_eq (a := x) (b := y))

/-- **Lem 3.24 (b)⇒(c)** · `\label{lemma:aligned}`: "take `f = π_θ`, which is surjective and,
by (b), interpretation-preserving". The hypothesis `_hT` is the clause "`T` is a set of terms
for `M/θ`" of (b); the proof does not use it, because `ν_Q = π_θ ∘ ν_M` already fixes the
interpretation of every term. -/
theorem lem_3_24_bc (θ : SupCongruence M) (Q : Presentation C θ.Quot)
    (_hT : Q.T = P.T)
    (hnu : ∀ (X : Set C) (h1 : P.T.mem X) (h2 : Q.T.mem X),
      Q.nu ⟨X, h2⟩ = θ.proj (P.nu ⟨X, h1⟩)) :
    ∃ f : FreerHom P Q, f.ker = θ :=
  ⟨P.projHom θ Q hnu, P.projHom_ker θ Q hnu⟩

/-- **Lem 3.24 (c)⇒(a)** · `\label{lemma:aligned}`: the kernel of a surjective,
interpretation-preserving homomorphism `f : M → N` onto a semilattice `N` over `C` with
terms `T` is `T`-aligned. The text transports the least upper bound along the isomorphism
`M/ker f → N` of the Homomorphism Theorem; on elements that isomorphism is `ker_proj_le`
(`[a] ≤ [b] ↔ f a ≤ f b`), and `ν_N(t)` is the least upper bound of the `ν_N(c)`,
`c ∈ C(t)`, because `T` is a set of terms for `N` (`hT`). -/
theorem lem_3_24_ca {N : Type w} [SemilatticeSup N] (Q : Presentation C N)
    (hT : P.T = Q.T) (f : FreerHom P Q) : P.Aligned f.ker := by
  intro t
  refine ⟨?_, ?_⟩
  · -- upper bound: `[ν c] ≤ [ν t]` because `f(ν c) = ν_N c ≤ ν_N t = f(ν t)`
    rintro x ⟨c, hc, rfl⟩
    show f.ker.proj (P.constM c) ≤ f.ker.proj (P.nu t)
    rw [f.ker_proj_le, f.map_const, f.map_nu_transport hT]
    exact Q.prop_2_14_1 (t.transport hT) hc
  · -- least: an upper bound `[y]` has `ν_N c ≤ f y` for all `c`, so `ν_N t ≤ f y`
    intro u hu
    obtain ⟨y, rfl⟩ := f.ker.proj_surjective u
    rw [f.ker_proj_le, f.map_nu_transport hT]
    refine (Q.isLUB_constM_image (t.transport hT)).2 ?_
    rintro z ⟨c, hc, rfl⟩
    have h1 : f.ker.proj (P.constM c) ≤ f.ker.proj y := hu ⟨c, hc, rfl⟩
    rw [f.ker_proj_le, f.map_const] at h1
    exact h1

/-- **Lem 3.24**, "`π_θ` shows that `M` is freer or as free as `M/θ`", for a `T`-aligned
`θ`. -/
theorem lem_3_24_freer (θ : SupCongruence M) (halign : P.Aligned θ) :
    FreerOrAsFree P (P.quot θ halign) :=
  ⟨P.projHom θ (P.quot θ halign) (fun _ _ _ => rfl)⟩

/-- **Lem 3.24** · `\label{lemma:aligned}`: "if `θ` is `T`-aligned, then
`M/θ ⊨ Th₀⁺(M)`", by Prop 3.6 from `lem_3_24_freer`, as in the text. -/
theorem lem_3_24_posTh (θ : SupCongruence M) (halign : P.Aligned θ) :
    P.posTh ⊆ (P.quot θ halign).posTh :=
  (freerOrAsFree_iff_posTh_subset (P := P) (Q := P.quot θ halign) rfl).mp
    (P.lem_3_24_freer θ halign)

/-- **Lem 3.24** · `\label{lemma:aligned}`, last sentence: "if every term of `T` is finite,
every congruence on `M` is `T`-aligned". `ν_M(t)` is a finite join of constants, which the
homomorphism `π_θ` preserves: if `(c ⊙ m, m) ∈ θ` for every `c ∈ C(t)`, then
`(ν_M(t) ⊙ m, m) ∈ θ` (`sup'_rel_squeeze`). -/
theorem lem_3_24_finitary (θ : SupCongruence M) (hfin : P.T.IsFinitary) :
    P.Aligned θ := by
  rw [P.aligned_iff_rel]
  intro t y hcl
  -- `C(t)` is finite and non-empty
  have hfint : t.constants.Finite := hfin t.constants t.2
  obtain ⟨c₀, hc₀⟩ := Free.constants_nonempty t
  have hne : hfint.toFinset.Nonempty := ⟨c₀, hfint.mem_toFinset.mpr hc₀⟩
  -- `ν t` = the finite join of the constant values (LUB uniqueness)
  have hlub' :
      IsLUB ((fun c => P.nu (Free.const P.T c)) '' t.constants)
        (hfint.toFinset.sup' hne (fun c => P.nu (Free.const P.T c))) := by
    constructor
    · rintro z ⟨c, hc, rfl⟩
      exact Finset.le_sup' (fun c => P.nu (Free.const P.T c)) (hfint.mem_toFinset.mpr hc)
    · intro u hu
      exact Finset.sup'_le hne (fun c => P.nu (Free.const P.T c))
        (fun c hc => hu ⟨c, hfint.mem_toFinset.mp hc, rfl⟩)
  have hνt : P.nu t = hfint.toFinset.sup' hne (fun c => P.nu (Free.const P.T c)) :=
    (P.nu_isLUB t).unique hlub'
  -- `π_θ` preserves this finite join
  have hsq :
      θ.rel (hfint.toFinset.sup' hne (fun c => P.nu (Free.const P.T c)) ⊔ y) y :=
    θ.sup'_rel_squeeze hfint.toFinset hne (fun c => P.nu (Free.const P.T c)) y
      (fun c hc => hcl c (hfint.mem_toFinset.mp hc))
  rw [hνt]; exact hsq

/-- **Lem 3.24**, (c) and the Homomorphism Theorem: for a surjective
interpretation-preserving `f : M → N`, the quotient `M/ker f` has the positive theory of
`N`. -/
theorem quot_ker_posTh {N : Type w} [SemilatticeSup N] (Q : Presentation C N)
    (hT : P.T = Q.T) (f : FreerHom P Q) :
    (P.quot f.ker (P.lem_3_24_ca Q hT f)).posTh = Q.posTh := by
  ext r
  constructor
  · rintro ⟨h1, h2, hle⟩
    have h1' : P.T.mem r.1 := h1
    have h2' : P.T.mem r.2 := h2
    have h1Q : Q.T.mem r.1 := hT ▸ h1'
    have h2Q : Q.T.mem r.2 := hT ▸ h2'
    have hle' : f.ker.proj (P.nu ⟨r.1, h1'⟩) ≤ f.ker.proj (P.nu ⟨r.2, h2'⟩) := hle
    rw [f.ker_proj_le, f.map_nu r.1 h1' h1Q, f.map_nu r.2 h2' h2Q] at hle'
    exact ⟨h1Q, h2Q, hle'⟩
  · rintro ⟨h1Q, h2Q, hle⟩
    have h1 : P.T.mem r.1 := hT ▸ h1Q
    have h2 : P.T.mem r.2 := hT ▸ h2Q
    refine ⟨h1, h2, ?_⟩
    show f.ker.proj (P.nu ⟨r.1, h1⟩) ≤ f.ker.proj (P.nu ⟨r.2, h2⟩)
    rw [f.ker_proj_le, f.map_nu r.1 h1 h1Q, f.map_nu r.2 h2 h2Q]
    exact hle

/-- **Lem 3.24**, (c) and the Homomorphism Theorem: `M/ker f` is `N`, up to an
interpretation-preserving isomorphism. -/
theorem quot_ker_interpIso {N : Type w} [SemilatticeSup N] (Q : Presentation C N)
    (hT : P.T = Q.T) (f : FreerHom P Q) :
    InterpIso (P.quot f.ker (P.lem_3_24_ca Q hT f)) Q :=
  interpIso_of_posTh_eq hT (P.quot_ker_posTh Q hT f)

/-- **Prose after Cor 3.27**: "the kernel of `ν_M : F_{C;T}(∅) → M` is a `T`-aligned
congruence on `F_{C;T}(∅)`, by Lemma 3.24". -/
theorem ker_nu_aligned : (Pfree P.T).Aligned (FreerHom.nu P).ker :=
  (Pfree P.T).lem_3_24_ca P rfl (FreerHom.nu P)

/-- **Prose after Cor 3.27**: "and `M = F_{C;T}(∅)/ker ν_M`". -/
theorem quot_ker_nu_interpIso :
    InterpIso ((Pfree P.T).quot (FreerHom.nu P).ker P.ker_nu_aligned) P :=
  (Pfree P.T).quot_ker_interpIso P rfl (FreerHom.nu P)

/-! ## Lem 3.25 — congruences whose classes have greatest elements -/

/-- **Lem 3.25 (2)** · `\label{lemma:principal_aligned}`: every congruence on `M` whose
classes have greatest elements is `T`-aligned. Proof of the text: let `π_θ(m)` be an upper
bound of the classes `π_θ(c)`, `c ∈ C(t)`, and `m̂` the greatest element of the class of `m`.
For `c ∈ C(t)`, `c ⊙ m̂ θ c ⊙ m θ m θ m̂`, so `c ⊙ m̂ ≤ m̂`, that is, `c ≤ m̂`. As `ν_M(t)` is
the join of the constants of `t`, `ν_M(t) ≤ m̂`, and `π_θ(ν_M(t)) ≤ π_θ(m̂) = π_θ(m)`.
Part (1) is `SupCongruence.lem_3_25_1` (IASSupCongruence). -/
theorem lem_3_25_2 (θ : SupCongruence M)
    (hmax : ∀ x : M, ∃ m : M, θ.rel m x ∧ ∀ z : M, θ.rel z x → z ≤ m) :
    P.Aligned θ := by
  rw [P.aligned_iff_rel]
  intro t y hcl
  obtain ⟨yhat, hyhat, hyhatMax⟩ := hmax y
  -- every constant of `t` is `≤ ŷ`
  have hc_le : ∀ c ∈ t.constants, P.nu (Free.const P.T c) ≤ yhat := by
    intro c hc
    have h1 : θ.rel (P.nu (Free.const P.T c) ⊔ yhat) y :=
      θ.rel_trans
        (θ.rel_sup_congr (θ.rel_refl (P.nu (Free.const P.T c))) hyhat)
        (hcl c hc)
    have h2 : P.nu (Free.const P.T c) ⊔ yhat ≤ yhat := hyhatMax _ h1
    exact le_trans le_sup_left h2
  -- `ν t` is the join of the constants of `t`, so `ν t ≤ ŷ`
  have ht_le : P.nu t ≤ yhat := by
    refine (P.nu_isLUB t).2 ?_
    rintro x ⟨c, hc, rfl⟩
    exact hc_le c hc
  -- hence `π_θ(ν t) ≤ π_θ(ŷ) = π_θ(y)`
  have h3 : θ.rel (P.nu t ⊔ y) (P.nu t ⊔ yhat) :=
    θ.rel_sup_congr (θ.rel_refl (P.nu t)) (θ.rel_symm hyhat)
  rw [sup_eq_right.mpr ht_le] at h3
  exact θ.rel_trans h3 hyhat

/-- **Lem 3.25** · `\label{lemma:principal_aligned}`, "Consequently": `Θ(b, a ⊙ b)` is
`T`-aligned for all `a, b ∈ M`. By (1) its classes have greatest elements, since
`b ≤ a ⊙ b`; by (2) it is `T`-aligned. -/
theorem lem_3_25 (a b : M) : P.Aligned (SupCongruence.principal b (a ⊔ b)) :=
  P.lem_3_25_2 _ (SupCongruence.lem_3_25_1_greatest le_sup_right)

section Crossing

variable {A : Set (Atom C)}

/-! ## Thm 3.26 — `ker h_R` is the least `T`-aligned congruence containing `θ_R` -/

/-- Step of the proof of Thm 3.26: if `θ` is `T`-aligned and `θ_R ⊆ θ`, then
`M/θ ⊨ R⁺`, "since `(r_R, r_L ⊙ r_R) ∈ θ` for `(r_L, r_R) ∈ R`". -/
theorem quot_models_of_thetaR_le (θ : SupCongruence M) (halign : P.Aligned θ)
    {R : Set (Duple C)} (hR : ∀ r ∈ R, IsDupleOf P.T r)
    (hle : P.crossingCongruence R ≤ θ) :
    R ⊆ (P.quot θ halign).posTh := by
  intro r hr
  have h1 := (hR r hr).1
  have h2 := (hR r hr).2
  have hrel : θ.rel (P.nu ⟨r.2, h2⟩) (P.nu ⟨r.1, h1⟩ ⊔ P.nu ⟨r.2, h2⟩) :=
    hle _ _ (P.principal_le_crossingCongruence hr h1 h2 _ _
      (SupCongruence.principal_rel _ _))
  exact ⟨h1, h2, (SupCongruence.proj_le θ).mpr (θ.rel_symm hrel)⟩

/-- **Thm 3.26**, minimality: if `θ` is a `T`-aligned congruence containing `θ_R`, then
`ker h_R ⊆ θ`. Proof of the text: by Lem 3.24, `M/θ` is a semilattice over `C` with terms
`T`, `ν_{M/θ} = π_θ ∘ ν_M` and `M/θ ⊨ Th₀⁺(M)`; moreover `M/θ ⊨ R⁺`. By Prop 3.20, `□_R M`
is freer or as free as `M/θ`, through `g` with `g ∘ h_R = π_θ`, so `ker h_R ⊆ ker π_θ = θ`.
Here the freeness of `□_R M` is used through the atomization of `M/θ` by all its
compatible atoms, in place of the map `g`: a duple positive in `□_R M` is positive in
`M/θ`, which says that the corresponding pair lies in `θ` (`quot_pair_mem_posTh`). -/
theorem thm_3_26_min (h : Atomizes P A) {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf P.T r) (θ : SupCongruence M) (halign : P.Aligned θ)
    (hle : P.crossingCongruence R ≤ θ) :
    P.kerCongruence h (P.crossSet_subset_presentation_Omega h R) ≤ θ := by
  rw [SupCongruence.le_def]
  intro x y hxy
  obtain ⟨t, rfl⟩ := P.nu_surjective x
  obtain ⟨s, rfl⟩ := P.nu_surjective y
  rw [P.kerCongruence_rel_nu_iff h
    (P.crossSet_subset_presentation_Omega h R) t s] at hxy
  obtain ⟨hts, hst⟩ := hxy
  -- the aligned quotient models Th₀⁺(M) ∪ R⁺ (Lem 3.24) …
  have hmod : _root_.posTh P.T A ∪ R ⊆ (P.quot θ halign).posTh := by
    rintro d (hdA | hdR)
    · rw [← h.posTh_eq] at hdA
      exact P.lem_3_24_posTh θ halign hdA
    · exact P.quot_models_of_thetaR_le θ halign hR hle hdR
  -- … so the crossing theory lands in the quotient theory (Prop 3.20)
  have hQeq : (P.quot θ halign).posTh =
      _root_.posTh P.T (P.quot θ halign).Omega :=
    (P.quot θ halign).atomizes_Omega.posTh_eq
  have hsub : _root_.posTh P.T (crossSet (_root_.Omega P.T A) R) ⊆
      _root_.posTh P.T (P.quot θ halign).Omega := by
    refine (prop_3_20 hR).freest ?_
    intro d hd
    rw [← hQeq]
    exact hmod hd
  have h1' := (P.quot_pair_mem_posTh θ halign t s).mp
    (by rw [hQeq]; exact hsub hts)
  have h2' := (P.quot_pair_mem_posTh θ halign s t).mp
    (by rw [hQeq]; exact hsub hst)
  exact SupCongruence.rel_of_rel_sup_both _ h1' h2'

/-- **Thm 3.26** · `\label{theorem:congruences}`, main statement: `ker h_R` is the least
`T`-aligned congruence on `M` containing `θ_R`. It contains `θ_R` (`thetaR_le_ker`), it is
`T`-aligned by Lem 3.24, since `h_R` is surjective and interpretation-preserving
(`kerCongruence_aligned`), and it is contained in every `T`-aligned congruence containing
`θ_R` (`thm_3_26_min`). The kernel is the element-wise `kerCongruence`; `thm_3_26_hR` states
the same with the kernel of `h_R`. -/
theorem thm_3_26 (h : Atomizes P A) {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    IsLeast {θ : SupCongruence M | P.Aligned θ ∧ P.crossingCongruence R ≤ θ}
      (P.kerCongruence h (P.crossSet_subset_presentation_Omega h R)) :=
  ⟨⟨P.kerCongruence_aligned h (P.crossSet_subset_presentation_Omega h R),
      P.thetaR_le_ker h hR⟩,
    fun θ hθ => P.thm_3_26_min h hR θ hθ.1 hθ.2⟩

/-- **Thm 3.26** · `\label{theorem:congruences}`, main statement with `h_R` literally:
`ker h_R` is the least `T`-aligned congruence on `M` containing `θ_R`. -/
theorem thm_3_26_hR (h : Atomizes P A) {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    IsLeast {θ : SupCongruence M | P.Aligned θ ∧ P.crossingCongruence R ≤ θ}
      (P.crossHom h hR).ker := by
  rw [P.crossHom_ker h hR]
  exact P.thm_3_26 h hR

/-- **Thm 3.26** · `\label{theorem:congruences}`, "in particular": `□_R M = M/θ_R` (that is,
`θ_R = ker h_R`) if and only if `θ_R` is `T`-aligned. If `θ_R` is `T`-aligned, then
`ker h_R ⊆ θ_R ⊆ ker h_R`; conversely, if `θ_R = ker h_R`, then `θ_R` is `T`-aligned. -/
theorem thm_3_26_iff (h : Atomizes P A) {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    P.crossingCongruence R =
        P.kerCongruence h (P.crossSet_subset_presentation_Omega h R) ↔
      P.Aligned (P.crossingCongruence R) := by
  constructor
  · intro hEq
    rw [hEq]
    exact P.kerCongruence_aligned h (P.crossSet_subset_presentation_Omega h R)
  · intro halign
    exact le_antisymm (P.thetaR_le_ker h hR)
      (P.thm_3_26_min h hR _ halign (le_refl _))

/-- **Thm 3.26**, "in particular", with `h_R` literally: `θ_R = ker h_R` if and only if
`θ_R` is `T`-aligned. -/
theorem thm_3_26_iff_hR (h : Atomizes P A) {R : Set (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    P.crossingCongruence R = (P.crossHom h hR).ker ↔
      P.Aligned (P.crossingCongruence R) := by
  rw [P.crossHom_ker h hR]
  exact P.thm_3_26_iff h hR

/-! ### Thm 3.26 (1) — crossing a duple is the quotient by `Θ(b, a ⊙ b)` -/

/-- **Thm 3.26 (1)**, alignment: `Θ(b, a ⊙ b)` is `T`-aligned, by Lem 3.25. Here
`a = ν_M(r_L)` and `b = ν_M(r_R)`. -/
theorem thm_3_26_1_aligned {r : Duple C} (hr : IsDupleOf P.T r) :
    P.Aligned (SupCongruence.principal (P.nu ⟨r.2, hr.2⟩)
      (P.nu ⟨r.1, hr.1⟩ ⊔ P.nu ⟨r.2, hr.2⟩)) :=
  P.lem_3_25 _ _

/-- **Thm 3.26 (1)** · `\label{theorem:congruences}`: `□_{a≤b} M = M/Θ(b, a ⊙ b)`, stated
as "the quotient `M/Θ(b, a ⊙ b)` is atomized by the atoms of the full crossing of `(a, b)`"
(Def 3.10, over the atomization `Ω(M)`). Proof of the text: by Lem 3.25,
`Θ(b, a ⊙ b) = θ_{{(a, b)}}` is `T`-aligned, so it is `ker h_{{(a, b)}}` by the main
statement; and `□_{a≤b} M = □_{{(a, b)}} M` by Cor 3.21 (2). -/
theorem thm_3_26_1 (h : Atomizes P A) {r : Duple C}
    (hr : IsDupleOf P.T r) :
    Atomizes
      (P.quot (SupCongruence.principal (P.nu ⟨r.2, hr.2⟩)
          (P.nu ⟨r.1, hr.1⟩ ⊔ P.nu ⟨r.2, hr.2⟩))
        (P.thm_3_26_1_aligned hr))
      (fullCross (_root_.Omega P.T A) r) := by
  have hR : ∀ q ∈ ({r} : Set (Duple C)), IsDupleOf P.T q := by
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    rw [hq]; exact hr
  -- `Θ(b, a ⊙ b) = θ_{{(a,b)}}` is `T`-aligned, hence equal to `ker h_{{(a,b)}}`
  have hker : SupCongruence.principal (P.nu ⟨r.2, hr.2⟩)
      (P.nu ⟨r.1, hr.1⟩ ⊔ P.nu ⟨r.2, hr.2⟩) =
      P.kerCongruence h (P.crossSet_subset_presentation_Omega h {r}) := by
    rw [← P.crossingCongruence_singleton hr]
    refine (P.thm_3_26_iff h hR).mpr ?_
    rw [P.crossingCongruence_singleton hr]
    exact P.thm_3_26_1_aligned hr
  -- so `M/Θ(b, a ⊙ b)` has the positive theory of `□_{{(a,b)}} M` …
  have key : ∀ (al : P.Aligned (SupCongruence.principal (P.nu ⟨r.2, hr.2⟩)
      (P.nu ⟨r.1, hr.1⟩ ⊔ P.nu ⟨r.2, hr.2⟩))),
      (P.quot (SupCongruence.principal (P.nu ⟨r.2, hr.2⟩)
          (P.nu ⟨r.1, hr.1⟩ ⊔ P.nu ⟨r.2, hr.2⟩)) al).posTh =
        _root_.posTh P.T (crossSet (_root_.Omega P.T A) {r}) := by
    rw [hker]
    intro al
    exact P.kerCongruence_quot_posTh h (P.crossSet_subset_presentation_Omega h {r})
  -- … and `□_{a≤b} M = □_{{(a,b)}} M` by Cor 3.21 (2)
  have hset : ({r} : Set (Duple C)) = {d : Duple C | d ∈ [r]} := by
    ext q
    simp only [Set.mem_singleton_iff, Set.mem_setOf_eq, List.mem_singleton]
  have hdupL : ∀ q ∈ [r], IsDupleOf P.T q := by
    intro q hq
    rw [List.mem_singleton] at hq
    rw [hq]; exact hr
  refine atomizes_iff_posTh_eq.mpr ⟨?_, ?_⟩
  · rw [key _]
    exact cor_3_21_2 hdupL hset
  · exact fullCross_spawns (Spawns.mono (subset_Omega P.T A) h.as6) hr.2

/-! ### Thm 3.26 (2) — finite sets of duples, finitely generated congruences -/

/-- **Thm 3.26 (2)**, the inductive step of the proof: if `θ'` is `T`-aligned, so is
`θ' ∨ Θ(b, a ⊙ b)`. As in the text: `N = M/θ'` is a semilattice over `C` with terms `T`
and `π_θ'` is interpretation-preserving (Lem 3.24). Let `θ''` be the principal congruence
on `N` generated by `(π_θ'(b), π_θ'(a ⊙ b))`, which is `T`-aligned by Lem 3.25. The kernel
of `π_θ'' ∘ π_θ'` is the preimage of `θ''` under `π_θ'`, which is `θ' ∨ Θ(b, a ⊙ b)` by
the Correspondence Theorem (`SupCongruence.comap_principal_proj`). As `π_θ'' ∘ π_θ'` is
surjective and interpretation-preserving, this kernel is `T`-aligned by Lem 3.24. -/
theorem aligned_join_principal (θ' : SupCongruence M) (halign : P.Aligned θ') (a b : M) :
    P.Aligned (SupCongruence.join θ' (SupCongruence.principal b (a ⊔ b))) := by
  -- `θ''`, the principal congruence of `N = M/θ'`, is `T`-aligned (Lem 3.25 in `N`)
  have h'' : (P.quot θ' halign).Aligned
      (SupCongruence.principal (θ'.proj b) (θ'.proj a ⊔ θ'.proj b)) :=
    (P.quot θ' halign).lem_3_25 (θ'.proj a) (θ'.proj b)
  -- `π_θ'' ∘ π_θ' : M → N/θ''` is surjective and interpretation-preserving
  let f : FreerHom P ((P.quot θ' halign).quot _ h'') :=
    { toFun := fun x =>
        (SupCongruence.principal (θ'.proj b) (θ'.proj a ⊔ θ'.proj b)).proj (θ'.proj x)
      map_sup := fun _ _ => rfl
      map_nu := fun _ _ _ => rfl
      surjective := (SupCongruence.proj_surjective _).comp θ'.proj_surjective }
  -- its kernel is the preimage of `θ''`, that is, `θ' ∨ Θ(b, a ⊙ b)`
  have hker : f.ker = SupCongruence.join θ' (SupCongruence.principal b (a ⊔ b)) := by
    rw [← θ'.comap_principal_proj b (a ⊔ b)]
    exact SupCongruence.ext fun x y => SupCongruence.proj_eq _
  rw [← hker]
  exact P.lem_3_24_ca ((P.quot θ' halign).quot _ h'') rfl f

/-- **Thm 3.26 (2)**, alignment: for a finite set `R` of duples of `M`, `θ_R` is
`T`-aligned. Induction on `R`, as in the text: `θ_∅` is the equality relation, and
`θ_{R' ∪ {r}} = θ_{R'} ∨ Θ(r_R, r_L ⊙ r_R)` is `T`-aligned when `θ_{R'}` is
(`aligned_join_principal`). -/
theorem thm_3_26_2_aligned {R : Set (Duple C)} (hfin : R.Finite)
    (hR : ∀ r ∈ R, IsDupleOf P.T r) : P.Aligned (P.crossingCongruence R) := by
  induction R, hfin using Set.Finite.induction_on with
  | empty =>
    -- the classes of the equality relation are singletons
    refine P.lem_3_25_2 _ (fun x => ⟨x, SupCongruence.rel_refl _ x, fun z hz => ?_⟩)
    have hle : P.crossingCongruence (∅ : Set (Duple C)) ≤ SupCongruence.diag M := by
      refine SupCongruence.sSup_le ?_
      rintro σ ⟨r, hr, -⟩
      exact absurd hr (Set.notMem_empty r)
    exact le_of_eq (hle z x hz)
  | @insert r R' _ _ ih =>
    rw [P.crossingCongruence_insert R' (hR r (Set.mem_insert r R'))]
    exact P.aligned_join_principal _
      (ih (fun q hq => hR q (Set.mem_insert_of_mem r hq))) _ _

/-- **Thm 3.26 (2)** · `\label{theorem:congruences}`: if `R` is finite, `□_R M = M/θ_R`,
that is, `θ_R = ker h_R`: `θ_R` is `T`-aligned (`thm_3_26_2_aligned`), so the main
statement applies (`thm_3_26_iff`). -/
theorem thm_3_26_2 (h : Atomizes P A) {R : Set (Duple C)} (hfin : R.Finite)
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    P.crossingCongruence R =
      P.kerCongruence h (P.crossSet_subset_presentation_Omega h R) :=
  (P.thm_3_26_iff h hR).mpr (P.thm_3_26_2_aligned hfin hR)

/-- **Thm 3.26 (2)** with `h_R` literally: for a finite `R`, `θ_R = ker h_R`. -/
theorem thm_3_26_2_hR (h : Atomizes P A) {R : Set (Duple C)} (hfin : R.Finite)
    (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    P.crossingCongruence R = (P.crossHom h hR).ker := by
  rw [P.crossHom_ker h hR]
  exact P.thm_3_26_2 h hfin hR

/-- **Thm 3.26 (2)**, in the form "the quotient `M/θ_R` is atomized by the atoms of
`□_R M`" (Def 3.17), for a finite `R`. -/
theorem thm_3_26_2_atomizes [Nonempty C] (h : Atomizes P A)
    {R : Set (Duple C)} (hfin : R.Finite) (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    Atomizes
      (P.quot (P.crossingCongruence R) (P.thm_3_26_2_aligned hfin hR))
      (crossSet (_root_.Omega P.T A) R) := by
  have key : ∀ (al : P.Aligned (P.crossingCongruence R)),
      Atomizes (P.quot (P.crossingCongruence R) al)
        (crossSet (_root_.Omega P.T A) R) := by
    rw [P.thm_3_26_2 h hfin hR]
    intro al
    exact P.kerCongruence_quot_atomizes h
      (P.crossSet_subset_presentation_Omega h R)
      (crossSet_spawns fun r hr => (hR r hr).2)
  exact key _

/-- The duples `(t_i, s_i)`, `(s_i, t_i)` of a set of pairs of terms. -/
def pairDuples (S : Set (Free P.T × Free P.T)) : Set (Duple C) :=
  {r | ∃ p ∈ S, r = ((p.1 : Set C), (p.2 : Set C)) ∨ r = ((p.2 : Set C), (p.1 : Set C))}

/-- A **finitely generated congruence**: the join of the principal congruences
`Θ(ν_M(t_i), ν_M(s_i))` over a set `S` of pairs of terms, finite in Thm 3.26 (2). -/
def fgCongruence (S : Set (Free P.T × Free P.T)) : SupCongruence M :=
  SupCongruence.sSup {θ | ∃ p ∈ S, θ = SupCongruence.principal (P.nu p.1) (P.nu p.2)}

theorem pairDuples_isDupleOf (S : Set (Free P.T × Free P.T)) :
    ∀ r ∈ P.pairDuples S, IsDupleOf P.T r := by
  rintro r ⟨p, _, rfl | rfl⟩
  · exact ⟨p.1.2, p.2.2⟩
  · exact ⟨p.2.2, p.1.2⟩

theorem pairDuples_finite {S : Set (Free P.T × Free P.T)} (hS : S.Finite) :
    (P.pairDuples S).Finite := by
  refine Set.Finite.subset
    ((hS.image fun p => ((p.1 : Set C), (p.2 : Set C))).union
      (hS.image fun p => ((p.2 : Set C), (p.1 : Set C)))) ?_
  rintro r ⟨p, hp, hrp | hrp⟩
  · exact Or.inl ⟨p, hp, hrp.symm⟩
  · exact Or.inr ⟨p, hp, hrp.symm⟩

/-- "Since `x θ y` if and only if `x θ x ⊙ y θ y`, we have
`Θ(x, y) = Θ(y, x ⊙ y) ∨ Θ(x, x ⊙ y)`, so every finitely generated congruence is `θ_R` for
a finite `R`": here `R = {(t_i, s_i), (s_i, t_i)}`. -/
theorem crossingCongruence_pairDuples (S : Set (Free P.T × Free P.T)) :
    P.crossingCongruence (P.pairDuples S) = P.fgCongruence S := by
  apply le_antisymm
  · -- each generator of θ_R is a join component of some Θ(ν p.1, ν p.2)
    refine SupCongruence.sSup_le ?_
    rintro σ ⟨r, ⟨p, hp, hrp⟩, h1, h2, rfl⟩
    have hgen : SupCongruence.principal (P.nu p.1) (P.nu p.2) ≤ P.fgCongruence S :=
      SupCongruence.le_sSup ⟨p, hp, rfl⟩
    rcases hrp with rfl | rfl
    · -- r = (↑p.1, ↑p.2): the LEFT component Θ(b, a⊔b)
      refine le_trans ?_ hgen
      show SupCongruence.principal (P.nu p.2) (P.nu p.1 ⊔ P.nu p.2) ≤ _
      rw [← SupCongruence.principal_join_eq (P.nu p.1) (P.nu p.2)]
      exact SupCongruence.left_le_join _ _
    · -- r = (↑p.2, ↑p.1): the RIGHT component Θ(a, a⊔b), after `sup_comm`
      refine le_trans ?_ hgen
      show SupCongruence.principal (P.nu p.1) (P.nu p.2 ⊔ P.nu p.1) ≤ _
      rw [sup_comm (P.nu p.2) (P.nu p.1),
        ← SupCongruence.principal_join_eq (P.nu p.1) (P.nu p.2)]
      exact SupCongruence.right_le_join _ _
  · -- each Θ(ν p.1, ν p.2) = Θ(b, a⊔b) ∨ Θ(a, a⊔b) is below θ_R (both are generators)
    refine SupCongruence.sSup_le ?_
    rintro σ ⟨p, hp, rfl⟩
    have hmem1 : ((p.1 : Set C), (p.2 : Set C)) ∈ P.pairDuples S :=
      ⟨p, hp, Or.inl rfl⟩
    have hmem2 : ((p.2 : Set C), (p.1 : Set C)) ∈ P.pairDuples S :=
      ⟨p, hp, Or.inr rfl⟩
    rw [← SupCongruence.principal_join_eq (P.nu p.1) (P.nu p.2)]
    refine SupCongruence.join_le ?_ ?_
    · exact P.principal_le_crossingCongruence hmem1 p.1.2 p.2.2
    · rw [SupCongruence.principal_le_iff, sup_comm (P.nu p.1) (P.nu p.2)]
      exact P.principal_le_crossingCongruence hmem2 p.2.2 p.1.2 _ _
        (SupCongruence.principal_rel _ _)

/-- **Thm 3.26 (2)** · `\label{theorem:congruences}`, second sentence: every finitely
generated congruence on `M` is `T`-aligned. Such a congruence is `θ_R` for the finite set
`R = {(t_i, s_i), (s_i, t_i)}` (`crossingCongruence_pairDuples`), and `θ_R` is `T`-aligned
(`thm_3_26_2_aligned`). -/
theorem thm_3_26_2_fg (S : Set (Free P.T × Free P.T)) (hS : S.Finite) :
    P.Aligned (P.fgCongruence S) := by
  rw [← P.crossingCongruence_pairDuples S]
  exact P.thm_3_26_2_aligned (P.pairDuples_finite hS)
    (P.pairDuples_isDupleOf S)

/-! ### Thm 3.26 (3) — the quotient by `Θ(a, b)` is two crossings -/

/-- **Thm 3.26 (3)**, alignment: `Θ(a, b) = θ_R` for `R = {(b, a), (a, b)}`
(`crossingCongruence_pair_swap`), which is `T`-aligned by (2). Here `a = ν_M(r_L)` and
`b = ν_M(r_R)`. -/
theorem thm_3_26_3_aligned {r : Duple C} (hr : IsDupleOf P.T r) :
    P.Aligned (SupCongruence.principal (P.nu ⟨r.1, hr.1⟩)
      (P.nu ⟨r.2, hr.2⟩)) := by
  rw [← P.crossingCongruence_pair_swap hr]
  refine P.thm_3_26_2_aligned
    ((Set.finite_singleton ((r.2, r.1) : Duple C)).insert r) ?_
  rintro q (rfl | hq)
  · exact hr
  · rw [Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨hr.2, hr.1⟩

/-- **Thm 3.26 (3)**, with the crossing of the set `{(a, b), (b, a)}` (Def 3.17): the
quotient `M/Θ(a, b)` is atomized by the atoms of `□_R M`, by (2). -/
theorem thm_3_26_3_crossSet [Nonempty C] (h : Atomizes P A) {r : Duple C}
    (hr : IsDupleOf P.T r) :
    Atomizes
      (P.quot (SupCongruence.principal (P.nu ⟨r.1, hr.1⟩)
          (P.nu ⟨r.2, hr.2⟩))
        (P.thm_3_26_3_aligned hr))
      (crossSet (_root_.Omega P.T A) {r, (r.2, r.1)}) := by
  have hRp : ∀ q ∈ ({r, (r.2, r.1)} : Set (Duple C)), IsDupleOf P.T q := by
    rintro q (rfl | hq)
    · exact hr
    · rw [Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨hr.2, hr.1⟩
  have hfinp : ({r, (r.2, r.1)} : Set (Duple C)).Finite :=
    (Set.finite_singleton ((r.2, r.1) : Duple C)).insert r
  -- rewrite Θ(a,b) = θ_{r,rswap} = ker
  have key : ∀ (al : P.Aligned (SupCongruence.principal (P.nu ⟨r.1, hr.1⟩)
      (P.nu ⟨r.2, hr.2⟩))),
      Atomizes (P.quot (SupCongruence.principal (P.nu ⟨r.1, hr.1⟩)
          (P.nu ⟨r.2, hr.2⟩)) al)
        (crossSet (_root_.Omega P.T A) {r, (r.2, r.1)}) := by
    rw [← P.crossingCongruence_pair_swap hr, P.thm_3_26_2 h hfinp hRp]
    intro al
    exact P.kerCongruence_quot_atomizes h
      (P.crossSet_subset_presentation_Omega h {r, (r.2, r.1)})
      (crossSet_spawns fun q hq => (hRp q hq).2)
  exact key _

/-- **Thm 3.26 (3)** · `\label{theorem:congruences}`: `M/Θ(a, b) = □_{a≤b}□_{b≤a} M`,
stated as "the quotient `M/Θ(a, b)` is atomized by the atoms of `□_{a≤b}□_{b≤a} M`"
(Def 3.16: the list `[(b, a), (a, b)]`, crossed from left to right, over the atomization
`Ω(M)`). Proof of the text: `Θ(a, b) = θ_R` for `R = {(b, a), (a, b)}`, and
`□_R M = □_{a≤b}□_{b≤a} M` by Def 3.16 and Cor 3.21 (2); apply (2). -/
theorem thm_3_26_3 [Nonempty C] (h : Atomizes P A) {r : Duple C}
    (hr : IsDupleOf P.T r) :
    Atomizes
      (P.quot (SupCongruence.principal (P.nu ⟨r.1, hr.1⟩)
          (P.nu ⟨r.2, hr.2⟩))
        (P.thm_3_26_3_aligned hr))
      (crossList (_root_.Omega P.T A) [(r.2, r.1), r]) := by
  have hdupL : ∀ q ∈ [((r.2, r.1) : Duple C), r], IsDupleOf P.T q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hr.2, hr.1⟩
    · rw [List.mem_singleton] at hq'
      exact hq' ▸ hr
  have hset : ({r, (r.2, r.1)} : Set (Duple C)) =
      {d : Duple C | d ∈ [((r.2, r.1) : Duple C), r]} := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
    rw [List.mem_cons, List.mem_singleton]
    exact or_comm
  -- `□_R M = □_{a≤b}□_{b≤a} M` by Def 3.16 and Cor 3.21 (2): the two sets of atoms have
  -- the same positive theory, and both satisfy (AS6)
  have hbase := P.thm_3_26_3_crossSet h hr
  refine atomizes_iff_posTh_eq.mpr ⟨?_, ?_⟩
  · rw [(atomizes_iff_posTh_eq.mp hbase).1, hset]
    simp only [Presentation.quot_T]
    exact cor_3_21_2 hdupL rfl
  · -- (AS6) for `□_{a≤b}□_{b≤a} M`
    exact fullCross_spawns
      (fullCross_spawns (Spawns.mono (subset_Omega P.T A) h.as6) hr.1)
      hr.2

/-! ## Cor 3.27 — alignment of `θ_R` is decided by the finite subsets of `R` -/

/-- "`θ_R` is the union of the directed family of the congruences `θ_{R₀}`, `R₀ ⊆ R`
finite" (proof of Cor 3.27): the union is a congruence containing every generator of
`θ_R`. -/
theorem crossingCongruence_rel_iff_exists_finite {R : Set (Duple C)} {x y : M} :
    (P.crossingCongruence R).rel x y ↔
      ∃ R₀ : Set (Duple C), R₀ ⊆ R ∧ R₀.Finite ∧ (P.crossingCongruence R₀).rel x y := by
  constructor
  · intro hxy
    let D : SupCongruence M :=
      { r := fun a b => ∃ R₀ : Set (Duple C), R₀ ⊆ R ∧ R₀.Finite ∧
          (P.crossingCongruence R₀).rel a b
        iseqv :=
          { refl := fun a => ⟨∅, Set.empty_subset R, Set.finite_empty,
              (P.crossingCongruence ∅).rel_refl a⟩
            symm := by
              rintro a b ⟨R₀, h₀, hf, hab⟩
              exact ⟨R₀, h₀, hf, (P.crossingCongruence R₀).rel_symm hab⟩
            trans := by
              rintro a b c ⟨R₁, h₁, hf₁, hab⟩ ⟨R₂, h₂, hf₂, hbc⟩
              exact ⟨R₁ ∪ R₂, Set.union_subset h₁ h₂, hf₁.union hf₂,
                (P.crossingCongruence (R₁ ∪ R₂)).rel_trans
                  (P.crossingCongruence_mono Set.subset_union_left _ _ hab)
                  (P.crossingCongruence_mono Set.subset_union_right _ _ hbc)⟩ }
        sup_congr := by
          rintro a b c d ⟨R₁, h₁, hf₁, hab⟩ ⟨R₂, h₂, hf₂, hcd⟩
          exact ⟨R₁ ∪ R₂, Set.union_subset h₁ h₂, hf₁.union hf₂,
            (P.crossingCongruence (R₁ ∪ R₂)).rel_sup_congr
              (P.crossingCongruence_mono Set.subset_union_left _ _ hab)
              (P.crossingCongruence_mono Set.subset_union_right _ _ hcd)⟩ }
    have hle : P.crossingCongruence R ≤ D := by
      refine SupCongruence.sSup_le ?_
      rintro σ ⟨r, hr, h1, h2, rfl⟩
      rw [SupCongruence.principal_le_iff]
      exact ⟨{r}, Set.singleton_subset_iff.mpr hr, Set.finite_singleton r,
        P.principal_le_crossingCongruence (Set.mem_singleton r) h1 h2 _ _
          (SupCongruence.principal_rel _ _)⟩
    exact hle x y hxy
  · rintro ⟨R₀, h₀, -, hxy⟩
    exact P.crossingCongruence_mono h₀ x y hxy

/-- **Cor 3.27**, "if": assume that whenever `t ∈ T` and `m ∈ M` satisfy
`(c ⊙ m, m) ∈ θ_R` for every `c ∈ C(t)`, there is a finite `R₀ ⊆ R` with
`(c ⊙ m, m) ∈ θ_{R₀}` for every `c ∈ C(t)`. Then `θ_R` is `T`-aligned. Proof of the text:
let `π_{θ_R}(m)` be an upper bound of the classes `π_{θ_R}(c)`, `c ∈ C(t)`, and take `R₀`
as in the condition. By Thm 3.26 (2), `θ_{R₀}` is `T`-aligned, so
`(ν_M(t) ⊙ m, m) ∈ θ_{R₀} ⊆ θ_R`. -/
theorem cor_3_27_mpr {R : Set (Duple C)} (hR : ∀ r ∈ R, IsDupleOf P.T r)
    (hcert : ∀ (t : Free P.T) (m : M),
      (∀ c ∈ t.constants,
          (P.crossingCongruence R).rel (P.nu (Free.const P.T c) ⊔ m) m) →
        ∃ R₀ : Set (Duple C), R₀ ⊆ R ∧ R₀.Finite ∧
          ∀ c ∈ t.constants,
            (P.crossingCongruence R₀).rel (P.nu (Free.const P.T c) ⊔ m) m) :
    P.Aligned (P.crossingCongruence R) := by
  rw [P.aligned_iff_rel]
  intro t m hm
  obtain ⟨R₀, hR₀R, hR₀fin, hR₀cl⟩ := hcert t m hm
  have halign₀ : P.Aligned (P.crossingCongruence R₀) :=
    P.thm_3_26_2_aligned hR₀fin (fun r hr => hR r (hR₀R hr))
  exact P.crossingCongruence_mono hR₀R _ _
    ((P.aligned_iff_rel _).mp halign₀ t m hR₀cl)

/-- **Cor 3.27**, "only if": let `θ_R` be `T`-aligned and let `t ∈ T`, `m ∈ M` satisfy
`(c ⊙ m, m) ∈ θ_R` for every `c ∈ C(t)`. Then `(ν_M(t) ⊙ m, m) ∈ θ_R`, and this pair lies
in some `θ_{R₀}`, `R₀ ⊆ R` finite. For `c ∈ C(t)`,
`c ⊙ m = (c ⊙ m) ⊙ m θ_{R₀} (c ⊙ m) ⊙ ν_M(t) ⊙ m = ν_M(t) ⊙ m θ_{R₀} m`. -/
theorem cor_3_27_mp {R : Set (Duple C)} (halign : P.Aligned (P.crossingCongruence R))
    (t : Free P.T) (m : M)
    (hm : ∀ c ∈ t.constants,
      (P.crossingCongruence R).rel (P.nu (Free.const P.T c) ⊔ m) m) :
    ∃ R₀ : Set (Duple C), R₀ ⊆ R ∧ R₀.Finite ∧
      ∀ c ∈ t.constants,
        (P.crossingCongruence R₀).rel (P.nu (Free.const P.T c) ⊔ m) m := by
  have h1 : (P.crossingCongruence R).rel (P.nu t ⊔ m) m :=
    (P.aligned_iff_rel _).mp halign t m hm
  obtain ⟨R₀, h₀, hf, h2⟩ := P.crossingCongruence_rel_iff_exists_finite.mp h1
  refine ⟨R₀, h₀, hf, fun c hc => ?_⟩
  have hc_le : P.nu (Free.const P.T c) ≤ P.nu t := P.prop_2_14_1 t hc
  have h3 : (P.crossingCongruence R₀).rel ((P.nu (Free.const P.T c) ⊔ m) ⊔ m)
      ((P.nu (Free.const P.T c) ⊔ m) ⊔ (P.nu t ⊔ m)) :=
    (P.crossingCongruence R₀).rel_sup_congr ((P.crossingCongruence R₀).rel_refl _)
      ((P.crossingCongruence R₀).rel_symm h2)
  have e1 : (P.nu (Free.const P.T c) ⊔ m) ⊔ m = P.nu (Free.const P.T c) ⊔ m := by
    rw [sup_assoc, sup_idem]
  have e2 : (P.nu (Free.const P.T c) ⊔ m) ⊔ (P.nu t ⊔ m) = P.nu t ⊔ m := by
    rw [sup_sup_sup_comm, sup_idem, sup_eq_right.mpr hc_le]
  rw [e1, e2] at h3
  exact (P.crossingCongruence R₀).rel_trans h3 h2

/-- **Cor 3.27** · `\label{corollary:compactness}`: let `R` be a set of duples of `M`.
Then `θ_R` is `T`-aligned, that is, `□_R M = M/θ_R` (`thm_3_26_iff`), if and only if,
whenever `t ∈ T` and `m ∈ M` satisfy `(c ⊙ m, m) ∈ θ_R` for every `c ∈ C(t)`, there is a
finite `R₀ ⊆ R` with `(c ⊙ m, m) ∈ θ_{R₀}` for every `c ∈ C(t)`. -/
theorem cor_3_27 {R : Set (Duple C)} (hR : ∀ r ∈ R, IsDupleOf P.T r) :
    P.Aligned (P.crossingCongruence R) ↔
      ∀ (t : Free P.T) (m : M),
        (∀ c ∈ t.constants,
            (P.crossingCongruence R).rel (P.nu (Free.const P.T c) ⊔ m) m) →
          ∃ R₀ : Set (Duple C), R₀ ⊆ R ∧ R₀.Finite ∧
            ∀ c ∈ t.constants,
              (P.crossingCongruence R₀).rel (P.nu (Free.const P.T c) ⊔ m) m :=
  ⟨fun halign t m hm => P.cor_3_27_mp halign t m hm, P.cor_3_27_mpr hR⟩

end Crossing

end Presentation
