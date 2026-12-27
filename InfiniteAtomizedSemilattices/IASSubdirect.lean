/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASSubdirect.lean — atomized semilattices as subdirect products of two-element semilattices
(paper §2, Theorem 2.22).

Formalizes Thm 2.22 (`theorem:subdirect`): "Let `M` be a semilattice over `C` with terms `T`,
and assume that `M` has at least two elements. For an atom `φ ≠ ⊖_C` over `C`, let `M_φ` be
the semilattice spawned by `{φ, ⊖_C}` with terms `T` through Proposition 2.21. In particular,
`M_φ` has two elements `0 < 1`, with `φ < 1` and `φ ≮ 0`. (1) If `A` atomizes `M` and
`A′ = A ∖ {⊖_C}`, then `A′ ≠ ∅`. For `φ ∈ A′` the map `χ_φ : M → M_φ`, `χ_φ(x) = 1` if
`φ < x` and `χ_φ(x) = 0` otherwise, is an interpretation-preserving homomorphism and
`x ↦ (χ_φ(x))_{φ∈A′}` is an isomorphism of `M` onto a subdirect product of `(M_φ)_{φ∈A′}`.
(2) Conversely, let `(M_i)_{i∈I}` be two-element semilattices `{0 < 1}` over `C` and
`π_i : M → M_i` interpretation-preserving homomorphisms such that `x ↦ (π_i(x))_{i∈I}` is
injective. Set `U_i = {c ∈ C : ν_{M_i}(c) = 1}` and `φ_i :< U_i`. Then `φ_i ≠ ⊖_C`, the set
`{φ_i : i ∈ I} ∪ {⊖_C}` atomizes `M`, with `φ_i < x` if and only if `π_i(x) = 1`, and
`M_i = M_{φ_i}`, `π_i = χ_{φ_i}`." And the prose after it: the two constructions are mutually
inverse up to `⊖_C` and up to repeated factors.

Design choices:
* The two-element semilattice `{0 < 1}` is `Bool` (`false < true`, `⊔ = ||`). The factor
  `M_φ` is `Subdirect.factor T φ hne : Presentation C Bool`, with `ν_φ(t) = 1 ⟺ φ < t`. It
  has two elements exactly when `φ ≠ ⊖_C` (`hne : ∃ c, c ∉ Uᶜ(φ)`).
  `Subdirect.factor_interpIso_spawned` identifies it with the paper's `M_φ`, spawned by
  `{φ, ⊖_C}` (Prop 2.21).
* `χ_φ` is `Subdirect.chi P φ : M → Bool`, an `InterpHom` for every compatible `φ`
  (`Subdirect.chiHom`); the product map is `Subdirect.prodMap P A : M → (A ∖ {⊖_C}) → Bool`,
  into the product semilattice with the componentwise join.
* "An isomorphism onto a subdirect product" is `Subdirect.IsSubdirectEmbedding prodMap`: a
  homomorphism, injective, with every projection surjective, as the paper's proof verifies.
* The hypothesis "`M` has at least two elements" is used for `A′ ≠ ∅`
  (`thm_2_22_1_nonempty`); the other claims of (1) hold without it (`thm_2_22_1`).
* In (2) the factors are `Q : I → Presentation C Bool` with `(Q i).T = T`, the maps
  `π i : InterpHom P (Q i)`, and the product map is injective. `Subdirect.U Q i` and
  `Subdirect.atomOf Q i` are `U_i` and `φ_i`; the key fact is `bool_isLUB_eq_true_iff` (a
  join in `{0 < 1}` is `1` if and only if some member is).
* Prose after Thm 2.22: applying (2) to the factors of (1) returns `A′` atom by atom
  (`thm_2_22_roundtrip`); applying (1) to the atomization of (2) returns the factors, with
  `π_i = χ_{φ_i}` (the last two clauses of `thm_2_22_2`).

Choice: `factorNu` and `chi` decide a proposition classically (`open Classical in`, scoped to
the declaration), the paper's "1 if `φ < x`, 0 otherwise". Nothing is chosen.
-/
module

public import InfiniteAtomizedSemilattices.IASSpawned

/-!
# IASLean §2 — Theorem 2.22: subdirect representation

* `bool_eq_of_iff`, `bool_eq_sup_of_iff`, `bool_le_iff_imp` — three facts about `{0 < 1}`.
* `Atom.exists_notMem_Uc_of_ne_zero` — `φ ≠ ⊖_C` if and only if some constant is outside
  `Uᶜ(φ)`.
* `Subdirect.factorNu`, `Subdirect.factor` — `M_φ` as `Presentation C Bool`.
* `Subdirect.atomizes_factor`, `Subdirect.factor_interpIso_spawned` — `{φ, ⊖_C}` atomizes it;
  it is the paper's `M_φ` up to an interpretation-preserving isomorphism.
* `Subdirect.chi`, `Subdirect.chiHom` — `χ_φ`, interpretation-preserving.
* `Subdirect.prodMap`, `Subdirect.IsSubdirectEmbedding`, `thm_2_22_1_nonempty`,
  `thm_2_22_1` — Thm 2.22 (1).
* `bool_isLUB_eq_true_iff`, `Subdirect.U`, `Subdirect.atomOf`, `thm_2_22_2` (with
  `thm_2_22_2_atomizes`, `thm_2_22_2_lo_iff`, `thm_2_22_2_iso`, `thm_2_22_2_pi_eq_chi`) —
  Thm 2.22 (2).
* `thm_2_22_roundtrip` — `U_{χ_φ} = Uᶜ(φ)` (prose after Thm 2.22).
-/

@[expose] public section

universe u v w

variable {C : Type u} {M : Type v} [SemilatticeSup M]

/-! ## Three facts about `{0 < 1} = Bool` -/

/-- Two Booleans are equal iff they are `true` together. -/
theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  revert h
  cases a <;> cases b <;> decide

/-- `a = b ⊔ c` in `Bool` iff `a` is `true` exactly when `b` or `c` is. -/
theorem bool_eq_sup_of_iff {a b c : Bool} (h : a = true ↔ b = true ∨ c = true) :
    a = b ⊔ c := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

/-- The order of `{0 < 1}`: `a ≤ b` iff `a = 1 → b = 1`. -/
theorem bool_le_iff_imp (a b : Bool) : a ≤ b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-- `true ≤ b` forces `b = true`. -/
theorem bool_eq_true_of_true_le {b : Bool} (h : true ≤ b) : b = true := by
  revert h
  cases b <;> decide

/-- A join in `{0 < 1}` is `1` if and only if some member is `1`. In the proof of
Thm 2.22 (2): "`ν_{M_i}(t) = 1` if and only if `C(t) ∩ U_i ≠ ∅`". -/
theorem bool_isLUB_eq_true_iff {α : Type*} {S : Set α} {f : α → Bool} {b : Bool}
    (h : IsLUB (f '' S) b) : b = true ↔ ∃ c ∈ S, f c = true := by
  constructor
  · intro hb
    by_contra hex
    have hub : false ∈ upperBounds (f '' S) := by
      rintro x ⟨c, hc, rfl⟩
      have hfc : f c = false := by
        cases hfc' : f c with
        | true => exact absurd ⟨c, hc, hfc'⟩ hex
        | false => rfl
      exact le_of_eq hfc
    have h2 : b ≤ false := h.2 hub
    rw [hb] at h2
    exact absurd h2 (by decide)
  · rintro ⟨c, hc, hfc⟩
    exact bool_eq_true_of_true_le (h.1 ⟨c, hc, hfc⟩)

/-! ## Atoms other than `⊖_C` miss some constant -/

/-- `φ ≠ ⊖_C` means that some constant is outside `Uᶜ(φ)`. -/
theorem Atom.exists_notMem_Uc_of_ne_zero [Nonempty C] {φ : Atom C}
    (h : φ ≠ Atom.zero C) : ∃ c : C, c ∉ φ.Uc := by
  by_contra hall
  apply h
  apply Atom.ext
  rw [Atom.zero_Uc]
  exact Set.eq_univ_of_forall (fun c => by
    by_contra hc
    exact hall ⟨c, hc⟩)

namespace Subdirect

/-! ## The factor `M_φ = {0 < 1}` -/

variable (T : TermSet C) (φ : Atom C)

open Classical in
/-- `ν_φ : F_{C;T}(∅) → {0 < 1}`: `ν_φ(t) = 1` iff `φ < t`. The decision is
classical, scoped to the declaration. -/
noncomputable def factorNu (t : Free T) : Bool :=
  if φ.loSet t.constants then true else false

theorem factorNu_eq_true_iff (t : Free T) :
    factorNu T φ t = true ↔ φ.loSet t.constants := by
  by_cases hl : φ.loSet t.constants
  · have h1 : factorNu T φ t = true := by unfold factorNu; exact ite_eq_left hl
    exact ⟨fun _ => hl, fun _ => h1⟩
  · have h1 : factorNu T φ t = false := by unfold factorNu; exact ite_eq_right hl
    exact ⟨fun h => absurd (h1.symm.trans h) Bool.false_ne_true, fun h => absurd h hl⟩

theorem factorNu_eq_false_of_not (t : Free T) (hl : ¬ φ.loSet t.constants) :
    factorNu T φ t = false := by
  unfold factorNu; exact ite_eq_right hl

theorem factorNu_const_eq_true_iff (c : C) :
    factorNu T φ (Free.const T c) = true ↔ c ∈ φ.Uc := by
  rw [factorNu_eq_true_iff, Free.constants_const, Atom.loSet_singleton]

/-- **Thm 2.22**: `M_φ` as a two-element semilattice over `C` with terms `T`:
`Presentation C Bool` with `ν_φ(t) = 1 ⟺ φ < t` (proof of Thm 2.22: "`ν_{M_φ}(t) = 1` if and
only if `C(t) ∩ Uᶜ(φ) ≠ ∅`"). It needs a constant outside `Uᶜ(φ)`, that is, `φ ≠ ⊖_C`, for
`0` to be a value; `1` is the value of any constant of `Uᶜ(φ)`. -/
noncomputable def factor (hne : ∃ c : C, c ∉ φ.Uc) : Presentation C Bool where
  T := T
  nu := factorNu T φ
  nu_isLUB t := by
    by_cases hl : φ.loSet t.constants
    · have hnt : factorNu T φ t = true := (factorNu_eq_true_iff T φ t).mpr hl
      rw [hnt]
      constructor
      · intro x _
        cases x <;> decide
      · intro ub hub
        obtain ⟨c, hc, hcU⟩ := hl
        have h1 : factorNu T φ (Free.const T c) = true :=
          (factorNu_const_eq_true_iff T φ c).mpr hcU
        exact hub ⟨c, hc, h1⟩
    · have hnt : factorNu T φ t = false := factorNu_eq_false_of_not T φ t hl
      rw [hnt]
      constructor
      · intro x hx
        obtain ⟨c, hc, rfl⟩ := hx
        have hcU : c ∉ φ.Uc := fun hcU => hl ⟨c, hc, hcU⟩
        have h1 : factorNu T φ (Free.const T c) = false :=
          factorNu_eq_false_of_not T φ _ (fun hl' =>
            hcU ((factorNu_const_eq_true_iff T φ c).mp
              ((factorNu_eq_true_iff T φ _).mpr hl')))
        exact le_of_eq h1
      · intro ub _
        cases ub <;> decide
  nu_surjective := by
    intro b
    cases b with
    | false =>
        obtain ⟨c, hc⟩ := hne
        exact ⟨Free.const T c, factorNu_eq_false_of_not T φ _ (fun hl =>
          hc ((factorNu_const_eq_true_iff T φ c).mp
            ((factorNu_eq_true_iff T φ _).mpr hl)))⟩
    | true =>
        obtain ⟨c, hc⟩ := φ.Uc_nonempty
        exact ⟨Free.const T c, (factorNu_const_eq_true_iff T φ c).mpr hc⟩

@[simp] theorem factor_T (hne : ∃ c : C, c ∉ φ.Uc) : (factor T φ hne).T = T := rfl

@[simp] theorem factor_nu (hne : ∃ c : C, c ∉ φ.Uc) (t : Free T) :
    (factor T φ hne).nu t = factorNu T φ t := rfl

/-- `{φ, ⊖_C}` atomizes `M_φ`: its order is `ν_φ(t) = 1 → ν_φ(s) = 1`, that is,
`φ < t → φ < s`, the order induced by `{φ, ⊖_C}`. -/
theorem atomizes_factor [Nonempty C] (hne : ∃ c : C, c ∉ φ.Uc) :
    Atomizes (factor T φ hne) (insert (Atom.zero C) {φ}) where
  as3 := fun (t s : Free T) => by
    show factorNu T φ t ≤ factorNu T φ s ↔
      atOrder (insert (Atom.zero C) {φ}) t.constants s.constants
    rw [bool_le_iff_imp, factorNu_eq_true_iff, factorNu_eq_true_iff]
    constructor
    · intro himp ψ hψ hlo
      rcases hψ with rfl | rfl
      · exact (Atom.zero_loSet _).mpr s.constants_nonempty
      · exact himp hlo
    · intro ho hlo
      exact ho φ (Set.mem_insert_of_mem _ (Set.mem_singleton φ)) hlo
  as6 := spawns_of_zero_mem (Set.mem_insert _ _)

/-- **Thm 2.22**: `M_φ` is "the semilattice spawned by `{φ, ⊖_C}` with terms `T` through
Proposition 2.21": the semilattice on `Bool` is isomorphic to it by an
interpretation-preserving isomorphism. -/
theorem factor_interpIso_spawned [Nonempty C] (hne : ∃ c : C, c ∉ φ.Uc) :
    Presentation.InterpIso (factor T φ hne) (spawned T (insert (Atom.zero C) {φ})) :=
  prop_2_21_3 (atomizes_factor T φ hne)

/-! ## The projection `χ_φ` -/

variable {T}

open Classical in
/-- **Thm 2.22 (1)**: `χ_φ : M → {0 < 1}`, "`χ_φ(x) = 1` if `φ < x` and `χ_φ(x) = 0`
otherwise", with `φ < x` the relation `P.lo`. -/
noncomputable def chi (P : Presentation C M) (φ : Atom C) (x : M) : Bool :=
  if P.lo φ x then true else false

variable {φ}

theorem chi_pos {P : Presentation C M} {x : M} (hx : P.lo φ x) : chi P φ x = true := by
  unfold chi; exact ite_eq_left hx

theorem chi_neg {P : Presentation C M} {x : M} (hx : ¬ P.lo φ x) : chi P φ x = false := by
  unfold chi; exact ite_eq_right hx

theorem chi_eq_true_iff (P : Presentation C M) (φ : Atom C) (x : M) :
    chi P φ x = true ↔ P.lo φ x := by
  by_cases hx : P.lo φ x
  · exact ⟨fun _ => hx, fun _ => chi_pos hx⟩
  · exact ⟨fun h => absurd ((chi_neg hx).symm.trans h) Bool.false_ne_true,
      fun h => absurd h hx⟩

/-- **Thm 2.22 (1)**: `χ_φ` "is an interpretation-preserving homomorphism", for every atom
compatible with `M`, in particular for `φ ∈ A′`: `χ_φ(ν_M(t)) = ν_{M_φ}(t)`. -/
noncomputable def chiHom {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) (hφ : φ ∈ P.Omega) (hne : ∃ c : C, c ∉ φ.Uc) :
    InterpHom P (factor P.T φ hne) where
  toFun := chi P φ
  map_sup x y := bool_eq_sup_of_iff
    ((chi_eq_true_iff P φ (x ⊔ y)).trans
      ((h.lo_sup_of_mem_Omega hφ x y).trans
        (or_congr (chi_eq_true_iff P φ x).symm (chi_eq_true_iff P φ y).symm)))
  map_nu X h1 h2 := bool_eq_of_iff
    ((chi_eq_true_iff P φ _).trans
      ((h.lo_nu_of_mem_Omega hφ ⟨X, h1⟩).trans
        (factorNu_eq_true_iff P.T φ ⟨X, h2⟩).symm))

@[simp] theorem chiHom_toFun {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) (hφ : φ ∈ P.Omega) (hne : ∃ c : C, c ∉ φ.Uc) :
    (chiHom h hφ hne).toFun = chi P φ := rfl

/-!
## The product map and Thm 2.22 (1)
-/

variable (P : Presentation C M) (A : Set (Atom C))

/-- The factor `M_φ` of each `φ ∈ A′ = A ∖ {⊖_C}`. -/
noncomputable def factorOf [Nonempty C] (φ : ↥(A \ {Atom.zero C})) :
    Presentation C Bool :=
  factor P.T φ.1 (Atom.exists_notMem_Uc_of_ne_zero (fun h => φ.2.2 h))

/-- **Thm 2.22 (1)**: the map `x ↦ (χ_φ(x))_{φ∈A′}` into `∏_{φ∈A′} M_φ`, "the operation
being componentwise". -/
noncomputable def prodMap [Nonempty C] (x : M) : ↥(A \ {Atom.zero C}) → Bool :=
  fun φ => chi P φ.1 x

@[simp] theorem prodMap_apply [Nonempty C] (x : M) (φ : ↥(A \ {Atom.zero C})) :
    prodMap P A x φ = chi P φ.1 x := rfl

/-- "An isomorphism of `M` onto a subdirect product", as the proof of Thm 2.22 (1)
verifies it: `f` is a homomorphism into the product with the componentwise operation, it is
injective, and its composite with every projection is surjective. -/
structure IsSubdirectEmbedding {ι : Type*} {N : ι → Type*} [∀ i, SemilatticeSup (N i)]
    (f : M → ∀ i, N i) : Prop where
  /-- `f (x ⊙ y) = f x ⊙ f y` (join in the product is pointwise) -/
  map_sup : ∀ x y : M, f (x ⊔ y) = f x ⊔ f y
  /-- `f` is injective -/
  injective : Function.Injective f
  /-- every projection `x ↦ f x i` is surjective -/
  proj_surjective : ∀ i, Function.Surjective (fun x => f x i)

end Subdirect

open Subdirect in
/-- **Thm 2.22 (1)** · `\label{theorem:subdirect}`: if `A` atomizes `M` and `A′ = A ∖ {⊖_C}`,
for `φ ∈ A′` the map `χ_φ` "is an interpretation-preserving homomorphism and
`x ↦ (χ_φ(x))_{φ∈A′}` is an isomorphism of `M` onto a subdirect product of `(M_φ)_{φ∈A′}`":
`IsSubdirectEmbedding (prodMap P A)`. Injectivity as in the paper: if `χ_φ(x) = χ_φ(y)` for
every `φ ∈ A′` then `L^a_M(x) = L^a_M(y)`, "since `⊖_C` is in both, yielding `x = y`"
(Prop 2.14 (5)). "`A′ ≠ ∅`" is `thm_2_22_1_nonempty`. -/
theorem thm_2_22_1 [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) :
    (∀ φ : ↥(A \ {Atom.zero C}),
        ∃ f : InterpHom P (factorOf P A φ), f.toFun = chi P φ.1) ∧
      IsSubdirectEmbedding (prodMap P A) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · -- (i) χ_φ is interpretation-preserving
    intro φ
    exact ⟨chiHom h (h.subset_Omega φ.2.1) _, rfl⟩
  · -- (ii) join-homomorphism (pointwise)
    intro x y
    funext φ
    exact (chiHom h (h.subset_Omega φ.2.1)
      (Atom.exists_notMem_Uc_of_ne_zero (fun hz => φ.2.2 hz))).map_sup x y
  · -- (iii) injective, by Prop 2.14 (5)
    have aux : ∀ x y : M, prodMap P A x = prodMap P A y → P.La A x ⊆ P.La A y := by
      intro x y hxy ψ hψ
      obtain ⟨hψA, hlo⟩ := hψ
      refine ⟨hψA, ?_⟩
      by_cases hz : ψ = Atom.zero C
      · subst hz
        obtain ⟨s, rfl⟩ := P.nu_surjective y
        exact ⟨s, rfl, Free.zero_lo s⟩
      · have hψ' : ψ ∈ A \ {Atom.zero C} := ⟨hψA, hz⟩
        have e : chi P ψ x = chi P ψ y := congrFun hxy ⟨ψ, hψ'⟩
        have h1 : chi P ψ x = true := chi_pos hlo
        rw [e] at h1
        exact (chi_eq_true_iff P ψ y).mp h1
    intro x y hxy
    exact le_antisymm ((h.prop_2_14_5 x y).mpr (aux x y hxy))
      ((h.prop_2_14_5 y x).mpr (aux y x hxy.symm))
  · -- (iv) every projection is surjective
    intro φ b
    have hφΩ : φ.1 ∈ P.Omega := h.subset_Omega φ.2.1
    cases b with
    | false =>
        obtain ⟨c, hc⟩ := Atom.exists_notMem_Uc_of_ne_zero (fun hz => φ.2.2 hz)
        refine ⟨P.constM c, ?_⟩
        show chi P φ.1 (P.constM c) = false
        exact chi_neg (fun hl => hc ((Atom.loSet_singleton _ c).mp
          ((h.lo_nu_of_mem_Omega hφΩ (Free.const P.T c)).mp hl)))
    | true =>
        obtain ⟨c, hc⟩ := φ.1.Uc_nonempty
        refine ⟨P.constM c, ?_⟩
        show chi P φ.1 (P.constM c) = true
        exact chi_pos ((h.lo_nu_of_mem_Omega hφΩ (Free.const P.T c)).mpr
          ((Atom.loSet_singleton _ c).mpr hc))

open Subdirect in
/-- **Thm 2.22 (1)**: "if `A` atomizes `M` and `A′ = A ∖ {⊖_C}`, then `A′ ≠ ∅`", for `M`
with at least two elements. -/
theorem thm_2_22_1_nonempty [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) {x y : M} (hxy : x ≠ y) :
    (A \ {Atom.zero C}).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : ∀ u v : M, P.La A u ⊆ P.La A v := by
    intro u v ψ hψ
    obtain ⟨hψA, _⟩ := hψ
    have hz : ψ = Atom.zero C := by
      by_contra hz
      exact (Set.eq_empty_iff_forall_notMem.mp hne) ψ ⟨hψA, hz⟩
    subst hz
    obtain ⟨s, rfl⟩ := P.nu_surjective v
    exact ⟨hψA, s, rfl, Free.zero_lo s⟩
  exact hxy (le_antisymm ((h.prop_2_14_5 x y).mpr (hsub x y))
    ((h.prop_2_14_5 y x).mpr (hsub y x)))

/-!
## Thm 2.22 (2)
-/

namespace Subdirect

section Converse

variable {I : Type w} (Q : I → Presentation C Bool)

/-- **Thm 2.22 (2)**: `U_i = {c ∈ C : ν_{M_i}(c) = 1}`. -/
def U (i : I) : Set C := {c | (Q i).constM c = true}

theorem mem_U (i : I) (c : C) : c ∈ U Q i ↔ (Q i).constM c = true := Iff.rfl

/-- `ν_{M_i}(t) = 1` if and only if some constant of `t` has value `1`
(`bool_isLUB_eq_true_iff` for the join of Def 2.6). -/
theorem nu_eq_true_iff (i : I) (t : Free (Q i).T) :
    (Q i).nu t = true ↔ ∃ c ∈ t.constants, (Q i).constM c = true :=
  bool_isLUB_eq_true_iff ((Q i).isLUB_constM_image t)

/-- `U_i ≠ ∅`: "each element of `M_i` is a join of constants, so `ν_{M_i}` takes both
values on `C`". -/
theorem U_nonempty (i : I) : (U Q i).Nonempty := by
  obtain ⟨s, hs⟩ := (Q i).nu_surjective true
  obtain ⟨c, _, hct⟩ := (nu_eq_true_iff Q i s).mp hs
  exact ⟨c, hct⟩

/-- **Thm 2.22 (2)**: the atom `φ_i :< U_i`. -/
def atomOf (i : I) : Atom C := Atom.ofUc (U Q i) (U_nonempty Q i)

@[simp] theorem atomOf_Uc (i : I) : (atomOf Q i).Uc = U Q i := rfl

/-- `ν_{M_i}(t) = 1` iff `φ_i < t`. -/
theorem nu_eq_true_iff_loSet (i : I) (t : Free (Q i).T) :
    (Q i).nu t = true ↔ (atomOf Q i).loSet t.constants := by
  rw [nu_eq_true_iff, Atom.loSet_iff_exists]
  exact Iff.rfl

/-- `U_i ≠ C`: `0` is the value of some term (Def 2.6), whose constants are all outside
`U_i`. -/
theorem exists_notMem_U (i : I) : ∃ c : C, c ∉ U Q i := by
  obtain ⟨s, hs⟩ := (Q i).nu_surjective false
  obtain ⟨c, hc⟩ := s.constants_nonempty
  refine ⟨c, fun hcU => ?_⟩
  have h1 : (Q i).nu s = true := (nu_eq_true_iff Q i s).mpr ⟨c, hc, hcU⟩
  rw [hs] at h1
  exact Bool.false_ne_true h1

/-- **Thm 2.22 (2)**: "`φ_i ≠ ⊖_C`". -/
theorem atomOf_ne_zero [Nonempty C] (i : I) : atomOf Q i ≠ Atom.zero C := by
  intro h
  obtain ⟨c, hc⟩ := exists_notMem_U Q i
  apply hc
  have h2 : (atomOf Q i).Uc = Set.univ := by rw [h, Atom.zero_Uc]
  rw [atomOf_Uc] at h2
  rw [h2]
  exact Set.mem_univ c

variable {P : Presentation C M}

/-- `π_i(ν_M(t)) = ν_{M_i}(t)`: `π_i` preserves the interpretation of the terms of `T`. -/
theorem pi_nu (hT : ∀ i, (Q i).T = P.T) (π : ∀ i, InterpHom P (Q i)) (i : I)
    (t : Free P.T) :
    (π i).toFun (P.nu t) = (Q i).nu ⟨t.1, (hT i).symm ▸ t.2⟩ :=
  (π i).map_nu_of_subset (fun _ hX => (hT i).symm ▸ hX) t

/-- `π_i (ν_M t) = 1` iff `φ_i < t`. -/
theorem pi_nu_eq_true_iff (hT : ∀ i, (Q i).T = P.T) (π : ∀ i, InterpHom P (Q i))
    (i : I) (t : Free P.T) :
    (π i).toFun (P.nu t) = true ↔ (atomOf Q i).loSet t.constants := by
  rw [pi_nu Q hT π i t, nu_eq_true_iff_loSet]
  exact Iff.rfl

/-- **Thm 2.22 (2)**: "the set `{φ_i : i ∈ I} ∪ {⊖_C}` atomizes `M`". (AS3): `x ≤ y` if
and only if `π_i(x) ≤ π_i(y)` for every `i`, since homomorphisms preserve the order and
`x ↦ (π_i(x))_{i∈I}` is an injective homomorphism. (AS6): `⊖_C`. -/
theorem thm_2_22_2_atomizes [Nonempty C] (hT : ∀ i, (Q i).T = P.T)
    (π : ∀ i, InterpHom P (Q i))
    (hinj : Function.Injective (fun x : M => fun i => (π i).toFun x)) :
    Atomizes P (insert (Atom.zero C) (Set.range (atomOf Q))) where
  as3 t s := by
    constructor
    · intro hle ψ hψ hlo
      rcases hψ with rfl | ⟨i, rfl⟩
      · exact (Atom.zero_loSet _).mpr s.constants_nonempty
      · have h1 : (π i).toFun (P.nu t) = true := (pi_nu_eq_true_iff Q hT π i t).mpr hlo
        have h2 : (π i).toFun (P.nu t) ≤ (π i).toFun (P.nu s) := (π i).mono hle
        rw [h1] at h2
        exact (pi_nu_eq_true_iff Q hT π i s).mp (bool_eq_true_of_true_le h2)
    · intro ho
      have hpt : ∀ i, (π i).toFun (P.nu t) ≤ (π i).toFun (P.nu s) := by
        intro i
        rw [bool_le_iff_imp]
        intro h1
        exact (pi_nu_eq_true_iff Q hT π i s).mpr
          (ho (atomOf Q i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
            ((pi_nu_eq_true_iff Q hT π i t).mp h1))
      have hΦ : (fun i => (π i).toFun (P.nu t ⊔ P.nu s)) = fun i => (π i).toFun (P.nu s) := by
        funext i
        rw [(π i).map_sup]
        exact sup_eq_right.mpr (hpt i)
      have h3 : P.nu t ⊔ P.nu s = P.nu s := hinj hΦ
      exact sup_eq_right.mp h3
  as6 := spawns_of_zero_mem (Set.mem_insert _ _)

/-- **Thm 2.22 (2)**: "`φ_i < x` if and only if `π_i(x) = 1`". -/
theorem thm_2_22_2_lo_iff [Nonempty C] (hT : ∀ i, (Q i).T = P.T)
    (π : ∀ i, InterpHom P (Q i))
    (hinj : Function.Injective (fun x : M => fun i => (π i).toFun x))
    (i : I) (x : M) :
    P.lo (atomOf Q i) x ↔ (π i).toFun x = true := by
  obtain ⟨t, rfl⟩ := P.nu_surjective x
  rw [(thm_2_22_2_atomizes Q hT π hinj).lo_nu (Set.mem_insert_of_mem _ ⟨i, rfl⟩) t]
  exact (pi_nu_eq_true_iff Q hT π i t).symm

/-- **Thm 2.22 (2)**: "`π_i = χ_{φ_i}`". -/
theorem thm_2_22_2_pi_eq_chi [Nonempty C] (hT : ∀ i, (Q i).T = P.T)
    (π : ∀ i, InterpHom P (Q i))
    (hinj : Function.Injective (fun x : M => fun i => (π i).toFun x))
    (i : I) (x : M) :
    (π i).toFun x = chi P (atomOf Q i) x :=
  bool_eq_of_iff
    ((thm_2_22_2_lo_iff Q hT π hinj i x).symm.trans (chi_eq_true_iff P _ x).symm)

/-- `{⊖_C, φ_i}` atomizes `M_i`: its order is `ν_i t = 1 → ν_i s = 1`, i.e.
`φ_i < t → φ_i < s`. -/
theorem thm_2_22_2_atomizes_factor [Nonempty C] (i : I) :
    Atomizes (Q i) (insert (Atom.zero C) {atomOf Q i}) where
  as3 t s := by
    rw [bool_le_iff_imp, nu_eq_true_iff_loSet, nu_eq_true_iff_loSet]
    constructor
    · intro himp ψ hψ hlo
      rcases hψ with rfl | rfl
      · exact (Atom.zero_loSet _).mpr s.constants_nonempty
      · exact himp hlo
    · intro ho hlo
      exact ho _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hlo
  as6 := spawns_of_zero_mem (Set.mem_insert _ _)

/-- **Thm 2.22 (2)**: "`M_i = M_{φ_i}`": each `M_i` is isomorphic, by an
interpretation-preserving isomorphism, to the semilattice spawned by `{φ_i, ⊖_C}` with terms
`T` (Prop 2.21). -/
theorem thm_2_22_2_iso [Nonempty C] (i : I) :
    Presentation.InterpIso (Q i) (spawned (Q i).T (insert (Atom.zero C) {atomOf Q i})) :=
  prop_2_21_3 (thm_2_22_2_atomizes_factor Q i)

end Converse

end Subdirect

open Subdirect in
/-- **Thm 2.22 (2)** · `\label{theorem:subdirect}`: "Conversely, let `(M_i)_{i∈I}` be
two-element semilattices `{0 < 1}` over `C` and `π_i : M → M_i` interpretation-preserving
homomorphisms such that `x ↦ (π_i(x))_{i∈I}` is injective. Set
`U_i = {c ∈ C : ν_{M_i}(c) = 1}` and `φ_i :< U_i`. Then `φ_i ≠ ⊖_C`, the set
`{φ_i : i ∈ I} ∪ {⊖_C}` atomizes `M`, with `φ_i < x` if and only if `π_i(x) = 1`, and
`M_i = M_{φ_i}`, `π_i = χ_{φ_i}`." The `M_i` have terms `T`. -/
theorem thm_2_22_2 [Nonempty C] {I : Type w} (Q : I → Presentation C Bool)
    {P : Presentation C M} (hT : ∀ i, (Q i).T = P.T)
    (π : ∀ i, InterpHom P (Q i))
    (hinj : Function.Injective (fun x : M => fun i => (π i).toFun x)) :
    (∀ i, atomOf Q i ≠ Atom.zero C) ∧
      Atomizes P (insert (Atom.zero C) (Set.range (atomOf Q))) ∧
        (∀ i (x : M), P.lo (atomOf Q i) x ↔ (π i).toFun x = true) ∧
          (∀ i, Presentation.InterpIso (Q i)
              (spawned (Q i).T (insert (Atom.zero C) {atomOf Q i}))) ∧
            ∀ i (x : M), (π i).toFun x = chi P (atomOf Q i) x :=
  ⟨atomOf_ne_zero Q, thm_2_22_2_atomizes Q hT π hinj, thm_2_22_2_lo_iff Q hT π hinj,
    thm_2_22_2_iso Q, thm_2_22_2_pi_eq_chi Q hT π hinj⟩

/-!
## Prose after Thm 2.22: the two constructions are mutually inverse
-/

open Subdirect in
/-- Prose after Thm 2.22: "the two constructions are mutually inverse up to `⊖_C` and up
to repeated factors. Indeed, (2) applied to `(χ_φ)_{φ∈A′}` returns `A′ ∪ {⊖_C}`": the `U_i`
of the factor `M_φ` is `Uᶜ(φ)`. The other half, "(1) applied to the atomization of (2)
returns `(π_i)_{i∈I}`", is the last two clauses of `thm_2_22_2`. -/
theorem thm_2_22_roundtrip [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (φ : ↥(A \ {Atom.zero C})) :
    U (factorOf P A) φ = φ.1.Uc :=
  Set.ext fun c => factorNu_const_eq_true_iff P.T φ.1 c

open Subdirect in
/-- `φ_{χ_φ} = φ`: (2) applied to `(χ_φ)_{φ∈A′}` returns the atoms of `A′`. -/
theorem thm_2_22_roundtrip_atom [Nonempty C] {P : Presentation C M} {A : Set (Atom C)}
    (φ : ↥(A \ {Atom.zero C})) :
    atomOf (factorOf P A) φ = φ.1 :=
  Atom.ext (thm_2_22_roundtrip φ)
