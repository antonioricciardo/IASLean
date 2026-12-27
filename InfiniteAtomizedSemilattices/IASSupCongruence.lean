/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASSupCongruence.lean — congruences of join-semilattices (paper §3, Def 3.22 to Lem 3.25).

The material that the text recalls in and after Def 3.22, after Burris–Sankappanavar,
Ch. II §§5–6: congruences of a join-semilattice (`SupCongruence`), intersections, principal
congruences `Θ(a, b)`, joins of congruences, the quotient semilattice `M/θ` with its
projection `π_θ` (`proj`), and the two facts particular to semilattices (`proj_le`,
`principal_join_eq`). It also holds the part of Lem 3.25 (`lemma:principal_aligned`) that
does not involve terms, namely (1), and the instance of the Correspondence Theorem used in
the proof of Thm 3.26 (2). Nothing here refers to atoms, terms or presentations.

The relation of a congruence is accessed through `SupCongruence.rel`; the projection to the
quotient is called `proj` (`mk` is the structure's constructor).
-/
module

public import Mathlib.Data.Quot
public import InfiniteAtomizedSemilattices.IASBasic

/-!
# IASLean §3 — congruences of join-semilattices

Generic over `[SemilatticeSup M]`; no `C`, no terms, no atoms.

* `SupCongruence` (Def 3.22), `rel`, the order, `sInf`, `principal`, `sSup`, `join`.
* `Quot`, `proj`, the `SemilatticeSup` instance, `proj_eq`, `proj_le`
  ("`π_θ(x) ≤ π_θ(y)` if and only if `(x ⊙ y, y) ∈ θ`"), `proj_surjective`, `proj_mono`.
* `principal_join_eq`: `Θ(x, y) = Θ(y, x ⊙ y) ∨ Θ(x, x ⊙ y)`; `rel_of_rel_sup_both`.
* Lem 3.25 (1): `PrincipalRel`, `principalCongr`, `lem_3_25_1`, `lem_3_25_1_greatest`.
* The Correspondence Theorem for a principal congruence of a quotient: `diag`,
  `sSup_empty_rel`, `comap`, `quotCongr`, `comap_principal_proj`.
-/

@[expose] public section

universe v

variable {M : Type v} [SemilatticeSup M]

/-! ## The SupCongruence structure and its Galois kit -/

/-- **Def 3.22**. A **congruence** on a semilattice `M` (Burris–Sankappanavar, Def 5.1):
an equivalence relation compatible with the operation,
`a₁ θ b₁ ∧ a₂ θ b₂ ⇒ (a₁ ⊙ a₂) θ (b₁ ⊙ b₂)`. -/
structure SupCongruence (M : Type v) [SemilatticeSup M] extends Setoid M where
  sup_congr : ∀ {a b c d : M}, r a b → r c d → r (a ⊔ c) (b ⊔ d)

namespace SupCongruence

/-- The underlying relation, accessed explicitly (dot-notation `θ.r` is not
available through `extends Setoid`). -/
def rel (θ : SupCongruence M) (a b : M) : Prop := θ.toSetoid.r a b

theorem rel_refl (θ : SupCongruence M) (a : M) : θ.rel a a :=
  θ.toSetoid.iseqv.refl a

theorem rel_symm (θ : SupCongruence M) {a b : M} (h : θ.rel a b) : θ.rel b a :=
  θ.toSetoid.iseqv.symm h

theorem rel_trans (θ : SupCongruence M) {a b c : M} (h₁ : θ.rel a b)
    (h₂ : θ.rel b c) : θ.rel a c :=
  θ.toSetoid.iseqv.trans h₁ h₂

/-- `sup_congr`, in `rel` terms. -/
theorem rel_sup_congr (θ : SupCongruence M) {a b c d : M} (h₁ : θ.rel a b)
    (h₂ : θ.rel c d) : θ.rel (a ⊔ c) (b ⊔ d) :=
  θ.sup_congr h₁ h₂

/-- Two sup-congruences are equal iff their relations agree. Reduces to
`Setoid` equality (`sup_congr` is a `Prop`, hence irrelevant). -/
@[ext] theorem ext {θ σ : SupCongruence M} (h : ∀ a b, θ.rel a b ↔ σ.rel a b) :
    θ = σ := by
  have hs : θ.toSetoid = σ.toSetoid := Setoid.ext h
  cases θ; cases σ; cases hs; rfl

/-! ### Order, `sInf`, `principal`, `sSup` -/

/-- Refinement order: `θ ≤ σ` iff every `θ`-pair is a `σ`-pair. -/
instance : LE (SupCongruence M) := ⟨fun θ σ => ∀ a b, θ.rel a b → σ.rel a b⟩

theorem le_def {θ σ : SupCongruence M} :
    θ ≤ σ ↔ ∀ a b, θ.rel a b → σ.rel a b := Iff.rfl

instance : Preorder (SupCongruence M) where
  le_refl _ _ _ h := h
  le_trans _ _ _ hθσ hστ a b h := hστ a b (hθσ a b h)

instance : PartialOrder (SupCongruence M) where
  le_antisymm _ _ h₁ h₂ := ext fun a b => ⟨h₁ a b, h₂ a b⟩

/-- Infimum: relate `a b` iff EVERY member does (pointwise ∀-intersection). -/
def sInf (S : Set (SupCongruence M)) : SupCongruence M where
  r a b := ∀ θ ∈ S, θ.rel a b
  iseqv :=
    { refl := fun a θ _ => θ.rel_refl a
      symm := fun h θ hθ => θ.rel_symm (h θ hθ)
      trans := fun h₁ h₂ θ hθ => θ.rel_trans (h₁ θ hθ) (h₂ θ hθ) }
  sup_congr h₁ h₂ θ hθ := θ.rel_sup_congr (h₁ θ hθ) (h₂ θ hθ)

/-- `sInf`'s relation, unfolded. -/
theorem sInf_rel {S : Set (SupCongruence M)} {a b : M} :
    (sInf S).rel a b ↔ ∀ θ ∈ S, θ.rel a b := Iff.rfl

theorem sInf_le {S : Set (SupCongruence M)} {θ : SupCongruence M}
    (hθ : θ ∈ S) : sInf S ≤ θ :=
  fun _ _ h => h θ hθ

theorem le_sInf {S : Set (SupCongruence M)} {θ : SupCongruence M}
    (h : ∀ σ ∈ S, θ ≤ σ) : θ ≤ sInf S :=
  fun a b hab σ hσ => h σ hσ a b hab

/-- The **principal congruence** `Θ(a, b)` (prose after Def 3.22; Burris–Sankappanavar,
Def 5.6): the smallest congruence in which `a` and `b` are in the same class. -/
def principal (a b : M) : SupCongruence M :=
  sInf {θ | θ.rel a b}

/-- `Θ(a,b)` relates `a` and `b`. -/
theorem principal_rel (a b : M) : (principal a b).rel a b :=
  fun _ hθ => hθ

/-- **Galois fact.** `Θ(a,b) ≤ θ ↔ a θ b`. -/
theorem principal_le_iff {a b : M} {θ : SupCongruence M} :
    principal a b ≤ θ ↔ θ.rel a b :=
  ⟨fun h => h a b (principal_rel a b), fun hab => sInf_le hab⟩

/-- Supremum: the least congruence above all members. -/
def sSup (S : Set (SupCongruence M)) : SupCongruence M :=
  sInf {θ | ∀ σ ∈ S, σ ≤ θ}

theorem le_sSup {S : Set (SupCongruence M)} {θ : SupCongruence M}
    (hθ : θ ∈ S) : θ ≤ sSup S :=
  fun a b hab _ hτ => hτ θ hθ a b hab

theorem sSup_le {S : Set (SupCongruence M)} {θ : SupCongruence M}
    (h : ∀ σ ∈ S, σ ≤ θ) : sSup S ≤ θ :=
  sInf_le h

/-- The join `θ ∨ σ` of two congruences in the lattice of congruences of `M`: "the smallest
congruence containing the congruences to be joined" (prose after Def 3.22). -/
def join (θ σ : SupCongruence M) : SupCongruence M := sSup {θ, σ}

theorem left_le_join (θ σ : SupCongruence M) : θ ≤ join θ σ :=
  le_sSup (Set.mem_insert θ {σ})

theorem right_le_join (θ σ : SupCongruence M) : σ ≤ join θ σ :=
  le_sSup (Set.mem_insert_of_mem θ rfl)

theorem join_le {θ σ τ : SupCongruence M} (h₁ : θ ≤ τ) (h₂ : σ ≤ τ) :
    join θ σ ≤ τ :=
  sSup_le fun ρ hρ => by
    rcases hρ with rfl | hρ
    · exact h₁
    · rw [Set.mem_singleton_iff] at hρ; rw [hρ]; exact h₂

/-! ## The quotient algebra -/

/-- The quotient type `M/θ`. -/
def Quot (θ : SupCongruence M) : Type v := Quotient θ.toSetoid

/-- The projection `M → M/θ` (named `proj`, not `mk`, to avoid clashing with
the structure constructor `SupCongruence.mk`). -/
def proj (θ : SupCongruence M) (a : M) : θ.Quot := Quotient.mk θ.toSetoid a

theorem proj_eq (θ : SupCongruence M) {a b : M} :
    θ.proj a = θ.proj b ↔ θ.rel a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- `⊔` on the quotient, sound by `sup_congr`. -/
instance instMaxQuot (θ : SupCongruence M) : Max θ.Quot :=
  ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h₁ _ _ h₂ => θ.sup_congr h₁ h₂⟩

@[simp] theorem proj_sup (θ : SupCongruence M) (a b : M) :
    θ.proj (a ⊔ b) = θ.proj a ⊔ θ.proj b := rfl

/-- `M/θ` is a join-semilattice, laws lifted from `M` by `Quotient.ind`. -/
instance instSemilatticeSupQuot (θ : SupCongruence M) :
    SemilatticeSup θ.Quot :=
  SemilatticeSup.mk'
    (fun a b => by
      induction a using Quotient.ind
      induction b using Quotient.ind
      exact congrArg θ.proj (sup_comm _ _))
    (fun a b c => by
      induction a using Quotient.ind
      induction b using Quotient.ind
      induction c using Quotient.ind
      exact congrArg θ.proj (sup_assoc _ _ _))
    (fun a => by
      induction a using Quotient.ind
      exact congrArg θ.proj (sup_idem _))

theorem proj_surjective (θ : SupCongruence M) :
    Function.Surjective θ.proj :=
  Quotient.mk_surjective

/-- Prose after Def 3.22: "since `π_θ` is a homomorphism, `π_θ(x) ≤ π_θ(y)` if and only if
`(x ⊙ y, y) ∈ θ`". -/
theorem proj_le (θ : SupCongruence M) {a b : M} :
    θ.proj a ≤ θ.proj b ↔ θ.rel (a ⊔ b) b := by
  rw [le_iff_join_eq_right]
  show θ.proj (a ⊔ b) = θ.proj b ↔ θ.rel (a ⊔ b) b
  exact θ.proj_eq

end SupCongruence

/-! ## Monotonicity of `proj`; `Θ(x, y) = Θ(y, x ⊙ y) ∨ Θ(x, x ⊙ y)` -/

namespace SupCongruence

variable (θ : SupCongruence M)

/-- `proj` is monotone: `a ≤ b → ⟦a⟧ ≤ ⟦b⟧`. (`a ≤ b` gives `a ⊔ b = b`, so
`proj_le`'s side `θ.rel (a ⊔ b) b` is reflexivity.) -/
theorem proj_mono {a b : M} (h : a ≤ b) : θ.proj a ≤ θ.proj b := by
  rw [θ.proj_le, sup_eq_right.mpr h]
  exact θ.rel_refl b

/-- Proof of Thm 3.26 (2): "since `x θ y` if and only if `x θ x ⊙ y θ y`, we have
`Θ(x, y) = Θ(y, x ⊙ y) ∨ Θ(x, x ⊙ y)`". Used for the finitely generated congruences of
Thm 3.26 (2) and, with `R = {(b, a), (a, b)}`, for Thm 3.26 (3). -/
theorem principal_join_eq (a b : M) :
    join (principal b (a ⊔ b)) (principal a (a ⊔ b)) = principal a b := by
  apply le_antisymm
  · -- `join ≤ Θ(a,b)`: each summand is `≤ Θ(a,b)`
    apply join_le
    · -- `Θ(b, a⊔b) ≤ Θ(a,b)` ⟺ `Θ(a,b)` relates `b` and `a⊔b`
      rw [principal_le_iff]
      have hab : (principal a b).rel a b := principal_rel a b
      have h1 : (principal a b).rel (a ⊔ b) b := by
        have h := (principal a b).rel_sup_congr hab ((principal a b).rel_refl b)
        rwa [sup_idem b] at h
      exact (principal a b).rel_symm h1
    · -- `Θ(a, a⊔b) ≤ Θ(a,b)` ⟺ `Θ(a,b)` relates `a` and `a⊔b`
      rw [principal_le_iff]
      have hab : (principal a b).rel a b := principal_rel a b
      have h := (principal a b).rel_sup_congr ((principal a b).rel_refl a) hab
      rwa [sup_idem a] at h
  · -- `Θ(a,b) ≤ join` ⟺ `join` relates `a` and `b`; route `a → a⊔b → b`
    rw [principal_le_iff]
    have hJa :
        (join (principal b (a ⊔ b)) (principal a (a ⊔ b))).rel a (a ⊔ b) :=
      right_le_join (principal b (a ⊔ b)) (principal a (a ⊔ b))
        a (a ⊔ b) (principal_rel a (a ⊔ b))
    have hJb :
        (join (principal b (a ⊔ b)) (principal a (a ⊔ b))).rel (a ⊔ b) b :=
      (join (principal b (a ⊔ b)) (principal a (a ⊔ b))).rel_symm
        (left_le_join (principal b (a ⊔ b)) (principal a (a ⊔ b))
          b (a ⊔ b) (principal_rel b (a ⊔ b)))
    exact (join (principal b (a ⊔ b)) (principal a (a ⊔ b))).rel_trans hJa hJb

end SupCongruence

/-! ## Antisymmetry in the quotient -/

namespace SupCongruence

variable (θ : SupCongruence M)

/-- From `[x] ≤ [y]` and `[y] ≤ [x]` (both in `proj_le` form), `x θ y`. -/
theorem rel_of_rel_sup_both {x y : M} (h1 : θ.rel (x ⊔ y) y)
    (h2 : θ.rel (y ⊔ x) x) : θ.rel x y := by
  have h3 := θ.rel_symm h2
  rw [sup_comm y x] at h3
  exact θ.rel_trans h3 h1

end SupCongruence

/-! ## Principal congruences of comparable elements (Lem 3.25 (1)) -/

namespace SupCongruence

/-- The relation of **Lem 3.25 (1)**: `x = y`, or `u ≤ x`, `u ≤ y` and `x ⊙ v = y ⊙ v`. -/
def PrincipalRel (u v x y : M) : Prop :=
  x = y ∨ (u ≤ x ∧ u ≤ y ∧ x ⊔ v = y ⊔ v)

theorem PrincipalRel.symm {u v x y : M} (h : PrincipalRel u v x y) : PrincipalRel u v y x := by
  rcases h with h | ⟨hx, hy, h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨hy, hx, h.symm⟩

/-- Transitivity, as in the paper: `x ⊙ v = y ⊙ v = z ⊙ v` whenever `x ρ y ρ z` with
`x ≠ y ≠ z`. -/
theorem PrincipalRel.trans {u v x y z : M} (h₁ : PrincipalRel u v x y)
    (h₂ : PrincipalRel u v y z) : PrincipalRel u v x z := by
  rcases h₁ with h₁ | ⟨hx, _, h₁⟩
  · rw [h₁]; exact h₂
  · rcases h₂ with h₂ | ⟨_, hz, h₂⟩
    · rw [← h₂]; exact Or.inr ⟨hx, ‹u ≤ y›, h₁⟩
    · exact Or.inr ⟨hx, hz, h₁.trans h₂⟩

/-- "If `x ρ y` and `z ∈ M`, then `u ≤ x ⊙ z`, `u ≤ y ⊙ z` and `x ⊙ z ⊙ v = y ⊙ z ⊙ v`." -/
theorem PrincipalRel.sup_right {u v x y : M} (h : PrincipalRel u v x y) (z : M) :
    PrincipalRel u v (x ⊔ z) (y ⊔ z) := by
  rcases h with h | ⟨hx, hy, h⟩
  · exact Or.inl (by rw [h])
  · exact Or.inr ⟨le_sup_of_le_left hx, le_sup_of_le_left hy,
      by rw [sup_right_comm x z v, h, sup_right_comm y z v]⟩

/-- The relation of Lem 3.25 (1) is a congruence ("using transitivity and commutativity"). -/
def principalCongr (u v : M) : SupCongruence M where
  r := PrincipalRel u v
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.symm
      trans := fun h₁ h₂ => h₁.trans h₂ }
  sup_congr := by
    intro a b c d h₁ h₂
    have h₃ : PrincipalRel u v (a ⊔ c) (b ⊔ c) := h₁.sup_right c
    have h₄ : PrincipalRel u v (c ⊔ b) (d ⊔ b) := h₂.sup_right b
    rw [sup_comm c b, sup_comm d b] at h₄
    exact h₃.trans h₄

/-- **Lem 3.25 (1)** · `\label{lemma:principal_aligned}`: if `u ≤ v` in `M`, then
`x Θ(u,v) y` if and only if `x = y`, or `u ≤ x`, `u ≤ y` and `x ⊙ v = y ⊙ v`.
Proof of the text: the relation `ρ` described is a congruence containing `(u, v)`, and if
`θ` is a congruence containing `(u, v)` and `x ρ y` with `x ≠ y`, then
`x = x ⊙ u θ x ⊙ v = y ⊙ v θ y ⊙ u = y`. -/
theorem lem_3_25_1 {u v : M} (huv : u ≤ v) (x y : M) :
    (principal u v).rel x y ↔ x = y ∨ (u ≤ x ∧ u ≤ y ∧ x ⊔ v = y ⊔ v) := by
  constructor
  · intro h
    have hρ : (principalCongr u v).rel u v :=
      Or.inr ⟨le_rfl, huv, by rw [sup_eq_right.mpr huv, sup_idem]⟩
    exact (principal_le_iff.mpr hρ) x y h
  · rintro (h | ⟨hx, hy, h⟩)
    · rw [h]; exact (principal u v).rel_refl y
    · have h1 : (principal u v).rel (x ⊔ u) (x ⊔ v) :=
        (principal u v).rel_sup_congr ((principal u v).rel_refl x) (principal_rel u v)
      have h2 : (principal u v).rel (y ⊔ u) (y ⊔ v) :=
        (principal u v).rel_sup_congr ((principal u v).rel_refl y) (principal_rel u v)
      rw [sup_eq_left.mpr hx, h] at h1
      rw [sup_eq_left.mpr hy] at h2
      exact (principal u v).rel_trans h1 ((principal u v).rel_symm h2)

/-- **Lem 3.25 (1)**, "in particular": if `u ≤ v`, every class of `Θ(u,v)` has a greatest
element. If `u ≤ x`, the class of `x` contains `x ⊙ v`, and every `y` in it satisfies
`y ≤ y ⊙ v = x ⊙ v`; otherwise the class of `x` is `{x}`. -/
theorem lem_3_25_1_greatest {u v : M} (huv : u ≤ v) (x : M) :
    ∃ m : M, (principal u v).rel m x ∧ ∀ z : M, (principal u v).rel z x → z ≤ m := by
  by_cases hx : u ≤ x
  · refine ⟨x ⊔ v, (lem_3_25_1 huv _ _).mpr
      (Or.inr ⟨le_sup_of_le_left hx, hx, by rw [sup_assoc, sup_idem]⟩), ?_⟩
    intro z hz
    rcases (lem_3_25_1 huv _ _).mp hz with h | ⟨_, _, h⟩
    · rw [h]; exact le_sup_left
    · exact le_sup_left.trans (le_of_eq h)
  · refine ⟨x, (principal u v).rel_refl x, ?_⟩
    intro z hz
    rcases (lem_3_25_1 huv _ _).mp hz with h | ⟨_, hx', _⟩
    · exact le_of_eq h
    · exact absurd hx' hx

end SupCongruence

/-! ## The Correspondence Theorem for a principal congruence of a quotient -/

namespace SupCongruence

/-- The equality relation, the least congruence. -/
def diag (M : Type v) [SemilatticeSup M] : SupCongruence M where
  r := Eq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  sup_congr := by
    intro a b c d h₁ h₂
    subst h₁; subst h₂; rfl

/-- The join of the empty family of congruences is the equality relation. -/
theorem sSup_empty_rel {a b : M} :
    (sSup (∅ : Set (SupCongruence M))).rel a b ↔ a = b :=
  ⟨fun h => (sSup_le (θ := diag M) (fun _ hσ => absurd hσ (Set.notMem_empty _))) a b h,
    fun h => by rw [h]; exact rel_refl _ b⟩

/-- The preimage under `π_θ` of a congruence `σ` of `M/θ`: the kernel of `π_σ ∘ π_θ`. -/
def comap (θ : SupCongruence M) (σ : SupCongruence θ.Quot) : SupCongruence M where
  r x y := σ.rel (θ.proj x) (θ.proj y)
  iseqv :=
    { refl := fun x => σ.rel_refl (θ.proj x)
      symm := fun h => σ.rel_symm h
      trans := fun h₁ h₂ => σ.rel_trans h₁ h₂ }
  sup_congr := fun h₁ h₂ => σ.rel_sup_congr h₁ h₂

theorem comap_rel (θ : SupCongruence M) (σ : SupCongruence θ.Quot) {x y : M} :
    (θ.comap σ).rel x y ↔ σ.rel (θ.proj x) (θ.proj y) := Iff.rfl

/-- The preimage contains `θ`. -/
theorem le_comap (θ : SupCongruence M) (σ : SupCongruence θ.Quot) : θ ≤ θ.comap σ := by
  intro a b h
  show σ.rel (θ.proj a) (θ.proj b)
  rw [θ.proj_eq.mpr h]
  exact σ.rel_refl _

/-- For `θ ≤ τ`, the congruence `τ/θ` of `M/θ`. -/
def quotCongr (θ τ : SupCongruence M) (h : θ ≤ τ) : SupCongruence θ.Quot where
  r p q := ∃ a b : M, θ.proj a = p ∧ θ.proj b = q ∧ τ.rel a b
  iseqv :=
    { refl := fun p => by
        obtain ⟨a, rfl⟩ := θ.proj_surjective p
        exact ⟨a, a, rfl, rfl, τ.rel_refl a⟩
      symm := by
        rintro p q ⟨a, b, ha, hb, hab⟩
        exact ⟨b, a, hb, ha, τ.rel_symm hab⟩
      trans := by
        rintro p q s ⟨a, b, ha, hb, hab⟩ ⟨b', c, hb', hc, hbc⟩
        have hbb' : τ.rel b b' := h b b' (θ.proj_eq.mp (hb.trans hb'.symm))
        exact ⟨a, c, ha, hc, τ.rel_trans hab (τ.rel_trans hbb' hbc)⟩ }
  sup_congr := by
    rintro p q s t ⟨a, b, rfl, rfl, hab⟩ ⟨c, d, rfl, rfl, hcd⟩
    exact ⟨a ⊔ c, b ⊔ d, rfl, rfl, τ.rel_sup_congr hab hcd⟩

theorem quotCongr_rel_proj (θ τ : SupCongruence M) (h : θ ≤ τ) {x y : M} :
    (quotCongr θ τ h).rel (θ.proj x) (θ.proj y) ↔ τ.rel x y := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    have hxa : τ.rel x a := h x a (θ.proj_eq.mp ha.symm)
    have hby : τ.rel b y := h b y (θ.proj_eq.mp hb)
    exact τ.rel_trans hxa (τ.rel_trans hab hby)
  · intro hxy
    exact ⟨x, y, rfl, rfl, hxy⟩

/-- **Correspondence Theorem** (Burris–Sankappanavar, Ch. II §6), the instance used in the
proof of Thm 3.26 (2): the preimage under `π_θ` of the principal congruence of `M/θ`
generated by `(π_θ x, π_θ y)` is `θ ∨ Θ(x, y)`. It contains `θ` and `(x, y)`; and it is
contained in every congruence `τ` containing `θ` and `(x, y)`, because `τ/θ` contains
`(π_θ x, π_θ y)`. -/
theorem comap_principal_proj (θ : SupCongruence M) (x y : M) :
    θ.comap (principal (θ.proj x) (θ.proj y)) = join θ (principal x y) := by
  apply le_antisymm
  · intro a b hab
    have hτ : θ ≤ join θ (principal x y) := left_le_join _ _
    have hxy : (join θ (principal x y)).rel x y :=
      right_le_join θ (principal x y) x y (principal_rel x y)
    have hle : principal (θ.proj x) (θ.proj y) ≤ quotCongr θ (join θ (principal x y)) hτ :=
      principal_le_iff.mpr ((quotCongr_rel_proj θ _ hτ).mpr hxy)
    exact (quotCongr_rel_proj θ _ hτ).mp (hle _ _ hab)
  · apply join_le
    · exact le_comap θ _
    · exact principal_le_iff.mpr (principal_rel (θ.proj x) (θ.proj y))

end SupCongruence
