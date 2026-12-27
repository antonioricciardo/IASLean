/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASInterpHom.lean — interpretation-preserving homomorphisms and completions (paper §2,
Definitions 2.8 and 2.9).

Formalizes Def 2.8 (`definition:interpretation_preserving`) with the remark after it that
`f(c) = c` for every constant, Def 2.9 (`definition:completion`), and the
interpretation-preserving isomorphisms up to which Prop 2.21, Cor 3.21 and the freest
completion are unique. `FreerHom` (Def 3.5, IASFreedom) extends `InterpHom` with
surjectivity.

Design choice: the condition `f (ν_M t) = ν_N t` is required for every set of constants
that is a term of both sets of terms, so `InterpHom` can be stated without `T ⊆ T'`; under
`T ⊆ T'` it is the condition of Def 2.8 for every `t ∈ T` (`map_nu_of_subset`).

No choice is used in this file.
-/
module

public import InfiniteAtomizedSemilattices.IASPresentation

/-!
# IASLean §2 — Interpretation-preserving homomorphisms and completions (Defs 2.8, 2.9)

* `InterpHom P Q` — Def 2.8: a homomorphism `f : M → N` of semilattices over `C` with
  `f (ν_M t) = ν_N t`.
* `InterpHom.map_nu_of_subset` — the condition of Def 2.8 under `T ⊆ T'`; `map_const`
  ("taking `t = {c}` gives `f(c) = c`"), `mono`, `id`, `comp`, `ext_of_map_nu` (two
  interpretation-preserving homomorphisms with `T ⊆ T'` coincide, since `ν_M` is
  surjective).
* `Presentation.nuHom` — `ν_{M;T} : F_{C;T}(∅) → M` is interpretation-preserving.
* `InterpHom.IsCompletion`, `Presentation.HasCompletion` — Def 2.9: an injective
  interpretation-preserving homomorphism into a semilattice that has as terms all
  non-empty subsets of `C`; such a semilattice is complete (`IsCompletion.complete`).
* `Presentation.InterpIso` — an interpretation-preserving isomorphism: mutually inverse
  interpretation-preserving homomorphisms.
-/

@[expose] public section

universe u v w x

variable {C : Type u} {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]

/-! ## Def 2.8 — interpretation-preserving homomorphisms -/

/-- **Def 2.8** · `\label{definition:interpretation_preserving}`. An
**interpretation-preserving homomorphism** from the semilattice presented by `P` (terms
`T`) to the one presented by `Q` (terms `T'`): a homomorphism `f : M → N` with
`f (ν_M t) = ν_N t`.

* The paper assumes `T ⊆ T'` and quantifies over `t ∈ T`. Here `map_nu` holds for every
  set of constants that is a term of both sets of terms, so the structure can be stated
  without that hypothesis; under `T ⊆ T'` it is the paper's condition (`map_nu_of_subset`).
* `f(c) = c` for every constant follows (`map_const`). -/
structure InterpHom (P : Presentation C M) (Q : Presentation C N) where
  /-- the underlying map -/
  toFun : M → N
  /-- homomorphism: `f (x ⊙ y) = f x ⊙ f y` -/
  map_sup : ∀ x y : M, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- interpretation preservation: `f (ν_M t) = ν_N t` for every set of constants that is
  a term of both sets of terms -/
  map_nu : ∀ (X : Set C) (h1 : P.T.mem X) (h2 : Q.T.mem X),
    toFun (P.nu ⟨X, h1⟩) = Q.nu ⟨X, h2⟩

namespace InterpHom

variable {P : Presentation C M} {Q : Presentation C N}

/-- **Def 2.8**, the condition as the paper states it: under `T ⊆ T'`,
`f (ν_M t) = ν_N t` for every `t ∈ T`. -/
theorem map_nu_of_subset (f : InterpHom P Q)
    (hTT' : ∀ X : Set C, P.T.mem X → Q.T.mem X) (t : Free P.T) :
    f.toFun (P.nu t) = Q.nu ⟨t.1, hTT' t.1 t.2⟩ :=
  f.map_nu t.1 t.2 (hTT' t.1 t.2)

/-- **Prose after Def 2.8**: "taking `t = {c}` gives `f(c) = c` for every `c ∈ C`".
The converse fails for infinite terms: the chain `0 < 1 < 2 < ⋯ < ∞` of the same
paragraph (`IASExamples.Chain.π_not_interpPreserving`). -/
theorem map_const (f : InterpHom P Q) (c : C) :
    f.toFun (P.constM c) = Q.constM c :=
  f.map_nu {c} (P.T.singleton_mem c) (Q.T.singleton_mem c)

/-- Homomorphisms of sup-semilattices are monotone. -/
theorem mono (f : InterpHom P Q) {x y : M} (h : x ≤ y) :
    f.toFun x ≤ f.toFun y := by
  rw [le_iff_join_eq_right] at h ⊢
  rw [← f.map_sup, h]

/-- The identity is interpretation-preserving. -/
def id (P : Presentation C M) : InterpHom P P where
  toFun := fun x => x
  map_sup _ _ := rfl
  map_nu _ _ _ := congrArg P.nu (Subtype.ext rfl)

/-- Interpretation-preserving homomorphisms compose. The hypothesis says that the terms of
`P` are terms of `Q`, the middle semilattice; under `T ⊆ T' ⊆ T''` it holds. -/
def comp {O : Type x} [SemilatticeSup O] {R : Presentation C O}
    (g : InterpHom Q R) (f : InterpHom P Q)
    (hTT' : ∀ X : Set C, P.T.mem X → Q.T.mem X) : InterpHom P R where
  toFun := fun a => g.toFun (f.toFun a)
  map_sup x y := by
    show g.toFun (f.toFun (x ⊔ y)) = g.toFun (f.toFun x) ⊔ g.toFun (f.toFun y)
    rw [f.map_sup, g.map_sup]
  map_nu X h1 h3 := by
    show g.toFun (f.toFun (P.nu ⟨X, h1⟩)) = R.nu ⟨X, h3⟩
    rw [f.map_nu X h1 (hTT' X h1), g.map_nu X (hTT' X h1) h3]

/-- Two interpretation-preserving homomorphisms `P → Q` with `T ⊆ T'` coincide: both send
`ν_M t` to `ν_N t`, and `ν_M` is surjective. (This is why the homomorphism of Def 3.5 and
`h_R` of §3 are unique.) -/
theorem ext_of_map_nu (hTT' : ∀ X : Set C, P.T.mem X → Q.T.mem X)
    (f g : InterpHom P Q) : f.toFun = g.toFun := by
  funext a
  obtain ⟨t, rfl⟩ := P.nu_surjective a
  rw [f.map_nu_of_subset hTT' t, g.map_nu_of_subset hTT' t]

/-- Equal on `ν`-images along `T ⊆ T'` means equal (pointwise form of
`ext_of_map_nu`). -/
theorem ext_apply (hTT' : ∀ X : Set C, P.T.mem X → Q.T.mem X)
    (f g : InterpHom P Q) (x : M) : f.toFun x = g.toFun x :=
  congrFun (ext_of_map_nu hTT' f g) x

end InterpHom

/-! ## `ν` is interpretation-preserving -/

namespace Presentation

/-- `ν_{M;T}` is an interpretation-preserving homomorphism from `F_{C;T}(∅)` to `M`:
`Pfree P.T` presents `F_{C;T}(∅)` with `ν` the identity. (It is onto, `nu_surjective`;
as a `FreerHom`, `FreerHom.nu` in IASFreedom.) -/
def nuHom (P : Presentation C M) : InterpHom (Pfree P.T) P where
  toFun := P.nu
  map_sup := P.nu_sup
  map_nu _ _ _ := congrArg P.nu (Subtype.ext rfl)

@[simp] theorem nuHom_toFun (P : Presentation C M) : P.nuHom.toFun = P.nu := rfl

end Presentation

/-! ## Def 2.9 — completions -/

namespace InterpHom

variable {P : Presentation C M} {Q : Presentation C N}

/-- **Def 2.9** · `\label{definition:completion}`. `f` exhibits the semilattice presented
by `Q` as a **completion** of the one presented by `P`: `f` is an injective
interpretation-preserving homomorphism and `Q` "has as terms all non-empty subsets of
`C`". That `Q` is then a complete semilattice (Def 2.2) is `IsCompletion.complete`, and
`T ⊆ T'`, which Def 2.8 asks for, is `IsCompletion.subset`. -/
structure IsCompletion (f : InterpHom P Q) : Prop where
  /-- `f` is injective -/
  injective : Function.Injective f.toFun
  /-- the target has as terms all non-empty subsets of `C` -/
  allTerms : Q.T.IsComplete

/-- **Def 2.9**, "a complete semilattice `M`": a semilattice that has as terms all
non-empty subsets of `C` is complete (Def 2.2), the join of the constants of `X` being
`ν(X)`. -/
theorem IsCompletion.complete {f : InterpHom P Q} (hf : f.IsCompletion) : Q.Complete :=
  fun X hX => ⟨Q.nu ⟨X, hf.allTerms X hX⟩, Q.isLUB_constM_image ⟨X, hf.allTerms X hX⟩⟩

/-- **Def 2.9**: the terms of `S` are terms of its completion (`T ⊆ T'` of Def 2.8). -/
theorem IsCompletion.subset {f : InterpHom P Q} (hf : f.IsCompletion) :
    ∀ X : Set C, P.T.mem X → Q.T.mem X :=
  fun X hX => hf.allTerms X (P.T.nonempty_of_mem hX)

end InterpHom

namespace Presentation

/-- **Def 2.9** · `\label{definition:completion}`: the semilattice presented by `Q` is a
completion of the one presented by `P`, "there is an injective, interpretation-preserving
semilattice homomorphism `i : S → M`, where `M` has as terms all non-empty subsets of
`C`". -/
def HasCompletion (P : Presentation C M) (Q : Presentation C N) : Prop :=
  ∃ f : InterpHom P Q, f.IsCompletion

/-- A completion has as terms all non-empty subsets of `C`. -/
theorem HasCompletion.allTerms {P : Presentation C M} {Q : Presentation C N}
    (h : P.HasCompletion Q) : Q.T.IsComplete := by
  obtain ⟨_, hf⟩ := h
  exact hf.allTerms

/-! ## Interpretation-preserving isomorphisms -/

/-- An **interpretation-preserving isomorphism** between the semilattices presented by `P`
and `Q` (the sense of "unique up to an interpretation-preserving isomorphism" in
Prop 2.21, Cor 3.21 and for the freest completion): mutually inverse
interpretation-preserving homomorphisms. -/
def InterpIso (P : Presentation C M) (Q : Presentation C N) : Prop :=
  ∃ (f : InterpHom P Q) (g : InterpHom Q P),
    (∀ x, g.toFun (f.toFun x) = x) ∧ ∀ y, f.toFun (g.toFun y) = y

theorem InterpIso.refl (P : Presentation C M) : InterpIso P P :=
  ⟨InterpHom.id P, InterpHom.id P, fun _ => rfl, fun _ => rfl⟩

theorem InterpIso.symm {P : Presentation C M} {Q : Presentation C N}
    (h : InterpIso P Q) : InterpIso Q P := by
  obtain ⟨f, g, h1, h2⟩ := h
  exact ⟨g, f, h2, h1⟩

/-- A bijective interpretation-preserving homomorphism is an interpretation-preserving
isomorphism: its inverse is a homomorphism and preserves the interpretation of terms. -/
theorem InterpIso.of_bijective {P : Presentation C M} {Q : Presentation C N}
    (f : InterpHom P Q) (hf : Function.Bijective f.toFun) : InterpIso P Q := by
  obtain ⟨g, hgf, hfg⟩ := Function.bijective_iff_has_inverse.mp hf
  have hgf' : ∀ x, g (f.toFun x) = x := hgf
  have hfg' : ∀ y, f.toFun (g y) = y := hfg
  refine ⟨f, ⟨g, fun x y => ?_, fun X h1 h2 => ?_⟩, hgf', hfg'⟩
  · apply hf.1
    rw [f.map_sup, hfg', hfg', hfg']
  · rw [← f.map_nu X h2 h1, hgf']

end Presentation
