/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASTermsMonotone.lean — the dependence on the set of terms (paper §2, prose after
Definition 2.6 and after Proposition 2.13).

Formalizes two remarks of §2 on the choice of the set of terms `T` of a semilattice `M`:
* `Presentation.nu_eq_of_constM_eq` — "the value `ν_{M;T}(t)`, the join in `M` of the
  constants of `t`, does not depend on `T`" (after Def 2.6);
* `Presentation.atomizes_mono_terms` — "if `T ⊆ T'` are two sets of terms for `M`, every
  atomization of `M` with respect to `T'` is also an atomization of `M` with respect to
  `T`" (after Prop 2.13). The converse fails in the ascending chain of that paragraph:
  IASExampleInfiniteChain.

No choice is used in this file.
-/
module

public import InfiniteAtomizedSemilattices.IASPresentation

/-!
# IASLean §2 — The dependence on the set of terms

Two presentations of the same semilattice `M` over `C` with the same constants, one with
terms `T` and one with terms `T'`.
-/

@[expose] public section

universe u v

variable {C : Type u} {M : Type v} [SemilatticeSup M]

namespace Presentation

/-- **Prose after Def 2.6**: "the value `ν_{M;T}(t)`, the join in `M` of the constants of
`t`, does not depend on `T`". Two presentations of the same semilattice `M` over `C` with
the same constants agree on every common term: both values are the least upper bound of
the same set of constants. -/
theorem nu_eq_of_constM_eq (P P' : Presentation C M)
    (hc : ∀ c : C, P.constM c = P'.constM c) {X : Set C}
    (h : P.T.mem X) (h' : P'.T.mem X) :
    P.nu ⟨X, h⟩ = P'.nu ⟨X, h'⟩ := by
  have hf : P.constM = P'.constM := funext hc
  have h1 : IsLUB (P.constM '' X) (P.nu ⟨X, h⟩) := P.isLUB_constM_image ⟨X, h⟩
  have h2 : IsLUB (P'.constM '' X) (P'.nu ⟨X, h'⟩) := P'.isLUB_constM_image ⟨X, h'⟩
  rw [hf] at h1
  exact h1.unique h2

/-- **Prose after Prop 2.13**: "if `T ⊆ T'` are two sets of terms for `M`, every
atomization of `M` with respect to `T'` is also an atomization of `M` with respect to `T`,
since (AS1)–(AS3), (AS5) and (AS6) do not mention `T`, and (AS4) for `T'` includes (AS4)
for `T`". Here `P` (terms `T`) and `P'` (terms `T'`) present the same `M` with the same
constants. -/
theorem atomizes_mono_terms (P P' : Presentation C M)
    (hc : ∀ c : C, P.constM c = P'.constM c)
    (hT : ∀ X : Set C, P.T.mem X → P'.T.mem X)
    {A : Set (Atom C)} (h' : Atomizes P' A) : Atomizes P A where
  as3 := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩
    rw [P.nu_eq_of_constM_eq P' hc hX (hT X hX), P.nu_eq_of_constM_eq P' hc hY (hT Y hY)]
    exact h'.as3 ⟨X, hT X hX⟩ ⟨Y, hT Y hY⟩
  as6 := by
    intro X hX
    exact h'.as6 X (hT X hX)

end Presentation
