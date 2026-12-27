/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASDuples.lean — duples and discrimination (paper §2).

Formalizes Def 2.7 (duples over `C`, duples of `M`, finitely generated duples) and the
discrimination of a pair of terms by an atom, Def 2.15.

Design choices:
* A duple is a pair of subsets of `C`. Being a duple over `C`, a duple of a semilattice with
  terms `T`, or finitely generated are conditions on the pair, so one duple can be read
  against several sets of terms, as §4 requires.
* Discrimination is the relation of Def 2.15 alone (`φ < r_L` and `φ ≮ r_R`); whether `r` is
  positive in a semilattice is a separate statement (IASTheories).
-/

module

public import InfiniteAtomizedSemilattices.IASAtoms

/-!
# IASLean §2 — duples and discrimination

* `Duple C` — an ordered pair `(r_L, r_R)` of sets of constants.
* `IsDupleOver r` — **Def 2.7**, a duple over `C`: both components are elements of
  `F̃_C(∅)`, that is, non-empty.
* `IsDupleOf T r` — **Def 2.7**, a duple of a semilattice with terms `T`: both components
  are terms of `T`.
* `IsFGDuple r` — **Def 2.7**, a finitely generated duple: `IsDupleOf (TermSet.fin C) r`;
  `IsFGDuple.isDupleOf`: it is a duple of every semilattice over `C`.
* `Discriminates φ r` — **Def 2.15**: `φ < r_L` and `φ ≮ r_R`; its monotonicity, and
  `Discriminates.exists_singleton_left`, the reduction to duples `(c, t)` used in §4 (proof
  of Lem 4.8).

`M ⊨ r⁺` and `M ⊨ r⁻` are membership in the theories of IASTheories.
-/

@[expose] public section

universe u

variable {C : Type u}

/-- A *duple* as a pair of sets of constants: `r.1` is the paper's `r_L` and `r.2` its
`r_R`. Being a duple over `C`, a duple of a semilattice, or finitely generated are the
conditions below. -/
abbrev Duple (C : Type u) : Type u := Set C × Set C

/-- **Def 2.7** · `\label{definition:duples}`: a duple over `C`, "an ordered pair of
elements `r = (r_L, r_R)` of `F̃_C(∅)`": both components are non-empty. -/
def IsDupleOver (r : Duple C) : Prop := r.1.Nonempty ∧ r.2.Nonempty

/-- **Def 2.7**: a *duple of `M`*, for `M` with terms `T`: both components are terms of
`T`. -/
def IsDupleOf (T : TermSet C) (r : Duple C) : Prop := T.mem r.1 ∧ T.mem r.2

/-- **Def 2.7**: a *finitely generated* duple: `r_L, r_R ∈ F_C(∅)`. -/
def IsFGDuple (r : Duple C) : Prop := IsDupleOf (TermSet.fin C) r

/-- A duple of `M` is a duple over `C`: terms are non-empty. -/
theorem IsDupleOf.isDupleOver {T : TermSet C} {r : Duple C}
    (h : IsDupleOf T r) : IsDupleOver r :=
  ⟨T.nonempty_of_mem h.1, T.nonempty_of_mem h.2⟩

/-- **Def 2.7**: "if `M` is any semilattice over `C` with terms `T` and `r` is a finitely
generated duple, it is always the case that `r_L, r_R ∈ F_{C;T}(∅)`, so `r` is a duple of
`M`". -/
theorem IsFGDuple.isDupleOf {r : Duple C} (h : IsFGDuple r) (T : TermSet C) :
    IsDupleOf T r :=
  ⟨T.mem_of_finite_of_nonempty h.1.1 h.1.2,
   T.mem_of_finite_of_nonempty h.2.1 h.2.2⟩

/-- **Def 2.15** · `\label{definition:atom_from_ucs}`: "`φ` *discriminates* a pair of
terms `(t, s)` if `φ < t` and `φ ≮ s`". The relation does not mention a semilattice; "every
duple of `M` discriminated by `φ` is negative in `M`" is compatibility, Def 2.16
(IASTheories). -/
def Discriminates (φ : Atom C) (r : Duple C) : Prop :=
  φ.loSet r.1 ∧ ¬ φ.loSet r.2

theorem discriminates_iff (φ : Atom C) (r : Duple C) :
    Discriminates φ r ↔ φ.loSet r.1 ∧ ¬ φ.loSet r.2 := Iff.rfl

/-- An atom discriminating `(X, Y)` discriminates `(X′, Y)` for `X ⊆ X′`. -/
theorem Discriminates.mono_left {φ : Atom C} {X X' Y : Set C}
    (h : Discriminates φ (X, Y)) (hX : X ⊆ X') : Discriminates φ (X', Y) :=
  ⟨Atom.loSet_mono hX h.1, h.2⟩

/-- An atom discriminating `(X, Y)` discriminates `(X, Y′)` for `Y′ ⊆ Y`. -/
theorem Discriminates.anti_right {φ : Atom C} {X Y Y' : Set C}
    (h : Discriminates φ (X, Y)) (hY : Y' ⊆ Y) : Discriminates φ (X, Y') :=
  ⟨h.1, fun hc => h.2 (Atom.loSet_mono hY hc)⟩

/-- An atom discriminating `(c, Y)` discriminates `(X, Y)` for every `X` containing `c`. -/
theorem Discriminates.of_singleton_left {φ : Atom C} {X Y : Set C} {c : C}
    (hc : c ∈ X) (h : Discriminates φ ({c}, Y)) : Discriminates φ (X, Y) :=
  h.mono_left (Set.singleton_subset_iff.mpr hc)

/-- Proof of Lem 4.8: an atom discriminating `r = (r_L, r_R)` "also discriminates
`(c, r_R)` for some `c ∈ C(r_L)`". -/
theorem Discriminates.exists_singleton_left {φ : Atom C} {r : Duple C}
    (h : Discriminates φ r) :
    ∃ c ∈ r.1, c ∈ φ.Uc ∧ Discriminates φ ({c}, r.2) := by
  obtain ⟨c, hcX, hcU⟩ := h.1
  exact ⟨c, hcX, hcU, (Atom.loSet_singleton φ c).mpr hcU, h.2⟩
