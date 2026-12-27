/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASAtoms.lean — atoms over `C` and the relation `φ < t` (paper §2).

Formalizes the atoms over `C` of Defs 2.10 and 2.15, the zero atom `⊖_C` (prose after
Prop 2.20), the atoms `ψ_c` of Prop 2.18, and the relation `φ < t` between an atom and a term
of Def 2.15, whose agreement with `φ < ν_M(t)` in a semilattice is Props 2.14 (2) and
2.19 (2).

Design choices:
* An atom is its upper constant segment `Uᶜ(φ)`, a non-empty subset of `C`. Axiom (AS5) then
  holds by construction, and (AS2) needs no statement: atoms and regular elements are values
  of different types.
* (AS4) is read on terms: `φ < t` if and only if `C(t)` meets `Uᶜ(φ)`. This relation is the
  primitive (`Atom.loSet`); every atomization induces it.
* `[Nonempty C]` is assumed only where `⊖_C` requires it.
* No order notation is introduced on atoms here. The paper writes `φ < ψ` for "`φ` is wider
  than `ψ`", which is the reverse of the inclusion order that `Atom C` receives in IASAtomJoin;
  statements about width use the word `wider`.
-/
module

public import Mathlib.Data.Set.Lattice.Bounded   -- sUnion/iUnion membership (the five parts of
public import Mathlib.Data.Set.Lattice.Disjoint  -- the former Mathlib.Data.Set.Lattice)
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import InfiniteAtomizedSemilattices.IASBasic

/-!
# IASLean §2 — atoms over `C`

* `Atom C` — **Def 2.15**: an atom is its upper constant segment `Uᶜ(φ)`, a non-empty subset
  of `C` (non-empty by (AS1)). (AS5) holds by construction.
* `Atom.Uc`, `Atom.ofUc` (the notation `φ :< U`), `Atom.ext` and `Atom.Uc_injective` ((AS5)),
  `Atom.single` (`ψ_c`, Prop 2.18), `Atom.zero` (`⊖_C`).
* `Atom.loSet` — **Def 2.15**, `φ < t`: `φ.loSet X ↔ (X ∩ Uᶜ(φ)).Nonempty`, on a set of
  constants `X`. Props 2.14 (2) and 2.19 (2) (IASAxiomLemmas, IASCompatibleAtoms) identify it
  with `φ < ν_M(t)`.
* `loSet_union`, `loSet_sUnion`, `loSet_iUnion` — `φ < t` over finite and arbitrary unions of
  sets of constants.
* `Free.lo` — the same relation on the terms `t : Free T`.
-/

@[expose] public section

universe u

variable {C : Type u}

/-- **Def 2.15** · `\label{definition:atom_from_ucs}`: an *atom over `C`* is the non-empty
set of constants that is its upper constant segment; `φ :< U` is `Atom.ofUc U _`. Prose after
Def 2.15: "an atom can be described independently of any atomized semilattice". -/
def Atom (C : Type u) : Type u := {A : Set C // A.Nonempty}
-- `Atom` is a `def`, not an `abbrev`, so that goals display `Atom C`.

namespace Atom

/-- **Def 2.10**: the *upper constant segment* `Uᶜ(φ)`. -/
def Uc (φ : Atom C) : Set C := φ.1

/-- (AS1): `Uᶜ(φ)` is non-empty. -/
theorem Uc_nonempty (φ : Atom C) : φ.Uc.Nonempty := φ.2

/-- **Def 2.15**: the atom `φ :< U` with upper constant segment `U`, for a non-empty `U`. -/
def ofUc (U : Set C) (hU : U.Nonempty) : Atom C := ⟨U, hU⟩

@[simp] theorem ofUc_Uc (U : Set C) (hU : U.Nonempty) : (ofUc U hU).Uc = U := rfl

/-- (AS5): an atom is determined by its upper constant segment. -/
theorem ext {φ ψ : Atom C} (h : φ.Uc = ψ.Uc) : φ = ψ := Subtype.ext h

theorem Uc_injective : Function.Injective (Uc : Atom C → Set C) :=
  fun _ _ h => ext h

/-- The atom `ψ_c :< {c}` of Prop 2.18. -/
def single (c : C) : Atom C := ⟨{c}, Set.singleton_nonempty c⟩

@[simp] theorem single_Uc (c : C) : (single c).Uc = {c} := rfl

/-- Different constants give different atoms `ψ_c` (for the atomization of size `|C|` of
Prop 2.18). -/
theorem single_injective : Function.Injective (single : C → Atom C) := by
  intro a b h
  have h' : ({a} : Set C) = {b} := congrArg Uc h
  exact Set.singleton_eq_singleton_iff.mp h'

/-- Prose after Prop 2.20: the *zero atom* `⊖_C`, "the atom whose upper constant segment
is `C`". `[Nonempty C]` is needed: over an empty `C` there are no atoms. -/
def zero (C : Type u) [Nonempty C] : Atom C := ⟨Set.univ, Set.univ_nonempty⟩

@[simp] theorem zero_Uc [Nonempty C] : (zero C).Uc = Set.univ := rfl

/-!
## The relation `φ < t`

Def 2.15: for an atom `φ :< U` and a term `t`, `φ < t` if `U ∩ C(t) ≠ ∅`. By Prop 2.14 (2),
for the atoms of an atomization of `M` this is `φ < ν_M(t)`. It is taken here as the
primitive relation, on sets of constants.
-/

/-- **Def 2.15**: `φ < t`, "if `U ∩ C(t) ≠ ∅`", on the set of constants `X` of the term:
`φ.loSet X` if `X ∩ Uᶜ(φ)` is non-empty. -/
def loSet (φ : Atom C) (X : Set C) : Prop := (X ∩ φ.Uc).Nonempty

theorem loSet_iff_exists (φ : Atom C) (X : Set C) :
    φ.loSet X ↔ ∃ c ∈ X, c ∈ φ.Uc :=
  Iff.rfl

/-- `φ < t` is monotone in the set of constants. -/
theorem loSet_mono {X Y : Set C} (h : X ⊆ Y) {φ : Atom C}
    (hX : φ.loSet X) : φ.loSet Y := by
  obtain ⟨c, hcX, hcU⟩ := hX
  exact ⟨c, h hcX, hcU⟩

@[simp] theorem loSet_singleton (φ : Atom C) (c : C) :
    φ.loSet {c} ↔ c ∈ φ.Uc :=
  Set.singleton_inter_nonempty

/-- `φ < t ∪ s` if and only if `φ < t` or `φ < s`. -/
@[simp] theorem loSet_union (φ : Atom C) (X Y : Set C) :
    φ.loSet (X ∪ Y) ↔ φ.loSet X ∨ φ.loSet Y := by
  unfold loSet
  rw [Set.union_inter_distrib_right, Set.union_nonempty]

/-- `φ` is lower than a union of sets of constants if and only if it is lower than one of
them. (AS4) is stated for whole terms (Rem 2.12); for the relation of Def 2.15 it holds over
arbitrary unions. -/
theorem loSet_sUnion (φ : Atom C) (S : Set (Set C)) :
    φ.loSet (⋃₀ S) ↔ ∃ X ∈ S, φ.loSet X := by
  constructor
  · rintro ⟨c, hc, hcU⟩
    obtain ⟨X, hXS, hcX⟩ := hc
    exact ⟨X, hXS, c, hcX, hcU⟩
  · rintro ⟨X, hXS, c, hcX, hcU⟩
    exact ⟨c, Set.mem_sUnion.mpr ⟨X, hXS, hcX⟩, hcU⟩

/-- `loSet_sUnion` for an indexed family. -/
theorem loSet_iUnion {ι : Sort*} (φ : Atom C) (f : ι → Set C) :
    φ.loSet (⋃ i, f i) ↔ ∃ i, φ.loSet (f i) := by
  constructor
  · rintro ⟨c, hc, hcU⟩
    obtain ⟨i, hci⟩ := Set.mem_iUnion.mp hc
    exact ⟨i, c, hci, hcU⟩
  · rintro ⟨i, c, hci, hcU⟩
    exact ⟨c, Set.mem_iUnion.mpr ⟨i, hci⟩, hcU⟩

@[simp] theorem single_loSet (c : C) (X : Set C) :
    (single c).loSet X ↔ c ∈ X := by
  simp [loSet, Set.inter_singleton_nonempty]

/-- `⊖_C` is lower than every non-empty set of constants (so a set of atoms containing
`⊖_C` satisfies (AS6), Prop 2.21). -/
@[simp] theorem zero_loSet [Nonempty C] (X : Set C) :
    (zero C).loSet X ↔ X.Nonempty := by
  simp [loSet]

end Atom

namespace Free

variable {T : TermSet C}

/-- **Def 2.15**: `φ < t` for a term `t : Free T`: `C(t)` meets `Uᶜ(φ)`. By Prop 2.14 (2)
this is `φ < ν_M(t)` for the atoms of an atomization of `M`, and by Prop 2.19 (2) for every
atom compatible with `M`. -/
def lo (φ : Atom C) (t : Free T) : Prop := φ.loSet t.constants

theorem lo_def (φ : Atom C) (t : Free T) :
    lo φ t ↔ (t.constants ∩ φ.Uc).Nonempty := Iff.rfl

theorem lo_iff_loSet (φ : Atom C) (t : Free T) :
    lo φ t ↔ φ.loSet t.constants := Iff.rfl

/-- `φ < t` is monotone in the term (Rem 2.11: the order of `F_{C;T}(∅)` is the inclusion
of the sets of constants). -/
theorem lo_mono {φ : Atom C} {t s : Free T} (h : t ≤ s) (ht : lo φ t) :
    lo φ s :=
  Atom.loSet_mono h ht

/-- `φ < t ⊙ s` if and only if `φ < t` or `φ < s`. -/
@[simp] theorem lo_sup (φ : Atom C) (t s : Free T) :
    lo φ (t ⊔ s) ↔ lo φ t ∨ lo φ s :=
  Atom.loSet_union φ t.constants s.constants

/-- `φ < c` if and only if `c ∈ Uᶜ(φ)`. -/
@[simp] theorem lo_const (φ : Atom C) (c : C) :
    lo φ (const T c) ↔ c ∈ φ.Uc := by
  simp [lo]

/-- `⊖_C` is lower than every term. -/
theorem zero_lo [Nonempty C] (t : Free T) : lo (Atom.zero C) t :=
  (Atom.zero_loSet _).mpr (constants_nonempty t)

/-- `φ < t` in `F_{C;T}(∅)` if and only if `φ < t` in `F̃_C(∅)`. -/
theorem lo_toAll (φ : Atom C) (t : Free T) :
    lo φ t.toAll ↔ lo φ t := Iff.rfl

/-- `φ < t` in `F_C(∅)` if and only if `φ < t` in `F_{C;T}(∅)`. -/
theorem lo_ofFin (φ : Atom C) (t : Free (TermSet.fin C)) :
    lo φ (ofFin T t) ↔ lo φ t := Iff.rfl

end Free
