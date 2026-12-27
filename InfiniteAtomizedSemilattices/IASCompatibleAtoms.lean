/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASCompatibleAtoms.lean — compatible atoms and the freest semilattices (paper §2).

Formalizes the prose after Def 2.16 for a presented semilattice, Prop 2.17
(`proposition:all_atoms_fit_freest`), Prop 2.18 (`proposition:freest_admits_atomization`),
Prop 2.19 (`proposition:atoms_and_freest_model`), Prop 2.20, and the carrier-free part of
Prop 2.21 (`⊖_C` and (AS6)); the semilattice spawned by a set of atoms, Prop 2.21, is
constructed in IASSpawned.

Design choices:
* In Props 2.19 (2) and 2.20, `M ⊨ φ < ν_M(s)` is the relation `P.lo` of the presented
  semilattice, said of an atom of `Ω(M)`: the paper regards `M` as atomized by `Ω(M)`. For an
  atom not compatible with `M`, `P.lo` can depend on the term chosen for the element (the
  docstring of `prop_2_19_2` gives an instance).
* Props 2.19 (2) and 2.20 take an atomization of each semilattice as a hypothesis. The paper
  regards `M` as atomized by `Ω(M)`, "which atomizes every semilattice, Theorem 3.19"; that
  theorem is proved later (IASCrossingSets), and any atomization serves.
-/
module

public import InfiniteAtomizedSemilattices.IASPresentation

/-!
# IASLean §2 — compatible atoms and the freest semilattices (Props 2.17 – 2.20)

## Def 2.16 for a presented semilattice (prose after Def 2.16)
* `Atomizes.omega_atomizes` — "`Ω(M)` atomizes `M`", from an atomization (without one:
  Thm 3.19, `Presentation.atomizes_Omega`);
* `Atomizes.mem_Omega_iff_posTh_insert`, `Atomizes.atomizes_insert_iff` — "`A ∪ {φ}`
  atomizes `M` if and only if `φ ∈ Ω(M)`";
* `Atomizes.le_iff_not_exists_omega_discriminates` — "another possible rewrite of (AS3)":
  `(t ≤_M s) ⟺ ¬∃φ((φ ∈ M) ∧ (φ < t) ∧ (φ ≮ s))`.

## The freest semilattice (Props 2.17 and 2.18)
* `mem_Omega_Pfree`, `Omega_Pfree_eq_univ` — every atom over `C` is compatible with
  `F_{C;T}(∅)`;
* `prop_2_17` — atoms can be added to an atomization of `F_{C;T}(∅)`;
* `prop_2_18` — the atoms `ψ_c :< {c}` atomize `F_{C;T}(∅)`;
* `univ_atomizes_Pfree` — prose after Prop 2.17: the set of all atoms over `C` atomizes
  `F_{C;T}(∅)`.

## Props 2.19 and 2.20
* `Presentation.prop_2_19_1` — `ν_M` preserves the order;
* `Atomizes.lo_nu_of_mem_Omega`, `Atomizes.prop_2_19_2` — for a compatible atom,
  `M ⊨ φ < ν_M(s)` if and only if `F_{C;T}(∅) ⊨ φ < s`;
* `prop_2_20` — an atom discriminating a duple in `M` is not in `N` or discriminates it in
  `N`.

## The zero atom and (AS6) (for Prop 2.21)
* `posTh_insert_zero` — adding `⊖_C` does not change the positive theory;
* `spawns_iff_cover`, `spawns_iff_biUnion_Uc_eq_univ` — (AS6) holds for `A` if and only if
  the upper constant segments of its atoms cover `C`;
* `atomizes_iff_as3_and_cover` — the reduced form of Def 2.10 with (AS6) in that form.
-/

@[expose] public section

universe u v w

variable {C : Type u} {M : Type v} [SemilatticeSup M]

/-!
## Def 2.16 for a presented semilattice
-/

namespace Atomizes

variable {P : Presentation C M} {A : Set (Atom C)}

/-- Prose after Def 2.16: "`Ω(M)` atomizes `M`", from an atomization `A` of `M`. Without
the hypothesis: Thm 3.19 (`Presentation.atomizes_Omega`). -/
theorem omega_atomizes (h : Atomizes P A) : Atomizes P P.Omega := by
  have h1 := h.union_of_subset_Omega (subset_rfl : P.Omega ⊆ P.Omega)
  rwa [Set.union_eq_self_of_subset_left h.subset_Omega] at h1

/-- Prose after Def 2.16: "`A ∪ {φ}` atomizes `M` if and only if `φ ∈ Ω(M)`", on
theories: `φ ∈ Ω(M)` if and only if `A ∪ {φ}` has the positive theory of `M`. -/
theorem mem_Omega_iff_posTh_insert (h : Atomizes P A) (φ : Atom C) :
    φ ∈ P.Omega ↔ posTh P.T (insert φ A) = P.posTh := by
  rw [h.Omega_eq, h.posTh_eq]
  exact _root_.mem_Omega_iff_posTh_insert φ

/-- Prose after Def 2.16, "another possible rewrite of (AS3)":
`(t ≤_M s) ⟺ ¬∃φ((φ ∈ M) ∧ (φ < t) ∧ (φ ≮ s))`. -/
theorem le_iff_not_exists_omega_discriminates (h : Atomizes P A) (x y : M) :
    x ≤ y ↔ ¬ ∃ φ ∈ P.Omega, P.lo φ x ∧ ¬ P.lo φ y := by
  have hΩ := h.omega_atomizes
  obtain ⟨t, rfl⟩ := P.nu_surjective x
  obtain ⟨s, rfl⟩ := P.nu_surjective y
  rw [hΩ.as3 t s]
  constructor
  · rintro ho ⟨φ, hφ, h1, h2⟩
    exact h2 ((hΩ.lo_nu hφ s).mpr (ho φ hφ ((hΩ.lo_nu hφ t).mp h1)))
  · intro hne φ hφ hlo
    by_contra hn
    exact hne ⟨φ, hφ, (hΩ.lo_nu hφ t).mpr hlo,
      fun hc => hn ((hΩ.lo_nu hφ s).mp hc)⟩

end Atomizes

/-!
## Every atom is compatible with the freest semilattice
-/

/-- Every atom over `C` is compatible with `F_{C;T}(∅)`: a positive duple `(t, s)` of
`F_{C;T}(∅)` has `C(t) ⊆ C(s)` (Rem 2.11), so an atom lower than `t` is lower than `s`. This
is the step "if `t ≤ s`, that is, if `C(t) ⊆ C(s)`, then `(ψ_i < t) ⇒ (ψ_i < s)`" of the
proof of Prop 2.17. -/
theorem mem_Omega_Pfree (T : TermSet C) (φ : Atom C) : φ ∈ (Pfree T).Omega := by
  intro r hr hlo
  obtain ⟨h1, h2, hle⟩ := hr
  have hsub : r.1 ⊆ r.2 := hle
  exact Atom.loSet_mono hsub hlo

/-- `Ω(F_{C;T}(∅))` is the set of all atoms over `C`. -/
theorem Omega_Pfree_eq_univ (T : TermSet C) : (Pfree T).Omega = Set.univ :=
  Set.eq_univ_of_forall (mem_Omega_Pfree T)

/-- **Prop 2.17** · `\label{proposition:all_atoms_fit_freest}`: "If `A` is a set of atoms
that atomizes `F_{C;T}(∅)` and `{ψ_i | i ∈ I}` is any set of atoms, then
`A ∪ {ψ_i | i ∈ I}` is an atomization for `F_{C;T}(∅)`": every atom is compatible with
`F_{C;T}(∅)` (`mem_Omega_Pfree`), and compatible atoms can be added to an atomization. -/
theorem prop_2_17 (T : TermSet C) {A : Set (Atom C)} (h : Atomizes (Pfree T) A)
    (B : Set (Atom C)) : Atomizes (Pfree T) (A ∪ B) :=
  h.union_of_subset_Omega fun φ _ => mem_Omega_Pfree T φ

/-!
## The atomization of the freest semilattice by the atoms `ψ_c`
-/

/-- **Prop 2.18** · `\label{proposition:freest_admits_atomization}`:
`A = {ψ_c :< {c} ∣ c ∈ C}` atomizes `F_{C;T}(∅)`. Prose before it: the atomizations of the
freest semilattices "can be as small as `|C|`" (`Atom.single_injective`). -/
theorem prop_2_18 (T : TermSet C) :
    Atomizes (Pfree T) (Set.range (Atom.single : C → Atom C)) where
  as3 t s := by
    show t ≤ s ↔ atOrder (Set.range (Atom.single : C → Atom C))
      t.constants s.constants
    rw [Free.le_iff_constants_subset]
    constructor
    · intro hsub φ hφ hlo
      obtain ⟨c, rfl⟩ := hφ
      rw [Atom.single_loSet] at hlo ⊢
      exact hsub hlo
    · intro ho c hc
      have h1 := ho (Atom.single c) ⟨c, rfl⟩
        ((Atom.single_loSet c t.constants).mpr hc)
      exact (Atom.single_loSet c s.constants).mp h1
  as6 := by
    intro X hX
    obtain ⟨c, hc⟩ := T.nonempty_of_mem hX
    exact ⟨Atom.single c, ⟨c, rfl⟩, (Atom.single_loSet c X).mpr hc⟩

/-- Prose after Prop 2.17: "the set of all atoms defined over `C` would atomize
`F_{C;T}(∅)`"; by Prop 2.18 it does. -/
theorem univ_atomizes_Pfree (T : TermSet C) :
    Atomizes (Pfree T) (Set.univ : Set (Atom C)) := by
  have h := prop_2_17 T (prop_2_18 T) Set.univ
  rwa [Set.union_univ] at h

/-!
## Props 2.19 and 2.20
-/

namespace Presentation

variable (P : Presentation C M)

/-- **Prop 2.19 (1)** · `\label{proposition:atoms_and_freest_model}`:
`(F_{C;T}(∅) ⊨ (t ≤ s)) ⟹ M ⊨ (ν_M(t) ≤ ν_M(s))`, "an immediate consequence of `ν_M` being a
homomorphism". -/
theorem prop_2_19_1 {t s : Free P.T} (h : t ≤ s) : P.nu t ≤ P.nu s :=
  P.nu_mono h

end Presentation

namespace Atomizes

variable {P : Presentation C M} {A : Set (Atom C)}

/-- Prop 2.19 (2) for one atom: for `φ ∈ Ω(M)`, `M ⊨ φ < ν_M(t)` if and only if `C(t)`
meets `Uᶜ(φ)`. From Prop 2.14 (2) for an atomization containing `φ`: `A ∪ {φ}` atomizes `M`. -/
theorem lo_nu_of_mem_Omega (h : Atomizes P A) {φ : Atom C}
    (hφ : φ ∈ P.Omega) (t : Free P.T) :
    P.lo φ (P.nu t) ↔ φ.loSet t.constants := by
  have h' : Atomizes P (A ∪ {φ}) :=
    h.union_of_subset_Omega (Set.singleton_subset_iff.mpr hφ)
  exact h'.lo_nu (Set.mem_union_right A (Set.mem_singleton φ)) t

/-- (AS4f) for the atoms compatible with `M`: `φ < x ⊙ y ⟺ (φ < x) ∨ (φ < y)` for every
`φ ∈ Ω(M)`, through terms of values `x` and `y` (`lo_nu_of_mem_Omega`). -/
theorem lo_sup_of_mem_Omega (h : Atomizes P A) {φ : Atom C}
    (hφ : φ ∈ P.Omega) (x y : M) :
    P.lo φ (x ⊔ y) ↔ P.lo φ x ∨ P.lo φ y := by
  obtain ⟨t, rfl⟩ := P.nu_surjective x
  obtain ⟨s, rfl⟩ := P.nu_surjective y
  rw [← P.nu_sup, h.lo_nu_of_mem_Omega hφ, h.lo_nu_of_mem_Omega hφ,
    h.lo_nu_of_mem_Omega hφ, Free.constants_sup]
  exact Atom.loSet_union φ _ _

/-- **Prop 2.19 (2)** · `\label{proposition:atoms_and_freest_model}`:
`(φ ∈ M) ∧ (F_{C;T}(∅) ⊨ (φ < s)) ⟺ M ⊨ (φ < ν_M(s))`. On the right, `M` is "regarded as
atomized by `Ω(M)`", so `φ < ν_M(s)` is said of an atom of `Ω(M)`: the right side is
`φ ∈ Ω(M)` and `P.lo φ (ν_M(s))`.

`P.lo` is defined through a term of the given value. For an atom not compatible with `M` it
can depend on the term: over `C = {a, b}` with `ν{a} < ν{b} = ν{a,b}`, the atom `ψ_a` is
lower than the term `{a, b}` and not lower than the term `{b}`, which have the same value. -/
theorem prop_2_19_2 (h : Atomizes P A) (φ : Atom C) (s : Free P.T) :
    φ ∈ P.Omega ∧ Free.lo φ s ↔ φ ∈ P.Omega ∧ P.lo φ (P.nu s) := by
  constructor
  · rintro ⟨hφ, hlo⟩
    exact ⟨hφ, (h.lo_nu_of_mem_Omega hφ s).mpr hlo⟩
  · rintro ⟨hφ, hlo⟩
    exact ⟨hφ, (h.lo_nu_of_mem_Omega hφ s).mp hlo⟩

end Atomizes

/-- **Prop 2.20**: "Let `M` and `N` be two semilattices over a set of constants `C` with
respective terms `T` and `T′` and let `t, s ∈ T ∩ T′`. If an atom `φ` discriminates a duple
`(t, s)` in `M`, then either `φ ∉ N` or `φ` discriminates `(t, s)` in `N`." That `φ`
discriminates `(t, s)` in `M` reads: `φ ∈ Ω(M)`, `M ⊨ φ < ν_M(t)` and `M ⊭ φ < ν_M(s)`. As in
the paper, "the result follows from applying Proposition 2.19 (2) to `M` and to `N`"; `M` and
`N` are regarded as atomized, as in Prop 2.19. -/
theorem prop_2_20 {N : Type w} [SemilatticeSup N]
    {P : Presentation C M} {Q : Presentation C N} {A B : Set (Atom C)}
    (hM : Atomizes P A) (hN : Atomizes Q B) {φ : Atom C} {X Y : Set C}
    (hX : P.T.mem X) (hY : P.T.mem Y) (hX' : Q.T.mem X) (hY' : Q.T.mem Y)
    (hφ : φ ∈ P.Omega) (hlo : P.lo φ (P.nu ⟨X, hX⟩)) (hnlo : ¬ P.lo φ (P.nu ⟨Y, hY⟩)) :
    φ ∉ Q.Omega ∨ (Q.lo φ (Q.nu ⟨X, hX'⟩) ∧ ¬ Q.lo φ (Q.nu ⟨Y, hY'⟩)) := by
  by_cases hφN : φ ∈ Q.Omega
  · right
    have h1 : φ.loSet X := (hM.lo_nu_of_mem_Omega hφ ⟨X, hX⟩).mp hlo
    have h2 : ¬ φ.loSet Y := fun h => hnlo ((hM.lo_nu_of_mem_Omega hφ ⟨Y, hY⟩).mpr h)
    exact ⟨(hN.lo_nu_of_mem_Omega hφN ⟨X, hX'⟩).mpr h1,
      fun h => h2 ((hN.lo_nu_of_mem_Omega hφN ⟨Y, hY'⟩).mp h)⟩
  · exact Or.inl hφN

/-!
## The zero atom and the positive theory
-/

/-- Adding `⊖_C` does not change the positive theory: `⊖_C` "discriminates no duple, so
it is compatible with every semilattice over `C`" (prose after Prop 2.20). With
`spawns_insert_zero`, the carrier-free content of the first part of Prop 2.21. -/
theorem posTh_insert_zero [Nonempty C] (T : TermSet C) (A : Set (Atom C)) :
    posTh T (insert (Atom.zero C) A) = posTh T A :=
  (mem_Omega_iff_posTh_insert (Atom.zero C)).mp (zero_mem_Omega T A)

/-!
## Atomizations, compatible atoms and (AS6)
-/

/-- Proof of Prop 2.21: (AS6) "holds for `A` if and only if every constant is above some
atom of `A`, since every element is `ν(t)` for some `t ∈ T` and `t` contains a constant". -/
theorem spawns_iff_cover (T : TermSet C) (A : Set (Atom C)) :
    Spawns T A ↔ ∀ c : C, ∃ φ ∈ A, c ∈ φ.Uc := by
  constructor
  · intro hsp c
    obtain ⟨φ, hφ, hlo⟩ := hsp {c} (T.singleton_mem c)
    exact ⟨φ, hφ, (Atom.loSet_singleton φ c).mp hlo⟩
  · intro hcov X hX
    obtain ⟨c, hc⟩ := T.nonempty_of_mem hX
    obtain ⟨φ, hφ, hcU⟩ := hcov c
    exact ⟨φ, hφ, c, hc, hcU⟩

/-- `spawns_iff_cover` in the words of Prop 2.21: "the upper constant segments of the
atoms of `A` cover `C`". -/
theorem spawns_iff_biUnion_Uc_eq_univ (T : TermSet C) (A : Set (Atom C)) :
    Spawns T A ↔ (⋃ φ ∈ A, φ.Uc) = Set.univ := by
  rw [spawns_iff_cover, Set.eq_univ_iff_forall]
  constructor
  · intro h c
    obtain ⟨φ, hφ, hc⟩ := h c
    exact Set.mem_iUnion₂.mpr ⟨φ, hφ, hc⟩
  · intro h c
    obtain ⟨φ, hφ, hc⟩ := Set.mem_iUnion₂.mp (h c)
    exact ⟨φ, hφ, hc⟩

namespace Atomizes

variable {P : Presentation C M} {A : Set (Atom C)}

/-- Prose after Def 2.16: "`A ∪ {φ}` atomizes `M` if and only if `φ ∈ Ω(M)`", for an
atomization `A` of `M`. -/
theorem atomizes_insert_iff (h : Atomizes P A) (φ : Atom C) :
    Atomizes P (insert φ A) ↔ φ ∈ P.Omega := by
  constructor
  · intro h'
    exact h'.subset_Omega (Set.mem_insert φ A)
  · intro hφ
    rw [← Set.union_singleton]
    exact h.union_of_subset_Omega (Set.singleton_subset_iff.mpr hφ)

end Atomizes

/-- `B` atomizes `M` if and only if it satisfies (AS3) and the upper constant segments of
its atoms cover `C` ((AS6) in the form of Prop 2.21). -/
theorem atomizes_iff_as3_and_cover {P : Presentation C M} {B : Set (Atom C)} :
    Atomizes P B ↔
      (∀ t s : Free P.T, P.nu t ≤ P.nu s ↔ atOrder B t.constants s.constants) ∧
        ∀ c : C, ∃ φ ∈ B, c ∈ φ.Uc :=
  ⟨fun h => ⟨h.as3, (spawns_iff_cover P.T B).mp h.as6⟩,
   fun ⟨h3, h6⟩ => ⟨h3, (spawns_iff_cover P.T B).mpr h6⟩⟩
