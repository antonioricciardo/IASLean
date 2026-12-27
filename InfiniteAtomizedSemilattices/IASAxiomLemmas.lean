/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASAxiomLemmas.lean — (AS3b), and the order of an atomized semilattice and its lower atomic
segments (paper §2, Propositions 2.13 and 2.14).

Formalizes Prop 2.13 (the comparison of (AS3) with (AS3b)), Prop 2.14
(`proposition:atomizations_and_order`), parts (1)–(5), and the lower atomic segments
`L^a_M(x)` of a presented semilattice.

Design choices:
* Prop 2.13 is stated for a relation `le` on the elements of a semilattice, a relation `lo`
  between atoms and elements and a set `atoms`, as in the text before it: "`≤` may be
  regarded as a partial order on regular elements and atoms that is not a priori tied to
  `⊙`". Its hypothesis is (AS4f), which the proof derives first from (AS4)
  (`SpelledAxioms.as4f`); (AS4) itself is a statement about terms. That `≤` is a partial
  order enters as antisymmetry (`AxAntisymm`), in parts (1) and (3).
* Prop 2.14 (4) is stated, as in the paper, for terms `t_i ∈ T` whose union is a term, with
  `⊙ ν_M(t_i) = ν_M(∪ t_i)` proved first (`prop_2_14_4_isLUB`). It is not stated for an
  arbitrary least upper bound in `M` (Rem 2.12).
* Parts (2)–(5) are about an atomization (`Atomizes P A`) and the relation `φ < x` of the
  presented semilattice.
-/
module

public import InfiniteAtomizedSemilattices.IASPresentation

/-!
# IASLean §2 — Prop 2.13 and Prop 2.14

## Prop 2.13: (AS3) and (AS3b)
For a relation `le` on a semilattice `M`, a relation `lo` between atoms and elements, and a
set `atoms`:
* `AxAS3`, `AxAS3b`, `AxAS4f`, `AxAntisymm`, `Determined` — (AS3); (AS3b),
  `∀a∀b (a ≤ b ⟺ a ⊙ b = b)`; (AS4f) of Rem 2.12; the antisymmetry of `le`; and
  `∀a∀b (∀φ((φ<a) ⟺ (φ<b)) ⟹ a = b)`.
* `prop_2_13_1` — (AS3) implies (AS3b);
* `prop_2_13_2` — under the last condition, (AS3b) implies (AS3);
* `prop_2_13_3` — (AS3) implies the last condition;
* `SpelledAxioms.as4f` — the first step of the proof: (AS4) implies (AS4f).
* `rem_2_12_as4_of_as4f` — **Rem 2.12**: if every term is finite, (AS4f) implies (AS4).

## Lower atomic segments of a presented semilattice
* `Presentation.La P A x` — Def 2.10's `L^a_M(x)`: the atoms of `A` lower than `x : M`;
  `mem_La`, `La_subset_atoms`.
* `Atomizes.La_nu` — `P.La A (ν t) = La A C(t)`, the `La` of IASTheories.

## Prop 2.14
* `Presentation.prop_2_14_1` — `c ∈ C(t) ⟹ ν(c) ≤ ν(t)`;
* `Atomizes.prop_2_14_2` — `φ < ν(t) ⟺ ∃c ∈ C(t), φ < ν(c)` for `φ ∈ A`;
* `Atomizes.prop_2_14_3` — `a = ν(t) ⟹ L^a_M(a) = {φ ∈ A ∣ C(t) ∩ Uᶜ(φ) ≠ ∅}`;
* `Presentation.prop_2_14_4_isLUB`, `Atomizes.prop_2_14_4` — for terms `t_i` with
  `∪ t_i ∈ T`: `⊙ ν_M(t_i) = ν_M(∪ t_i)` and `L^a_M(⊙ ν_M(t_i)) = ∪ L^a_M(ν_M(t_i))`;
* `Atomizes.prop_2_14_5` — `a ≤ b ⟺ L^a_M(a) ⊆ L^a_M(b)`.

Also `La_iUnion`, and for two elements `Atomizes.lo_sup`, `Atomizes.La_sup`,
`Atomizes.eq_iff_La_eq`.
-/

@[expose] public section

universe u v

variable {C : Type u} {M : Type v} [SemilatticeSup M]

/-!
## `La` over arbitrary unions

IASTheories has `La_union` for two sets; Prop 2.14 (4) needs the form for an indexed family
(`Atom.loSet_iUnion`).
-/

/-- `La` of a union of sets of constants is the union of the `La` (for Prop 2.14 (4)). -/
theorem La_iUnion {ι : Sort*} (A : Set (Atom C)) (X : ι → Set C) :
    La A (⋃ i, X i) = ⋃ i, La A (X i) := by
  ext φ
  constructor
  · rintro ⟨hφ, hlo⟩
    obtain ⟨i, hi⟩ := (Atom.loSet_iUnion φ X).mp hlo
    exact Set.mem_iUnion.mpr ⟨i, hφ, hi⟩
  · intro hmem
    obtain ⟨i, hφ, hi⟩ := Set.mem_iUnion.mp hmem
    exact ⟨hφ, (Atom.loSet_iUnion φ X).mpr ⟨i, hi⟩⟩

/-!
## Prop 2.13: (AS3) and (AS3b)

The setting of the text before Prop 2.13: a semilattice `(M, ⊙)`, a relation `le` on its
elements and a relation `lo` between atoms and elements, related by the axioms below. `⊙` is
the `⊔` of `M`; the proofs use the stated axioms only.
-/

section Prop212

variable (le : M → M → Prop) (lo : Atom C → M → Prop) (atoms : Set (Atom C))

/-- (AS3) of Def 2.10: `a ≤ b ⟺ ¬∃φ((φ < a) ∧ (φ ≮ b))`, with `φ` ranging over `atoms`. -/
def AxAS3 : Prop := ∀ a b : M, le a b ↔ ¬ ∃ φ ∈ atoms, lo φ a ∧ ¬ lo φ b

/-- (AS3b): `∀a∀b (a ≤ b ⟺ a ⊙ b = b)`. -/
def AxAS3b : Prop := ∀ a b : M, le a b ↔ a ⊔ b = b

/-- (AS4f) of Rem 2.12: `∀φ∀a∀b (φ < a ⊙ b ⟺ (φ < a) ∨ (φ < b))`. It is the form in which
Prop 2.13 uses its hypothesis (AS4): the proof first shows that (AS4) implies (AS4f)
(`SpelledAxioms.as4f`). -/
def AxAS4f : Prop := ∀ φ ∈ atoms, ∀ a b : M, lo φ (a ⊔ b) ↔ lo φ a ∨ lo φ b

/-- The antisymmetry of `le`. In the text before Prop 2.13, `≤` is "a partial order on
regular elements and atoms that is not a priori tied to `⊙`"; the proof of Prop 2.13 uses its
antisymmetry in parts (1) and (3). -/
def AxAntisymm : Prop := ∀ a b : M, le a b → le b a → a = b

/-- The condition of Prop 2.13 (2) and (3): `∀a∀b (∀φ((φ<a) ⟺ (φ<b)) ⟹ (a = b))`. -/
def Determined : Prop := ∀ a b : M, (∀ φ ∈ atoms, lo φ a ↔ lo φ b) → a = b

/-- **Prop 2.13 (1)**: (AS3) implies (AS3b). From `a ≤ b` no atom discriminates `(a, b)`,
so `φ < a ⊙ b ⟺ φ < b` by (AS4f), whence `b ≤ a ⊙ b` and `a ⊙ b ≤ b` by (AS3), and
`a ⊙ b = b` by antisymmetry. Conversely `a ⊙ b = b` turns (AS4f) into
`(φ<a) ∨ (φ<b) ⟺ (φ<b)`, so no atom discriminates `(a, b)` and (AS3) gives `a ≤ b`. -/
theorem prop_2_13_1 (h4 : AxAS4f lo atoms) (hanti : AxAntisymm le)
    (h3 : AxAS3 le lo atoms) : AxAS3b le := by
  intro a b
  constructor
  · intro hab
    -- no atom of `atoms` discriminates (a, b)
    have himp : ∀ φ ∈ atoms, lo φ a → lo φ b := by
      intro φ hφ hla
      by_contra hnb
      exact ((h3 a b).mp hab) ⟨φ, hφ, hla, hnb⟩
    -- hence (φ < a ⊙ b) ⟺ (φ < b), via (AS4f)
    have hiff : ∀ φ ∈ atoms, lo φ (a ⊔ b) ↔ lo φ b := by
      intro φ hφ
      rw [h4 φ hφ a b]
      constructor
      · rintro (h | h)
        · exact himp φ hφ h
        · exact h
      · exact Or.inr
    -- (AS3) right-to-left, twice
    have h1 : le b (a ⊔ b) := (h3 b (a ⊔ b)).mpr (by
      rintro ⟨φ, hφ, hlb, hnab⟩
      exact hnab ((hiff φ hφ).mpr hlb))
    have h2 : le (a ⊔ b) b := (h3 (a ⊔ b) b).mpr (by
      rintro ⟨φ, hφ, hlab, hnb⟩
      exact hnb ((hiff φ hφ).mp hlab))
    exact hanti (a ⊔ b) b h2 h1
  · intro hab
    refine (h3 a b).mpr ?_
    rintro ⟨φ, hφ, hla, hnb⟩
    apply hnb
    have h1 : lo φ (a ⊔ b) := (h4 φ hφ a b).mpr (Or.inl hla)
    rwa [hab] at h1

/-- **Prop 2.13 (2)**: if `∀a∀b (∀φ((φ<a) ⟺ (φ<b)) ⟹ (a = b))`, then (AS3b) implies
(AS3). If `a ≤ b` then `a ⊙ b = b` and (AS4f) turns `φ < a` into `φ < b`. If no atom
discriminates `(a, b)` then `(φ < a ⊙ b) ⟺ (φ < b)` for every atom, so `a ⊙ b = b` by the
hypothesis, and `a ≤ b` by (AS3b). -/
theorem prop_2_13_2 (h4 : AxAS4f lo atoms) (hdet : Determined lo atoms)
    (h3b : AxAS3b le) : AxAS3 le lo atoms := by
  intro a b
  constructor
  · intro hab
    rintro ⟨φ, hφ, hla, hnb⟩
    apply hnb
    have h1 : lo φ (a ⊔ b) := (h4 φ hφ a b).mpr (Or.inl hla)
    rwa [(h3b a b).mp hab] at h1
  · intro hnd
    have himp : ∀ φ ∈ atoms, lo φ a → lo φ b := by
      intro φ hφ hla
      by_contra hnb
      exact hnd ⟨φ, hφ, hla, hnb⟩
    have heq : a ⊔ b = b := by
      apply hdet
      intro φ hφ
      rw [h4 φ hφ a b]
      constructor
      · rintro (h | h)
        · exact himp φ hφ h
        · exact h
      · exact Or.inr
    exact (h3b a b).mpr heq

/-- **Prop 2.13 (3)**: (AS3) implies `∀a∀b (∀φ((φ<a) ⟺ (φ<b)) ⟹ (a = b))`: (AS3) gives
`a ≤ b` and `b ≤ a`, and antisymmetry gives `a = b`. The hypothesis (AS4f) is not used in
this part. -/
theorem prop_2_13_3 (_h4 : AxAS4f lo atoms) (hanti : AxAntisymm le)
    (h3 : AxAS3 le lo atoms) : Determined lo atoms := by
  intro a b hab
  have h1 : le a b := (h3 a b).mpr (by
    rintro ⟨φ, hφ, hla, hnb⟩
    exact hnb ((hab φ hφ).mp hla))
  have h2 : le b a := (h3 b a).mpr (by
    rintro ⟨φ, hφ, hlb, hna⟩
    exact hna ((hab φ hφ).mpr hlb))
  exact hanti a b h1 h2

end Prop212

/-! ## Prop 2.13, first step: (AS4) implies (AS4f) -/

/-- **Prop 2.13**, first step of the proof: "(AS4) implies (AS4f)". For `a = ν_M(t)` and
`b = ν_M(s)`, `t ∪ s ∈ T` and `ν_M(t ∪ s) = a ⊙ b`; by (AS4), `φ < a ⊙ b` if and only if
`φ < ν_M(c)` for some `c ∈ C(t) ∪ C(s)`, that is, if and only if `φ < a` or `φ < b`. So
the hypothesis `AxAS4f` of `prop_2_13_1`, `prop_2_13_2`, `prop_2_13_3` holds for every
relation satisfying the axioms of Def 2.10. -/
theorem SpelledAxioms.as4f {P : Presentation C M} {A : Set (Atom C)}
    {lo : Atom C → M → Prop} (h : SpelledAxioms P A lo) : AxAS4f lo A := by
  intro φ hφ a b
  obtain ⟨t, rfl⟩ := P.nu_surjective a
  obtain ⟨s, rfl⟩ := P.nu_surjective b
  rw [← P.nu_sup, h.as4 φ hφ (t ⊔ s), h.as4 φ hφ t, h.as4 φ hφ s]
  constructor
  · rintro ⟨c, hc, hlo⟩
    have hc' : c ∈ t.constants ∪ s.constants := hc
    rcases hc' with hc' | hc'
    · exact Or.inl ⟨c, hc', hlo⟩
    · exact Or.inr ⟨c, hc', hlo⟩
  · rintro (⟨c, hc, hlo⟩ | ⟨c, hc, hlo⟩)
    · exact ⟨c, Or.inl hc, hlo⟩
    · exact ⟨c, Or.inr hc, hlo⟩

/-- **Rem 2.12**: "Both formulations are equivalent when every term of `T` is finite, in
particular in the finite case, since (AS4) then follows from applying (AS4f) finitely many
times." If every term of `T` is finite, a relation satisfying (AS4f) satisfies (AS4); the
other implication is `SpelledAxioms.as4f`. The induction is on the finite set of constants
of the term. -/
theorem rem_2_12_as4_of_as4f {P : Presentation C M} (hfin : P.T.IsFinitary)
    {A : Set (Atom C)} {lo : Atom C → M → Prop} (h4 : AxAS4f lo A) :
    ∀ φ ∈ A, ∀ t : Free P.T,
      lo φ (P.nu t) ↔ ∃ c ∈ t.constants, lo φ (P.constM c) := by
  intro φ hφ
  have key : ∀ f : Finset C, ∀ hf : P.T.mem (↑f : Set C),
      lo φ (P.nu ⟨↑f, hf⟩) ↔ ∃ c ∈ f, lo φ (P.constM c) := by
    intro f
    induction f using Finset.cons_induction with
    | empty =>
      intro hf
      exact absurd (P.T.nonempty_of_mem hf) (by simp)
    | cons a s ha ih =>
      intro hf
      rcases s.eq_empty_or_nonempty with rfl | hs
      · -- a term with one constant
        have h1 : (⟨↑(Finset.cons a ∅ ha), hf⟩ : Free P.T) = Free.const P.T a :=
          Subtype.ext (by simp [Free.const])
        rw [h1, P.nu_const]
        simp
      · -- one application of (AS4f)
        have hs' : P.T.mem (↑s : Set C) := P.T.mem_coe s hs
        have h1 : (⟨↑(Finset.cons a s ha), hf⟩ : Free P.T)
            = Free.const P.T a ⊔ ⟨↑s, hs'⟩ :=
          Subtype.ext (by
            show (↑(Finset.cons a s ha) : Set C) = {a} ∪ (↑s : Set C)
            rw [Finset.coe_cons, Set.insert_eq])
        rw [h1, P.nu_sup, P.nu_const, h4 φ hφ, ih hs']
        simp [Finset.mem_cons]
  intro t
  have hf : t.constants.Finite := hfin _ t.2
  have hmem : P.T.mem (↑hf.toFinset : Set C) := by
    rw [hf.coe_toFinset]; exact t.2
  have ht : (⟨↑hf.toFinset, hmem⟩ : Free P.T) = t := Subtype.ext hf.coe_toFinset
  have h := key hf.toFinset hmem
  rw [ht] at h
  rw [h]
  constructor
  · rintro ⟨c, hc, hlo⟩
    exact ⟨c, hf.mem_toFinset.mp hc, hlo⟩
  · rintro ⟨c, hc, hlo⟩
    exact ⟨c, hf.mem_toFinset.mpr hc, hlo⟩

/-!
## Lower atomic segments of a presented semilattice (Def 2.10)
-/

namespace Presentation

variable (P : Presentation C M)

/-- **Def 2.10**: the lower atomic segment `L^a_M(x)` of an element `x` of the presented
semilattice: the atoms of `A` lower than `x`. `Atomizes.La_nu` identifies it with the `La` of
IASTheories. -/
def La (A : Set (Atom C)) (x : M) : Set (Atom C) :=
  {φ | φ ∈ A ∧ P.lo φ x}

theorem mem_La {A : Set (Atom C)} {x : M} {φ : Atom C} :
    φ ∈ P.La A x ↔ φ ∈ A ∧ P.lo φ x := Iff.rfl

theorem La_subset_atoms (A : Set (Atom C)) (x : M) : P.La A x ⊆ A :=
  fun _ h => h.1

/-- **Prop 2.14 (1)** · `\label{proposition:atomizations_and_order}`:
`c ∈ C(t) ⟹ ν_M(c) ≤ ν_M(t)`. As in the paper: "since `c ∈ C(t)`, `t = t ⊙ c`. The result
then follows from the fact that `ν_M` is a homomorphism". -/
theorem prop_2_14_1 (t : Free P.T) {c : C} (hc : c ∈ t.constants) :
    P.constM c ≤ P.nu t := by
  -- c ∈ C(t) gives t ⊙ c = t (join is union; {c} ⊆ C(t))
  have ht : t ⊔ Free.const P.T c = t := by
    apply Subtype.ext
    show (t : Set C) ∪ {c} = (t : Set C)
    rw [Set.union_singleton]
    exact Set.insert_eq_self.mpr hc
  -- ν is a homomorphism: ν t ⊔ ν c = ν t, i.e. ν c ≤ ν t
  have h2 := P.nu_sup t (Free.const P.T c)
  rw [ht] at h2
  exact sup_eq_left.mp h2.symm

/-- Prop 2.14 (4), first part, as in its proof: for terms `t_i ∈ T` whose union `t` is a
term, `ν_M(t)` is the least upper bound of the `ν_M(t_i)`, since "any upper bound of all the
`ν_M(t_i)` is an upper bound of all the constants in `C(t)`". Under its number:
`prop_2_14_4_isLUB`. -/
theorem nu_iUnion_isLUB {ι : Sort*} (f : ι → Free P.T)
    (hU : P.T.mem (⋃ i, ((f i : Set C)))) :
    IsLUB (Set.range fun i => P.nu (f i)) (P.nu ⟨⋃ i, ((f i : Set C)), hU⟩) := by
  constructor
  · -- every ν (f i) is below ν of the union term
    rintro x ⟨i, rfl⟩
    exact P.nu_mono (Free.le_def.mpr (Set.subset_iUnion (fun j => ((f j : Set C))) i))
  · -- any upper bound of the family bounds every constant of the union term
    intro u hu
    refine (P.isLUB_constM_image ⟨⋃ i, ((f i : Set C)), hU⟩).2 ?_
    rintro x ⟨c, hc, rfl⟩
    have hc' : c ∈ ⋃ i, ((f i : Set C)) := hc
    obtain ⟨i, hci⟩ := Set.mem_iUnion.mp hc'
    exact le_trans (P.prop_2_14_1 (f i) hci) (hu ⟨i, rfl⟩)

/-- **Prop 2.14 (4)**, first part · `\label{proposition:atomizations_and_order}`:
`⊙_{i∈I} ν_M(t_i) = ν_M(∪_{i∈I} t_i)` when `∪_{i∈I} t_i ∈ T`, as an `IsLUB` statement. The
second part is `Atomizes.prop_2_14_4`. -/
theorem prop_2_14_4_isLUB {ι : Sort*} (f : ι → Free P.T)
    (hU : P.T.mem (⋃ i, ((f i : Set C)))) :
    IsLUB (Set.range fun i => P.nu (f i)) (P.nu ⟨⋃ i, ((f i : Set C)), hU⟩) :=
  P.nu_iUnion_isLUB f hU

end Presentation

/-!
## Prop 2.14 (2)–(5)
-/

namespace Atomizes

variable {P : Presentation C M} {A : Set (Atom C)}

/-- If `A` atomizes `M`, `L^a_M(ν_M(t))` is the `La` of IASTheories on `C(t)`. -/
theorem La_nu (h : Atomizes P A) (t : Free P.T) :
    P.La A (P.nu t) = La A t.constants := by
  ext φ
  constructor
  · rintro ⟨hφ, hlo⟩
    exact ⟨hφ, (h.lo_nu hφ t).mp hlo⟩
  · rintro ⟨hφ, hlo⟩
    exact ⟨hφ, (h.lo_nu hφ t).mpr hlo⟩

/-- **Prop 2.14 (2)** · `\label{proposition:atomizations_and_order}`: for an atom `φ` of
the atomization, `φ < ν_M(t) ⟺ ∃c ((c ∈ C(t)) ∧ (φ < ν_M(c)))`. -/
theorem prop_2_14_2 (h : Atomizes P A) {φ : Atom C} (hφ : φ ∈ A)
    (t : Free P.T) :
    P.lo φ (P.nu t) ↔ ∃ c ∈ t.constants, P.lo φ (P.constM c) := by
  constructor
  · -- (AS4): firing on ν t is firing on one of its constants
    intro hlo
    rw [h.lo_nu hφ] at hlo
    obtain ⟨c, hc, hcU⟩ := hlo
    exact ⟨c, hc, (h.lo_constM hφ c).mpr hcU⟩
  · -- (1) + transitivity: φ < ν(c) ≤ ν(t)
    rintro ⟨c, hc, hcl⟩
    exact h.spelledAxioms.extends_le φ hφ _ _ hcl (P.prop_2_14_1 t hc)

/-- **Prop 2.14 (3)** · `\label{proposition:atomizations_and_order}`: if `a = ν_M(t)`,
`L^a_M(a) = {φ an atom of M ∣ C(t) ∩ Uᶜ(φ) ≠ ∅}`, the atoms of `M` being those of the
atomization `A`. -/
theorem prop_2_14_3 (h : Atomizes P A) {a : M} {t : Free P.T}
    (ha : a = P.nu t) :
    P.La A a = {φ | φ ∈ A ∧ (t.constants ∩ φ.Uc).Nonempty} := by
  subst ha
  rw [h.La_nu]
  rfl

/-- **Prop 2.14 (4)**, second part · `\label{proposition:atomizations_and_order}`:
`L^a_M(⊙_{i∈I} ν_M(t_i)) = ∪_{i∈I} L^a_M(ν_M(t_i))` for terms `t_i ∈ T` with `∪ t_i ∈ T`; the
join is `ν_M` of the union (`prop_2_14_4_isLUB`). -/
theorem prop_2_14_4 (h : Atomizes P A) {ι : Sort*} (f : ι → Free P.T)
    (hU : P.T.mem (⋃ i, ((f i : Set C)))) :
    P.La A (P.nu ⟨⋃ i, ((f i : Set C)), hU⟩) = ⋃ i, P.La A (P.nu (f i)) := by
  rw [h.La_nu]
  show La A (⋃ i, ((f i : Set C))) = _
  rw [La_iUnion]
  exact Set.iUnion_congr fun i => (h.La_nu (f i)).symm

/-- **Prop 2.14 (5)** · `\label{proposition:atomizations_and_order}`:
`a ≤ b ⟺ L^a_M(a) ⊆ L^a_M(b)`. -/
theorem prop_2_14_5 (h : Atomizes P A) (a b : M) :
    a ≤ b ↔ P.La A a ⊆ P.La A b := by
  obtain ⟨t, rfl⟩ := P.nu_surjective a
  obtain ⟨s, rfl⟩ := P.nu_surjective b
  rw [h.as3 t s, h.La_nu t, h.La_nu s]
  exact atOrder_iff_La_subset A t.constants s.constants

/-!
### For two elements
-/

/-- (AS4f) for the atoms of an atomization: `φ < x ⊙ y ⟺ (φ < x) ∨ (φ < y)`. -/
theorem lo_sup (h : Atomizes P A) {φ : Atom C} (hφ : φ ∈ A) (x y : M) :
    P.lo φ (x ⊔ y) ↔ P.lo φ x ∨ P.lo φ y := by
  obtain ⟨t, rfl⟩ := P.nu_surjective x
  obtain ⟨s, rfl⟩ := P.nu_surjective y
  rw [← P.nu_sup, h.lo_nu hφ, h.lo_nu hφ, h.lo_nu hφ]
  exact Atom.loSet_union φ t.constants s.constants

/-- `L^a_M(x ⊙ y) = L^a_M(x) ∪ L^a_M(y)`, from Prop 2.14 (4). -/
theorem La_sup (h : Atomizes P A) (x y : M) :
    P.La A (x ⊔ y) = P.La A x ∪ P.La A y := by
  ext φ
  constructor
  · rintro ⟨hφ, hlo⟩
    rcases (h.lo_sup hφ x y).mp hlo with h1 | h1
    · exact Or.inl ⟨hφ, h1⟩
    · exact Or.inr ⟨hφ, h1⟩
  · rintro (⟨hφ, h1⟩ | ⟨hφ, h1⟩)
    · exact ⟨hφ, (h.lo_sup hφ x y).mpr (Or.inl h1)⟩
    · exact ⟨hφ, (h.lo_sup hφ x y).mpr (Or.inr h1)⟩

/-- `a = b` if and only if `L^a_M(a) = L^a_M(b)`, from Prop 2.14 (5). -/
theorem eq_iff_La_eq (h : Atomizes P A) (a b : M) :
    a = b ↔ P.La A a = P.La A b := by
  rw [le_antisymm_iff, h.prop_2_14_5 a b, h.prop_2_14_5 b a,
    ← Set.Subset.antisymm_iff]

end Atomizes
