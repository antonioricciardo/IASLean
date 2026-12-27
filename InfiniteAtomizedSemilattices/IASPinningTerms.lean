/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASPinningTerms.lean — unions of atoms and the pinning term (paper §4).

Formalizes "`φ` is a union of atoms of `W` different from `φ`" (Prop 4.1, Def 4.7:
`Reducible φ W`), "a union of atoms of `W`" (`IsJoinOfAtoms`), and "the pinning term exists"
of Def 4.2 (`FullPinMem`). It proves the carrier-free forms of Prop 4.1, Thm 4.3 and
Prop 4.5, and the part of Thm 4.6 about (AS3). The statements for a presented semilattice
are in IASRemovability (Prop 4.1, Thm 4.6) and IASPinned (Thm 4.3, Prop 4.5).

Design choices:
* The pinning term `T_φ = ⊙{c : c ∈ C ∖ Uᶜ(φ)}` is the set of constants `φ.Ucᶜ`, and the
  pinning duples of `φ` are `({c}, φ.Ucᶜ)`, `c ∈ Uᶜ(φ)`.
* A union of atoms is the atom whose upper constant segment is the union of theirs (their
  join, Def 3.2), so `Reducible` is stated on `Uᶜ`; `reducible_iff_sJoin` relates it to
  `Atom.sJoin`.
* "`A ∖ {φ}` and `A ∪ {φ}` both atomize `M`" is stated here as two equalities of positive
  theories, with (AS6) as separate `Spawns` clauses (`atomizes_iff_posTh_eq` relates the two
  forms).
* `RemovabilityCriterion T A φ` is the first condition of Thm 4.6.
  `posTh_diff_insert_iff_criterion` is the part of its proof about (AS3); (AS6) for
  `A ∖ {φ}` is `spawns_diff_of_criterion`, under a hypothesis equivalent to `φ ≠ ⊖_C`.
* `thm_4_3_theory` carries `hne : φ.Ucᶜ.Nonempty`, that is, `φ ≠ ⊖_C`: on theories alone the
  statement fails for `⊖_C` (the case `φ = ⊖_C` of the proof of Thm 4.3 uses (AS6)).

Choice: none. In `removable_iff_reducible_of_fullPinMem` the paper's atoms `ψ_c` (proof of
Thm 4.3) are replaced by the set `{ψ ∈ A | ψ ≠ φ ∧ Uᶜ(ψ) ⊆ Uᶜ(φ)}`; likewise in
`prop_4_5_theory`.
-/
module

public import InfiniteAtomizedSemilattices.IASAtomJoin

/-!
# IASLean §4 — unions of atoms and the pinning term

* `Reducible φ W` — "`φ` is a union of atoms of `W` different from `φ`" (Prop 4.1; with
  `W = Ω(M)`, "redundant with `M`", Def 4.7), and `IsJoinOfAtoms φ W`, "a union of atoms of
  `W`"; `Reducible.exists_component`, `reducible_iff_sJoin`, `Reducible.mem_Omega` (Lem 4.8
  for redundant atoms).
* `prop_4_1_theory` — **Prop 4.1**, first statement, carrier-free.
* `FullPinMem T φ` — **Def 4.2**: the pinning term `T_φ` exists; `discriminates_pinning`,
  `fullPinMem_of_isComplete`, `fullPinMem_of_finite_of_nonempty`.
* `removable_iff_reducible_of_fullPinMem`, `thm_4_3_theory` — **Thm 4.3**, carrier-free;
  `prop_4_5_theory` — **Prop 4.5**, carrier-free.
* `RemovabilityCriterion`, `posTh_diff_insert_iff_criterion`, `spawns_diff_of_criterion` —
  the first condition of **Thm 4.6** and the two parts of its proof.
-/

@[expose] public section

universe u

variable {C : Type u}

/-!
## Defs 2.1 and 2.2 for a set of terms

`TermSet.IsComplete` and `TermSet.IsFinitary` (IASBasic) are the hypotheses "complete" and
"finitely generated" of §4, whose opening says: "whenever we say that a semilattice `M` over
a set of constants `C` is finitely generated, we are assuming that its set of terms `T` is
the set of finite subsets of `C`", and "whenever we say that `M` is complete, we are assuming
that its set of terms `T` is the set of all non-empty subsets of `C`".
-/

/-!
## `φ < t` is monotone in the atom

`Atom.loSet_mono` (IASAtoms) is monotonicity in the set of constants. The lemma below is
monotonicity in the atom: an atom whose upper constant segment contains that of another is
lower than whatever the other is lower than. Its contrapositive is the step "because the
upper constant segment of `ϕ` is a subset of that of `φ`, then `ϕ ≮ r_R`" of the proof of
Prop 4.1.
-/

namespace Atom

/-- `φ < t` is monotone in the atom: if `Uᶜ(φ) ⊆ Uᶜ(ψ)` and `φ < t`, then `ψ < t`. -/
theorem loSet_mono_Uc {φ ψ : Atom C} (h : φ.Uc ⊆ ψ.Uc) {X : Set C}
    (hlo : φ.loSet X) : ψ.loSet X := by
  obtain ⟨c, hcX, hcU⟩ := hlo
  exact ⟨c, hcX, h hcU⟩

end Atom

/-! ## Membership in `W ∖ {φ}`

Small lemmas to build and take apart memberships `ψ ∈ W \ {φ}`, used throughout §4. -/

/-- `ψ ∈ W` and `ψ ≠ φ` give `ψ ∈ W ∖ {φ}`. -/
theorem mem_diff_singleton_of_ne {α : Type*} {W : Set α} {a b : α}
    (haW : a ∈ W) (hne : a ≠ b) : a ∈ W \ {b} :=
  ⟨haW, fun hEq => hne (Set.mem_singleton_iff.mp hEq)⟩

/-- `ψ ∈ W ∖ {φ}` gives `ψ ≠ φ`. -/
theorem ne_of_mem_diff_singleton {α : Type*} {W : Set α} {a b : α}
    (h : a ∈ W \ {b}) : a ≠ b :=
  fun hEq => h.2 (Set.mem_singleton_iff.mpr hEq)

/-- `ψ ∈ W ∖ {φ}` gives `ψ ∈ W`. -/
theorem mem_of_mem_diff_singleton {α : Type*} {W : Set α} {a b : α}
    (h : a ∈ W \ {b}) : a ∈ W :=
  h.1

/-!
## Unions of atoms

"`φ` is a union of atoms of `W` different from `φ`" (Prop 4.1, Thm 4.3, Prop 4.5, Def 4.7).
The union of atoms is their join `▽`, whose upper constant segment is the union of theirs
(Def 3.2), so the predicate is stated on `Uᶜ`; `reducible_iff_sJoin` relates it to
`Atom.sJoin`.
-/

/-- `φ` is *a union of atoms of `W` different from `φ`* (Prop 4.1, Thm 4.3, Prop 4.5):
`Uᶜ(φ)` is the union of the upper constant segments of a set of atoms of `W ∖ {φ}`. With
`W = Ω(M)` this is "`φ` is redundant with `M`" (Def 4.7; `RedundantM`, IASRedundancy).
`φ ∈ W` is not required. -/
def Reducible (φ : Atom C) (W : Set (Atom C)) : Prop :=
  ∃ S ⊆ W \ {φ}, φ.Uc = ⋃ ψ ∈ S, ψ.Uc

/-- `φ` is *a union of atoms of `W`*, `φ` itself allowed: "every atom of `A` is a union
of atoms of `B`" (Prop 4.1), "every atom of `M` is a join of atoms non-redundant with `M`"
(§4, opening). -/
def IsJoinOfAtoms (φ : Atom C) (W : Set (Atom C)) : Prop :=
  ∃ S ⊆ W, φ.Uc = ⋃ ψ ∈ S, ψ.Uc

/-- A set of atoms whose union is an atom is non-empty ((AS1)). -/
theorem nonempty_of_Uc_eq_biUnion {φ : Atom C} {S : Set (Atom C)}
    (hUc : φ.Uc = ⋃ ψ ∈ S, ψ.Uc) : S.Nonempty := by
  obtain ⟨c, hc⟩ := φ.Uc_nonempty
  rw [hUc] at hc
  obtain ⟨ψ, hψS, -⟩ := Set.mem_iUnion₂.mp hc
  exact ⟨ψ, hψS⟩

/-- A union of atoms of `W` different from `φ` is a union of atoms of any `W′ ⊇ W`
different from `φ`. -/
theorem Reducible.mono {φ : Atom C} {W W' : Set (Atom C)}
    (h : Reducible φ W) (hWW' : W ⊆ W') : Reducible φ W' := by
  obtain ⟨S, hSsub, hUc⟩ := h
  refine ⟨S, ?_, hUc⟩
  rintro ψ hψ
  obtain ⟨hψW, hψne⟩ := hSsub hψ
  exact ⟨hWW' hψW, hψne⟩

/-- If `φ` is a union of atoms of `W` different from `φ`, every constant of `Uᶜ(φ)` is
in the upper constant segment of an atom `ψ ∈ W`, `ψ ≠ φ`, with `Uᶜ(ψ) ⊊ Uᶜ(φ)` (proof of
Prop 4.11 (1): "`Uᶜ(ψ_i) ⊊ Uᶜ(φ)`"). -/
theorem Reducible.exists_component {φ : Atom C} {W : Set (Atom C)}
    (h : Reducible φ W) {c : C} (hc : c ∈ φ.Uc) :
    ∃ ψ ∈ W, ψ ≠ φ ∧ ψ.Uc ⊂ φ.Uc ∧ c ∈ ψ.Uc := by
  obtain ⟨S, hSsub, hUc⟩ := h
  have hc' := hc
  rw [hUc] at hc'
  obtain ⟨ψ, hψS, hcψ⟩ := Set.mem_iUnion₂.mp hc'
  have hψW : ψ ∈ W := mem_of_mem_diff_singleton (hSsub hψS)
  have hψne : ψ ≠ φ := ne_of_mem_diff_singleton (hSsub hψS)
  have hsub : ψ.Uc ⊆ φ.Uc := by
    intro d hd
    rw [hUc]
    exact Set.mem_biUnion hψS hd
  have hUcne : ψ.Uc ≠ φ.Uc := fun hEq => hψne (Atom.ext hEq)
  exact ⟨ψ, hψW, hψne, Set.ssubset_iff_subset_ne.mpr ⟨hsub, hUcne⟩, hcψ⟩

/-- A union of atoms of `W` different from `φ` is a union of atoms of `W`. -/
theorem Reducible.isJoinOf {φ : Atom C} {W : Set (Atom C)}
    (h : Reducible φ W) : IsJoinOfAtoms φ W := by
  obtain ⟨S, hSsub, hUc⟩ := h
  refine ⟨S, ?_, hUc⟩
  intro ψ hψ
  exact mem_of_mem_diff_singleton (hSsub hψ)

/-- An atom of `W` is a union of atoms of `W`. -/
theorem isJoinOf_self_of_mem {φ : Atom C} {W : Set (Atom C)} (hφ : φ ∈ W) :
    IsJoinOfAtoms φ W := by
  refine ⟨{φ}, ?_, ?_⟩
  · intro ψ hψ
    have hEq : ψ = φ := Set.mem_singleton_iff.mp hψ
    rw [hEq]
    exact hφ
  · apply Set.Subset.antisymm
    · intro c hc
      exact Set.mem_biUnion (Set.mem_singleton_iff.mpr rfl) hc
    · intro c hc
      obtain ⟨ψ, hψ, hcψ⟩ := Set.mem_iUnion₂.mp hc
      have hEq : ψ = φ := Set.mem_singleton_iff.mp hψ
      rw [← hEq]
      exact hcψ

/-- `φ` is a union of atoms of `W` different from `φ` if and only if `φ = ▽_{ψ∈S} ψ`
for a non-empty set `S` of atoms of `W` different from `φ` (`Atom.sJoin`, Def 3.2). -/
theorem reducible_iff_sJoin (φ : Atom C) (W : Set (Atom C)) :
    Reducible φ W ↔
      ∃ S : Set (Atom C), ∃ hS : S.Nonempty,
        S ⊆ W \ {φ} ∧ φ = Atom.sJoin S hS := by
  constructor
  · rintro ⟨S, hSsub, hUc⟩
    refine ⟨S, nonempty_of_Uc_eq_biUnion hUc, hSsub, ?_⟩
    apply Atom.ext
    rw [Atom.sJoin_Uc]
    exact hUc
  · rintro ⟨S, hSne, hSsub, hEq⟩
    refine ⟨S, hSsub, ?_⟩
    rw [hEq, Atom.sJoin_Uc]

/-- **Lem 4.8**, for a redundant atom, carrier-free: "`φ` is a union of atoms of `Ω(M)`
and thus, by Corollary 3.4, it is an element of `Ω(M)`". -/
theorem Reducible.mem_Omega {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (h : Reducible φ (Omega T A)) : φ ∈ Omega T A := by
  obtain ⟨S, hSsub, hUc⟩ := h
  have hSne : S.Nonempty := nonempty_of_Uc_eq_biUnion hUc
  have hφeq : φ = Atom.sJoin S hSne := by
    apply Atom.ext
    rw [Atom.sJoin_Uc]
    exact hUc
  rw [hφeq]
  refine _root_.mem_Omega.mpr (cor_3_4_sJoin hSne ?_)
  intro ψ hψS
  exact _root_.mem_Omega.mp (mem_of_mem_diff_singleton (hSsub hψS))

/-!
## Prop 4.1, first statement — a union of atoms of `A` can be removed and added
-/

/-- **Prop 4.1** · `\label{proposition:atom_join_right_to_left}`, first statement,
carrier-free: "if an atom `φ` is a union of atoms of `A` different from `φ`, both `A ∖ {φ}`
and `A ∪ {φ}` atomize `M`": both have the positive theory of `A`, and `A ∖ {φ}` satisfies
(AS6) if `A` does.

As in the paper: for a duple `r` discriminated by `φ` there is `c ∈ C(r_L)` with `φ < c` and
an atom `ϕ` of the union with `ϕ < c`, and "because the upper constant segment of `ϕ` is a
subset of that of `φ`, then `ϕ ≮ r_R`"; so `ϕ` discriminates `r`. (AS6) "holds for
`A ∖ {φ}`, since every constant in `Uᶜ(φ)` is in the upper constant segment of some atom of
`S`". -/
theorem prop_4_1_theory {A : Set (Atom C)} {φ : Atom C}
    (hU : Reducible φ A) (T : TermSet C) :
    posTh T (A \ {φ}) = posTh T A ∧ posTh T (insert φ A) = posTh T A ∧
      (Spawns T A → Spawns T (A \ {φ})) := by
  refine ⟨?_, ?_, ?_⟩
  · -- removal: posTh T (A ∖ {φ}) = posTh T A
    apply Set.Subset.antisymm
    · rintro r ⟨hdup, hord⟩
      refine ⟨hdup, ?_⟩
      intro ψ hψA hlo
      by_cases hψφ : ψ = φ
      · -- ψ = φ: transfer firing through a component (paper's c-argument)
        rw [hψφ] at hlo ⊢
        obtain ⟨c, hcr, hcU⟩ := hlo
        obtain ⟨χ, hχA, hχne, hχss, hcχ⟩ := hU.exists_component hcU
        have hχlo : χ.loSet r.1 := ⟨c, hcr, hcχ⟩
        exact Atom.loSet_mono_Uc (Set.ssubset_iff_subset_ne.mp hχss).1
          (hord χ (mem_diff_singleton_of_ne hχA hχne) hχlo)
      · exact hord ψ (mem_diff_singleton_of_ne hψA hψφ) hlo
    · exact posTh_anti Set.sdiff_subset T
  · -- insertion: φ is a union of Ω-atoms, hence compatible
    exact (mem_Omega_iff_posTh_insert φ).mp
      ((hU.mono (subset_Omega T A)).mem_Omega)
  · -- Spawns transfer
    intro hsp X hX
    obtain ⟨ψ, hψA, hψlo⟩ := hsp X hX
    by_cases hψφ : ψ = φ
    · rw [hψφ] at hψlo
      obtain ⟨c, hcX, hcU⟩ := hψlo
      obtain ⟨χ, hχA, hχne, -, hcχ⟩ := hU.exists_component hcU
      exact ⟨χ, mem_diff_singleton_of_ne hχA hχne, c, hcX, hcχ⟩
    · exact ⟨ψ, mem_diff_singleton_of_ne hψA hψφ, hψlo⟩

/-!
## Def 4.2 — the pinning term exists
-/

/-- **Def 4.2**: "the pinning term exists for `M`": the pinning term
`T_φ = ⊙{c : c ∈ C ∖ Uᶜ(φ)}`, as the set of constants `φ.Ucᶜ`, is a term of `T`. This forces
`φ ≠ ⊖_C`, as Def 4.2 requires: terms are non-empty. The pinning duples of `φ` are
`({c}, φ.Ucᶜ)`, `c ∈ Uᶜ(φ)`. "A term `s ∈ T` pins `φ`" (prose after Def 4.2) is
`Presentation.Pins` (IASPinned). -/
def FullPinMem (T : TermSet C) (φ : Atom C) : Prop := T.mem φ.Ucᶜ

/-- Proof of Thm 4.3: "`φ` discriminates the pinning duple `(c, T_φ)`. In fact, it does
so for every `c ∈ Uᶜ(φ)`". -/
theorem discriminates_pinning {φ : Atom C} {c : C} (hc : c ∈ φ.Uc) :
    Discriminates φ ({c}, φ.Ucᶜ) := by
  refine ⟨(Atom.loSet_singleton φ c).mpr hc, ?_⟩
  rintro ⟨d, hdc, hdU⟩
  exact hdc hdU

/-- Prose after Def 4.2: pinning terms "always exist in complete semilattices": if `T` is
complete, `T_φ ∈ T` for every `φ ≠ ⊖_C`. -/
theorem fullPinMem_of_isComplete {T : TermSet C} (hT : T.IsComplete)
    {φ : Atom C} (hne : φ.Ucᶜ.Nonempty) : FullPinMem T φ :=
  hT φ.Ucᶜ hne

/-- The pinning term of a cofinite atom `φ ≠ ⊖_C` (Def 4.14) is a term of every set of
terms (proof of Prop 4.37 (1)). -/
theorem fullPinMem_of_finite_of_nonempty (T : TermSet C) {φ : Atom C}
    (hfin : φ.Ucᶜ.Finite) (hne : φ.Ucᶜ.Nonempty) : FullPinMem T φ :=
  T.mem_of_finite_of_nonempty hfin hne

/-- `T_{⊖_C}` is not a term: Def 4.2 is for `φ ≠ ⊖_C`. -/
theorem not_fullPinMem_zero [Nonempty C] (T : TermSet C) :
    ¬ FullPinMem T (Atom.zero C) := by
  intro h
  obtain ⟨c, hc⟩ := T.nonempty_of_mem h
  rw [Atom.zero_Uc] at hc
  exact hc (Set.mem_univ c)

/-!
## Other atoms discriminating the duples of `φ`

The step shared by the proofs of Thm 4.3 and Thm 4.6: if `A ∖ {φ}` and `A ∪ {φ}` have the
positive theory of `A`, every duple of `M` discriminated by `φ` is discriminated by an atom
of `A` different from `φ`.
-/

/-- If `A ∖ {φ}` and `A ∪ {φ}` have the positive theory of `A`, every duple of `M`
discriminated by `φ` is discriminated by an atom of `A` different from `φ`: the duple is
negative because `φ` is compatible, and it stays negative without `φ`. -/
theorem exists_other_discriminator {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (hdiff : posTh T (A \ {φ}) = posTh T A)
    (hins : posTh T (insert φ A) = posTh T A) {r : Duple C}
    (hr : IsDupleOf T r) (hd : Discriminates φ r) :
    ∃ ψ ∈ A, ψ ≠ φ ∧ Discriminates ψ r := by
  have hφΩ : φ ∈ Omega T A := (mem_Omega_iff_posTh_insert φ).mpr hins
  have hneg : r ∈ negTh T A :=
    mem_Omega_iff_discriminates_neg.mp hφΩ r hr hd
  have hnpos : r ∉ posTh T (A \ {φ}) := by
    rw [hdiff]
    exact fun hpos => hneg.2 hpos.2
  by_contra hcon
  apply hnpos
  refine ⟨hr, ?_⟩
  intro ψ hψmem hlo
  by_contra hno
  exact hcon ⟨ψ, mem_of_mem_diff_singleton hψmem,
    ne_of_mem_diff_singleton hψmem, hlo, hno⟩

/-!
## Thm 4.3 for an atom whose pinning term exists
-/

/-- **Thm 4.3**, carrier-free, for an atom whose pinning term exists: `A ∖ {φ}` and
`A ∪ {φ}` have the positive theory of `A` if and only if `φ` is a union of atoms of `A`
different from `φ`.

As in the paper: each pinning duple `(c, T_φ)` is discriminated by `φ`, hence by "an atom
`ψ_c` in `A ∖ {φ}`"; `ψ_c ≮ T_φ` gives `Uᶜ(ψ_c) ⊆ Uᶜ(φ)`, "and then
`φ = ▽_{c∈Uᶜ(φ)} ψ_c`". The atoms `ψ_c` are not chosen: the union is taken over
`{ψ ∈ A | ψ ≠ φ ∧ Uᶜ(ψ) ⊆ Uᶜ(φ)}`. Right to left is Prop 4.1. -/
theorem removable_iff_reducible_of_fullPinMem {T : TermSet C} (A : Set (Atom C))
    {φ : Atom C} (hpin : FullPinMem T φ) :
    (posTh T (A \ {φ}) = posTh T A ∧ posTh T (insert φ A) = posTh T A) ↔
      Reducible φ A := by
  constructor
  · rintro ⟨hdiff, hins⟩
    refine ⟨{χ ∈ A | χ ≠ φ ∧ χ.Uc ⊆ φ.Uc}, ?_, ?_⟩
    · rintro χ ⟨hχA, hχne, -⟩
      exact mem_diff_singleton_of_ne hχA hχne
    · apply Set.Subset.antisymm
      · intro c hc
        have hdup : IsDupleOf T (({c} : Set C), φ.Ucᶜ) :=
          ⟨T.singleton_mem c, hpin⟩
        obtain ⟨ψ, hψA, hψne, hψd⟩ :=
          exists_other_discriminator hdiff hins hdup
            (discriminates_pinning hc)
        have hcψ : c ∈ ψ.Uc := (Atom.loSet_singleton ψ c).mp hψd.1
        have hsub : ψ.Uc ⊆ φ.Uc := by
          intro d hd
          by_contra hdU
          exact hψd.2 ⟨d, hdU, hd⟩
        have hψmem : ψ ∈ {χ ∈ A | χ ≠ φ ∧ χ.Uc ⊆ φ.Uc} :=
          ⟨hψA, hψne, hsub⟩
        exact Set.mem_biUnion hψmem hcψ
      · intro c hc
        obtain ⟨ψ, hψmem, hcψ⟩ := Set.mem_iUnion₂.mp hc
        obtain ⟨-, -, hsub⟩ := hψmem
        exact hsub hcψ
  · intro hU
    have h := prop_4_1_theory hU T
    exact ⟨h.1, h.2.1⟩

/-- **Thm 4.3** · `\label{theorem:complete_semilattice_atom_join}`, carrier-free, for
`φ ≠ ⊖_C`: if `T` is complete, `A ∖ {φ}` and `A ∪ {φ}` have the positive theory of `A` if and
only if `φ` is a union of atoms of `A` different from `φ` ("since `M` is complete, the pinning
term `T_φ` exists"). For `⊖_C` the statement on theories fails (over `C = {c}`,
`A = {⊖_C}`); the paper's argument for `⊖_C` uses (AS6), and is in `Presentation.thm_4_3`
(IASPinned). -/
theorem thm_4_3_theory {T : TermSet C} (hT : T.IsComplete) (A : Set (Atom C))
    {φ : Atom C} (hne : φ.Ucᶜ.Nonempty) :
    (posTh T (A \ {φ}) = posTh T A ∧ posTh T (insert φ A) = posTh T A) ↔
      Reducible φ A :=
  removable_iff_reducible_of_fullPinMem A (fullPinMem_of_isComplete hT hne)

/-!
## Prop 4.5 — a union of atoms of `A` or of `Ω(M)` (complete case)
-/

/-- **Prop 4.5** · `\label{proposition:redundancy_if_complete}`, carrier-free: if `T` is
complete, "`φ` is a union of atoms of `A` different from `φ` if and only if `φ` is a union of
atoms of `Ω(M)` different from `φ`".

As in the paper: "left to right is straightforward"; right to left, an atom `ψ_i` of the
union that is not in `A` can be added to `A` and removed from `A`, so by Thm 4.3 it is a
union of atoms `ϕ_j ∈ A`, "and `ϕ_j ≠ φ` since `Uᶜ(ϕ_j) ⊆ Uᶜ(ψ_i) ⊊ Uᶜ(φ)`". Such a `ψ_i` is
not `⊖_C`, since `Uᶜ(ψ_i) ⊊ Uᶜ(φ)`, so its pinning term exists. -/
theorem prop_4_5_theory {T : TermSet C} (hT : T.IsComplete) (A : Set (Atom C))
    (φ : Atom C) :
    Reducible φ A ↔ Reducible φ (Omega T A) := by
  constructor
  · intro h
    exact h.mono (subset_Omega T A)
  · rintro ⟨S, hSsub, hUc⟩
    refine ⟨{χ ∈ A | χ ≠ φ ∧ χ.Uc ⊆ φ.Uc}, ?_, ?_⟩
    · rintro χ ⟨hχA, hχne, -⟩
      exact mem_diff_singleton_of_ne hχA hχne
    · apply Set.Subset.antisymm
      · intro c hc
        have hc' := hc
        rw [hUc] at hc'
        obtain ⟨ψ, hψS, hcψ⟩ := Set.mem_iUnion₂.mp hc'
        have hψΩ : ψ ∈ Omega T A :=
          mem_of_mem_diff_singleton (hSsub hψS)
        have hψne : ψ ≠ φ := ne_of_mem_diff_singleton (hSsub hψS)
        have hψsub : ψ.Uc ⊆ φ.Uc := by
          intro d hd
          rw [hUc]
          exact Set.mem_biUnion hψS hd
        by_cases hψA : ψ ∈ A
        · have hmem : ψ ∈ {χ ∈ A | χ ≠ φ ∧ χ.Uc ⊆ φ.Uc} :=
            ⟨hψA, hψne, hψsub⟩
          exact Set.mem_biUnion hmem hcψ
        · -- ψ ∈ Ω ∖ A: decompose it through the complete-case lemma above.
          -- ⊖-components are impossible: Uᶜψ = C would force ψ = φ.
          have hψUcne : ψ.Ucᶜ.Nonempty := by
            by_contra hcon
            apply hψne
            apply Atom.ext
            apply Set.Subset.antisymm hψsub
            intro d _
            by_contra hd
            exact hcon ⟨d, hd⟩
          have hAeq : A \ {ψ} = A := by
            apply Set.Subset.antisymm
            · rintro χ ⟨hχA, -⟩
              exact hχA
            · intro χ hχ
              exact mem_diff_singleton_of_ne hχ
                fun hEq => hψA (hEq ▸ hχ)
          have hdiffψ : posTh T (A \ {ψ}) = posTh T A := by rw [hAeq]
          have hinsψ : posTh T (insert ψ A) = posTh T A :=
            (mem_Omega_iff_posTh_insert ψ).mp hψΩ
          obtain ⟨S₂, hS₂sub, hUc₂⟩ :=
            (removable_iff_reducible_of_fullPinMem A
              (fullPinMem_of_isComplete hT hψUcne)).mp
              ⟨hdiffψ, hinsψ⟩
          have hcψ₂ := hcψ
          rw [hUc₂] at hcψ₂
          obtain ⟨χ, hχS₂, hcχ⟩ := Set.mem_iUnion₂.mp hcψ₂
          have hχA : χ ∈ A := mem_of_mem_diff_singleton (hS₂sub hχS₂)
          have hχsubψ : χ.Uc ⊆ ψ.Uc := by
            intro d hd
            rw [hUc₂]
            exact Set.mem_biUnion hχS₂ hd
          have hχne : χ ≠ φ := by
            intro hEq
            apply hψne
            apply Atom.ext
            apply Set.Subset.antisymm hψsub
            rw [← hEq]
            exact hχsubψ
          have hmem : χ ∈ {χ' ∈ A | χ' ≠ φ ∧ χ'.Uc ⊆ φ.Uc} :=
            ⟨hχA, hχne, hχsubψ.trans hψsub⟩
          exact Set.mem_biUnion hmem hcχ
      · intro c hc
        obtain ⟨χ, hχmem, hcχ⟩ := Set.mem_iUnion₂.mp hc
        obtain ⟨-, -, hsub⟩ := hχmem
        exact hsub hcχ

/-!
## Thm 4.6 — the first condition and (AS3)
-/

/-- The first condition of **Thm 4.6**: "for every constant `c ∈ Uᶜ(φ)` and every `t ∈ T`
with `C(t) ⊆ C ∖ Uᶜ(φ)`, there is an atom `ψ ∈ A` such that `ψ ≠ φ`, `ψ < c`, `ψ ≮ t`". With
`A = Ω(M)` it is the first condition of weak redundancy (Def 4.7; `WRDiscrM`,
IASRedundancy). -/
def RemovabilityCriterion (T : TermSet C) (A : Set (Atom C))
    (φ : Atom C) : Prop :=
  ∀ c ∈ φ.Uc, ∀ X : Set C, T.mem X → X ⊆ φ.Ucᶜ →
    ∃ ψ ∈ A, ψ ≠ φ ∧ c ∈ ψ.Uc ∧ ¬ ψ.loSet X

/-- Proof of Thm 4.6: "we thus only need to consider duples of the form `(c, t)`": under
the first condition, every duple discriminated by `φ` whose right component is a term is
discriminated by an atom of `A` different from `φ`. -/
theorem RemovabilityCriterion.exists_discriminator {T : TermSet C}
    {A : Set (Atom C)} {φ : Atom C}
    (hcrit : RemovabilityCriterion T A φ) {r : Duple C}
    (hr2 : T.mem r.2) (hd : Discriminates φ r) :
    ∃ ψ ∈ A, ψ ≠ φ ∧ Discriminates ψ r := by
  obtain ⟨c, hcr, hcU, -⟩ := hd.exists_singleton_left
  have hsub : r.2 ⊆ φ.Ucᶜ := by
    intro d hd2
    show d ∉ φ.Uc
    intro hdU
    exact hd.2 ⟨d, hd2, hdU⟩
  obtain ⟨ψ, hψA, hψne, hcψ, hnlo⟩ := hcrit c hcU r.2 hr2 hsub
  exact ⟨ψ, hψA, hψne, ⟨c, hcr, hcψ⟩, hnlo⟩

/-- Proof of Thm 4.6: "`A ∖ {φ}` and `A ∪ {φ}` both satisfy (AS3) for `M` if and only if
every such duple `(c, t)` is also discriminated by another atom in `A`": the two sets have
the positive theory of `A` if and only if the first condition of Thm 4.6 holds. (AS6) for
`A ∖ {φ}` is the second condition (`spawns_diff_singleton_iff`, IASRemovability); for
`φ ≠ ⊖_C` it follows from the first (`spawns_diff_of_criterion`). -/
theorem posTh_diff_insert_iff_criterion (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) :
    (posTh T (A \ {φ}) = posTh T A ∧ posTh T (insert φ A) = posTh T A) ↔
      RemovabilityCriterion T A φ := by
  constructor
  · rintro ⟨hdiff, hins⟩ c hc X hX hXsub
    have hdup : IsDupleOf T (({c} : Set C), X) := ⟨T.singleton_mem c, hX⟩
    have hd : Discriminates φ ({c}, X) := by
      refine ⟨(Atom.loSet_singleton φ c).mpr hc, ?_⟩
      rintro ⟨d, hdX, hdU⟩
      exact hXsub hdX hdU
    obtain ⟨ψ, hψA, hψne, hψlo, hψnlo⟩ :=
      exists_other_discriminator hdiff hins hdup hd
    exact ⟨ψ, hψA, hψne, (Atom.loSet_singleton ψ c).mp hψlo, hψnlo⟩
  · intro hcrit
    have hins : posTh T (insert φ A) = posTh T A := by
      refine (mem_Omega_iff_posTh_insert φ).mp ?_
      intro r hr hlo
      by_contra hno
      obtain ⟨ψ, hψA, -, hψlo, hψnlo⟩ :=
        hcrit.exists_discriminator hr.1.2 ⟨hlo, hno⟩
      exact hψnlo (hr.2 ψ hψA hψlo)
    refine ⟨?_, hins⟩
    apply Set.Subset.antisymm
    · rintro r ⟨hdup, hord⟩
      refine ⟨hdup, ?_⟩
      intro ψ hψA hlo
      by_cases hψφ : ψ = φ
      · rw [hψφ] at hlo ⊢
        by_contra hno
        obtain ⟨χ, hχA, hχne, hχlo, hχnlo⟩ :=
          hcrit.exists_discriminator hdup.2 ⟨hlo, hno⟩
        exact hχnlo (hord χ (mem_diff_singleton_of_ne hχA hχne) hχlo)
      · exact hord ψ (mem_diff_singleton_of_ne hψA hψφ) hlo
    · exact posTh_anti Set.sdiff_subset T

/-- Under the first condition of Thm 4.6, `A ∖ {φ}` satisfies (AS6) if `A` does and some
term has no constant in `Uᶜ(φ)`, that is, if `φ ≠ ⊖_C`
(`exists_term_subset_compl_of_nonempty`). Prose after Def 4.7: for `c ∈ Uᶜ(φ)` and a constant
`d ∉ Uᶜ(φ)`, "`φ` discriminates `(c, d)`, and an atom different from `φ` discriminating
`(c, d)` is lower than `c`". -/
theorem spawns_diff_of_criterion {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (hcrit : RemovabilityCriterion T A φ)
    (hwit : ∃ X, T.mem X ∧ X ⊆ φ.Ucᶜ) :
    Spawns T A → Spawns T (A \ {φ}) := by
  intro hsp Y hY
  obtain ⟨ψ, hψA, hψlo⟩ := hsp Y hY
  by_cases hψφ : ψ = φ
  · rw [hψφ] at hψlo
    obtain ⟨c, hcY, hcU⟩ := hψlo
    obtain ⟨X, hXmem, hXsub⟩ := hwit
    obtain ⟨χ, hχA, hχne, hcχ, -⟩ := hcrit c hcU X hXmem hXsub
    exact ⟨χ, mem_diff_singleton_of_ne hχA hχne, c, hcY, hcχ⟩
  · exact ⟨ψ, mem_diff_singleton_of_ne hψA hψφ, hψlo⟩

/-- For `φ ≠ ⊖_C`, every set of terms has a term with no constant in `Uᶜ(φ)`: a constant
`d ∉ Uᶜ(φ)`. -/
theorem exists_term_subset_compl_of_nonempty (T : TermSet C) {φ : Atom C}
    (hne : φ.Ucᶜ.Nonempty) : ∃ X, T.mem X ∧ X ⊆ φ.Ucᶜ := by
  obtain ⟨c, hc⟩ := hne
  exact ⟨{c}, T.singleton_mem c, Set.singleton_subset_iff.mpr hc⟩

