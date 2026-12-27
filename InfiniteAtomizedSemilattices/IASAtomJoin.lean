/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASAtomJoin.lean — the join of atoms (paper §3, opening).

Formalizes Def 3.1 (wider), Def 3.2 (`φ ▽ ψ` and `▽_{i∈I} φ_i`, `definition:atom_join`),
Prop 3.3 (`proposition:join_properties`) and Cor 3.4 (`corollary:join_still_in_model`).

Design choices:
* `Atom C` is a join-semilattice with `φ ▽ ψ` as `⊔` and `φ ≤ ψ ↔ Uᶜ(φ) ⊆ Uᶜ(ψ)`. The paper's
  "wider", written `φ < ψ` there, means `Uᶜ(φ) ⊋ Uᶜ(ψ)`: the reverse of this order. Names say
  `Wider`, never `<`, and `wider_iff_lt` states the inversion once. The relation `φ < x`
  between an atom and a term is a different relation (`loSet`).
* Joins of atoms are taken over non-empty families, as the paper requires (`I ≠ ∅`): an
  empty join would have an empty upper constant segment, which is not an atom. `iJoin`
  carries `[Nonempty ι]`, `sJoin` carries `S.Nonempty`.
* Prop 3.3 is about a term `x` and the relation of Def 2.15, so (2)–(4) are stated on the
  set of constants of the term (`loSet`).
* Cor 3.4 is stated for an arbitrary positive theory and then for the compatible atoms of a
  set of atoms (`Omega T A`) and of a presented semilattice (`P.Omega`).
-/
module

public import InfiniteAtomizedSemilattices.IASCompatibleAtoms

/-!
# IASLean §3 — the join of atoms (Defs 3.1 and 3.2, Prop 3.3, Cor 3.4)

* `Atom.join`, `Atom.iJoin`, `Atom.sJoin` — **Def 3.2**: `Uᶜ(φ ▽ ψ) = Uᶜ(φ) ∪ Uᶜ(ψ)`, and
  `▽_{i∈I} φ_i` for a non-empty family or set of atoms.
* `SemilatticeSup (Atom C)` — `⊔` on atoms is `▽`, with the order of the upper constant
  segments; `le_iff_Uc_subset`, `lt_iff_Uc_ssubset`.
* `Atom.Wider` (**Def 3.1**) and `wider_iff_lt`: `φ` wider than `ψ` is `ψ < φ` in the order
  of `Atom C`.
* `Atom.loSet_join`, `loSet_iJoin`, `loSet_sJoin` — `φ < x` for a join of atoms.
* `prop_3_3_1`, …, `prop_3_3_5` — **Prop 3.3**.
* `cor_3_4` — **Cor 3.4**, for a positive theory; `cor_3_4_pair`, `cor_3_4_sJoin`;
  `join_mem_Omega`, `iJoin_mem_Omega` (carrier-free) and `Presentation.join_mem_Omega`,
  `Presentation.iJoin_mem_Omega` (for a presented semilattice).
-/

@[expose] public section

universe u v

variable {C : Type u} {M : Type v} [SemilatticeSup M]

namespace Atom

/-! ## Def 3.2 — the join of atoms -/

/-- **Def 3.2** · `\label{definition:atom_join}`: the *join* `φ ▽ ψ`, "the atom with upper
constant segment `Uᶜ(φ ▽ ψ) = Uᶜ(φ) ∪ Uᶜ(ψ)`". It is the `⊔` of `Atom C`; statements write
`φ ⊔ ψ`. -/
def join (φ ψ : Atom C) : Atom C :=
  ⟨φ.Uc ∪ ψ.Uc, φ.Uc_nonempty.inl⟩

/-- `Atom C` is a join-semilattice with `▽` as join and the order of the upper constant
segments, `φ ≤ ψ ↔ Uᶜ(φ) ⊆ Uᶜ(ψ)`: the laws are those of the union, "since an atom is
determined by its upper constant segment" (proof of Prop 3.3 (1)).

The paper's "wider", written `<` there, is the strict reverse of this order
(`wider_iff_lt`). This instance is the only source of `⊔` and `≤` on atoms. -/
instance : SemilatticeSup (Atom C) where
  le φ ψ := φ.Uc ⊆ ψ.Uc
  le_refl φ := subset_rfl
  le_trans φ ψ χ h₁ h₂ := h₁.trans h₂
  le_antisymm φ ψ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)
  sup := join
  le_sup_left φ ψ := Set.subset_union_left
  le_sup_right φ ψ := Set.subset_union_right
  sup_le φ ψ χ h₁ h₂ := Set.union_subset h₁ h₂

/-- Def 3.2: `Uᶜ(φ ▽ ψ) = Uᶜ(φ) ∪ Uᶜ(ψ)`. -/
@[simp] theorem join_Uc (φ ψ : Atom C) : (φ ⊔ ψ).Uc = φ.Uc ∪ ψ.Uc := rfl

/-- The order of `Atom C`: `φ ≤ ψ ↔ Uᶜ(φ) ⊆ Uᶜ(ψ)`. -/
theorem le_iff_Uc_subset (φ ψ : Atom C) : φ ≤ ψ ↔ φ.Uc ⊆ ψ.Uc :=
  Iff.rfl

/-- The strict order of `Atom C`: `φ < ψ ↔ Uᶜ(φ) ⊂ Uᶜ(ψ)`. -/
theorem lt_iff_Uc_ssubset (φ ψ : Atom C) : φ < ψ ↔ φ.Uc ⊂ ψ.Uc := by
  rw [lt_iff_le_and_ne, Set.ssubset_iff_subset_ne, le_iff_Uc_subset,
    Uc_injective.ne_iff]

/-!
## Def 3.2 for families and sets of atoms
-/

/-- **Def 3.2** · `\label{definition:atom_join}`, for a family: `▽_{i∈I} φ_i`, "the atom with
upper constant segment `∪_{i∈I} Uᶜ(φ_i)`", for `I ≠ ∅` (`[Nonempty ι]`): an empty join would
have an empty upper constant segment. A family of one atom is allowed. -/
def iJoin {ι : Sort*} [Nonempty ι] (f : ι → Atom C) : Atom C :=
  ⟨⋃ i, (f i).Uc, by
    obtain ⟨c, hc⟩ := (f (Classical.arbitrary ι)).Uc_nonempty
    exact ⟨c, Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, hc⟩⟩⟩

@[simp] theorem iJoin_Uc {ι : Sort*} [Nonempty ι] (f : ι → Atom C) :
    (iJoin f).Uc = ⋃ i, (f i).Uc := rfl

/-- `▽` over a non-empty set of atoms (`iJoin` on the subtype `↥S`). -/
def sJoin (S : Set (Atom C)) (hS : S.Nonempty) : Atom C :=
  haveI : Nonempty ↥S := hS.to_subtype
  iJoin fun φ : ↥S => φ.1

theorem sJoin_Uc (S : Set (Atom C)) (hS : S.Nonempty) :
    (sJoin S hS).Uc = ⋃ φ ∈ S, φ.Uc := by
  ext c
  constructor
  · intro hc
    obtain ⟨φ, hcφ⟩ := Set.mem_iUnion.mp hc
    exact Set.mem_biUnion φ.2 hcφ
  · intro hc
    obtain ⟨φ, hφS, hcφ⟩ := Set.mem_iUnion₂.mp hc
    exact Set.mem_iUnion.mpr ⟨⟨φ, hφS⟩, hcφ⟩

/-! ## Def 3.1 — wider (the reverse of the order on atoms) -/

/-- **Def 3.1**: `φ` is *wider* than `ψ`, "denoted `φ < ψ`, if `Uᶜ(φ) ⊋ Uᶜ(ψ)`". In the
order of `Atom C` this is `ψ < φ` (`wider_iff_lt`); the library says `Wider`, never `<`, for
the paper's relation. -/
def Wider (φ ψ : Atom C) : Prop := ψ.Uc ⊂ φ.Uc

theorem wider_iff_Uc_ssubset (φ ψ : Atom C) : Wider φ ψ ↔ ψ.Uc ⊂ φ.Uc :=
  Iff.rfl

/-- `φ` wider than `ψ`, written `φ < ψ` in the paper, is `ψ < φ` in the order of
`Atom C`. -/
theorem wider_iff_lt (φ ψ : Atom C) : Wider φ ψ ↔ ψ < φ :=
  (lt_iff_Uc_ssubset ψ φ).symm

/-!
## The relation `φ < x` for a join of atoms

`loSet_union` and `loSet_iUnion` (IASAtoms) are about a union of sets of constants; the
lemmas below are about a join of atoms. `loSet_iJoin` is Prop 3.3 (3).
-/

/-- `φ ▽ ψ < x` if and only if `φ < x` or `ψ < x`. -/
@[simp] theorem loSet_join (φ ψ : Atom C) (X : Set C) :
    (φ ⊔ ψ).loSet X ↔ φ.loSet X ∨ ψ.loSet X := by
  unfold loSet
  rw [join_Uc, Set.inter_union_distrib_left, Set.union_nonempty]

/-- `▽_{i∈I} φ_i < x` if and only if `φ_i < x` for some `i` (Prop 3.3 (3)). -/
theorem loSet_iJoin {ι : Sort*} [Nonempty ι] (f : ι → Atom C) (X : Set C) :
    (iJoin f).loSet X ↔ ∃ i, (f i).loSet X := by
  constructor
  · rintro ⟨c, hcX, hcU⟩
    obtain ⟨i, hci⟩ := Set.mem_iUnion.mp hcU
    exact ⟨i, c, hcX, hci⟩
  · rintro ⟨i, c, hcX, hci⟩
    exact ⟨c, hcX, Set.mem_iUnion.mpr ⟨i, hci⟩⟩

/-- `loSet_iJoin` for a set of atoms. -/
theorem loSet_sJoin {S : Set (Atom C)} (hS : S.Nonempty) (X : Set C) :
    (sJoin S hS).loSet X ↔ ∃ φ ∈ S, φ.loSet X := by
  constructor
  · rintro ⟨c, hcX, hcU⟩
    obtain ⟨φ, hcφ⟩ := Set.mem_iUnion.mp hcU
    exact ⟨φ.1, φ.2, c, hcX, hcφ⟩
  · rintro ⟨φ, hφS, c, hcX, hcφ⟩
    exact ⟨c, hcX, Set.mem_iUnion.mpr ⟨⟨φ, hφS⟩, hcφ⟩⟩

end Atom

/-!
## Prop 3.3 (1)–(4)
-/

/-- **Prop 3.3 (1)** · `\label{proposition:join_properties}`: "`▽` is idempotent, commutative and
associative", from "the corresponding properties of the union, since an atom is determined by
its upper constant segment": these are the laws of the `SemilatticeSup (Atom C)` instance. -/
theorem prop_3_3_1 (φ ψ χ : Atom C) :
    φ ⊔ φ = φ ∧ φ ⊔ ψ = ψ ⊔ φ ∧ (φ ⊔ ψ) ⊔ χ = φ ⊔ (ψ ⊔ χ) :=
  ⟨sup_idem φ, sup_comm φ ψ, sup_assoc φ ψ χ⟩

/-- **Prop 3.3 (2)** · `\label{proposition:join_properties}`. For a term `x` and atoms `φ`,
`ψ`, with `<` read as in Def 2.15: "`φ < x ⇒ (φ ▽ ψ) < x`". -/
theorem prop_3_3_2 (φ ψ : Atom C) (X : Set C) (h : φ.loSet X) : (φ ⊔ ψ).loSet X :=
  (Atom.loSet_join φ ψ X).mpr (Or.inl h)

/-- **Prop 3.3 (3)** · `\label{proposition:join_properties}`. "`(▽_{i∈I} φ_i < x) ⇔
(∃ i ∈ I : φ_i < x)`", for `I ≠ ∅`. -/
theorem prop_3_3_3 {ι : Sort*} [Nonempty ι] (f : ι → Atom C) (X : Set C) :
    (Atom.iJoin f).loSet X ↔ ∃ i, (f i).loSet X :=
  Atom.loSet_iJoin f X

/-- **Prop 3.3 (4)** · `\label{proposition:join_properties}`. "`(φ ▽ ψ < x) ∧ (φ ≮ x) ⇒
(ψ < x)`". -/
theorem prop_3_3_4 (φ ψ : Atom C) (X : Set C) (h : (φ ⊔ ψ).loSet X) (hn : ¬ φ.loSet X) :
    ψ.loSet X :=
  ((Atom.loSet_join φ ψ X).mp h).resolve_left hn

/-!
## Cor 3.4 — joins of compatible atoms are compatible

The proof of Cor 3.4 uses `M` only through its positive theory, so the statement is made for
a positive theory `Th`; "atoms compatible with `M`" is `Th := posTh T A` or `P.posTh` in the
lemmas on `Omega` below.
-/

/-- **Cor 3.4** · `\label{corollary:join_still_in_model}`, for a positive theory `Th`: if every
`ψ_i` is compatible with `Th`, so is `▽_i ψ_i`. As in the paper: a duple `r` discriminated by
`▽_i ψ_i` has `ψ_i ≮ r_R` for every `i` and `ψ_i < r_L` for some `i` (Prop 3.3 (3)), so that
`ψ_i` discriminates `r`. -/
theorem cor_3_4 {Th : Set (Duple C)} {ι : Sort*} [Nonempty ι]
    {f : ι → Atom C} (h : ∀ i, Compatible Th (f i)) :
    Compatible Th (Atom.iJoin f) := by
  rw [compatible_iff_not_discriminates]
  intro r hr hd
  obtain ⟨i, hlo⟩ := (Atom.loSet_iJoin f r.1).mp hd.1
  have hnR : ¬ (f i).loSet r.2 := fun hc =>
    hd.2 ((Atom.loSet_iJoin f r.2).mpr ⟨i, hc⟩)
  exact compatible_iff_not_discriminates.mp (h i) r hr ⟨hlo, hnR⟩

/-- Cor 3.4 for two atoms. -/
theorem cor_3_4_pair {Th : Set (Duple C)} {φ ψ : Atom C}
    (hφ : Compatible Th φ) (hψ : Compatible Th ψ) :
    Compatible Th (φ ⊔ ψ) := by
  intro r hr hlo
  rcases (Atom.loSet_join φ ψ r.1).mp hlo with hl | hl
  · exact (Atom.loSet_join φ ψ r.2).mpr (Or.inl (hφ r hr hl))
  · exact (Atom.loSet_join φ ψ r.2).mpr (Or.inr (hψ r hr hl))

/-- Cor 3.4 for a non-empty set of atoms. -/
theorem cor_3_4_sJoin {Th : Set (Duple C)} {S : Set (Atom C)}
    (hS : S.Nonempty) (h : ∀ φ ∈ S, Compatible Th φ) :
    Compatible Th (Atom.sJoin S hS) := by
  intro r hr hlo
  obtain ⟨φ, hφS, hφ⟩ := (Atom.loSet_sJoin hS r.1).mp hlo
  exact (Atom.loSet_sJoin hS r.2).mpr ⟨φ, hφS, h φ hφS r hr hφ⟩

/-- Cor 3.4, carrier-free, for two atoms: `Ω(M)` is closed under `▽`. -/
theorem join_mem_Omega {T : TermSet C} {A : Set (Atom C)} {φ ψ : Atom C}
    (hφ : φ ∈ Omega T A) (hψ : ψ ∈ Omega T A) : φ ⊔ ψ ∈ Omega T A :=
  mem_Omega.mpr (cor_3_4_pair (mem_Omega.mp hφ) (mem_Omega.mp hψ))

/-- Cor 3.4, carrier-free: `Ω(M)` is closed under `▽_{i∈I}`. -/
theorem iJoin_mem_Omega {T : TermSet C} {A : Set (Atom C)} {ι : Sort*}
    [Nonempty ι] {f : ι → Atom C} (hf : ∀ i, f i ∈ Omega T A) :
    Atom.iJoin f ∈ Omega T A :=
  mem_Omega.mpr (cor_3_4 fun i => mem_Omega.mp (hf i))

namespace Presentation

variable (P : Presentation C M)

/-- Cor 3.4 for a presented semilattice, for two atoms. -/
theorem join_mem_Omega {φ ψ : Atom C} (hφ : φ ∈ P.Omega)
    (hψ : ψ ∈ P.Omega) : φ ⊔ ψ ∈ P.Omega :=
  P.mem_Omega.mpr (cor_3_4_pair (P.mem_Omega.mp hφ) (P.mem_Omega.mp hψ))

/-- **Cor 3.4** · `\label{corollary:join_still_in_model}` for a presented semilattice: "let
`{ψ_i}_{i∈I}`, `I ≠ ∅`, be a set of atoms compatible with `M`. Then `▽_i ψ_i` is compatible
with `M`". -/
theorem iJoin_mem_Omega {ι : Sort*} [Nonempty ι] {f : ι → Atom C}
    (hf : ∀ i, f i ∈ P.Omega) : Atom.iJoin f ∈ P.Omega :=
  P.mem_Omega.mpr (cor_3_4 fun i => P.mem_Omega.mp (hf i))

end Presentation

/-!
## Prop 3.3 (5) — wider or equal
-/

/-- **Prop 3.3 (5)** · `\label{proposition:join_properties}`: "`φ` is wider or equal to `ψ` if and
only if `φ = φ ▽ ψ`". Wider or equal is `Uᶜ(ψ) ⊆ Uᶜ(φ)`, that is, `ψ ≤ φ` in the order of
`Atom C` (`Atom.wider_iff_lt`). -/
theorem prop_3_3_5 (φ ψ : Atom C) : ψ ≤ φ ↔ φ = φ ⊔ ψ := by
  rw [eq_comm, sup_eq_left]
