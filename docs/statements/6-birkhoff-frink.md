# Part 6 — The theorem of Birkhoff and Frink (Remark 4.32)

Remark 4.32 proves Theorem 4.31 a second time from two results of Birkhoff and Frink, which
it cites: "every element of the lattice of subalgebras of an algebra with finitary
operations, an algebraic lattice, is a meet of completely meet-irreducible elements", and
the closed sets of a closure property of finite character form such a lattice. The version
of Mathlib that the library uses has neither, so the library proves both. They are in two
modules that import Mathlib only, `IASMathlibCompletelyIrreducible` and
`IASMathlibFinitaryClosure`; their statements say nothing about atomized semilattices. This
part lists them, and how `IASBirkhoffFrinkLattice` applies them to the closed sets of the
remark. The claims of the remark itself are the entry of Remark 4.32 in Part 4.

These are statements of general lattice theory, not statements of the paper, so there is no
text of the paper to compare them with: each entry gives the classical statement and the
Lean one.

Notation. `α` is a complete lattice. `IsCompactElement k` is Mathlib's notion of a compact
element, and `IsCompactlyGenerated α` says that every element is a supremum of compact
elements: this is "algebraic lattice". `ClosureOperator α` is Mathlib's closure operator, and
`c.Closeds` the type of its closed elements.

---

## Completely meet-irreducible elements and the decomposition theorem
`sInfIrred`, `exists_sInfIrred_decomposition` · IASMathlibCompletelyIrreducible.lean

**Classical statement.** An element `a` of a complete lattice is completely meet-irreducible
if `a = ⋀ S` implies `a ∈ S`. In an algebraic lattice every element is a meet of completely
meet-irreducible elements (Birkhoff and Frink).

**Lean.**

```lean
variable {α : Type*}
-- sInfIrred · IASMathlibCompletelyIrreducible.lean
def sInfIrred (a : α) : Prop :=
  ∀ ⦃s : Set α⦄, sInf s = a → a ∈ s

variable [CompleteLattice α] {a k : α}
-- sInfIrred.ne_top · IASMathlibCompletelyIrreducible.lean
theorem sInfIrred.ne_top (ha : sInfIrred a) : a ≠ ⊤

-- sInfIrred_iff_lt_sInf_Ioi · IASMathlibCompletelyIrreducible.lean
theorem sInfIrred_iff_lt_sInf_Ioi : sInfIrred a ↔ a < sInf (Set.Ioi a)

-- IsCompactElement.exists_sInfIrred_of_not_le · IASMathlibCompletelyIrreducible.lean
theorem IsCompactElement.exists_sInfIrred_of_not_le (hk : IsCompactElement k)
    (hka : ¬ k ≤ a) : ∃ m, a ≤ m ∧ ¬ k ≤ m ∧ sInfIrred m

-- exists_sInfIrred_decomposition · IASMathlibCompletelyIrreducible.lean
theorem exists_sInfIrred_decomposition [IsCompactlyGenerated α] (a : α) :
    ∃ s : Set α, sInf s = a ∧ ∀ ⦃b⦄, b ∈ s → sInfIrred b
```

**Reading.** `sInfIrred a`: whenever `a` is the infimum of a set, it belongs to the set. Such
an element is not the top element (the infimum of the empty set), and the condition is
equivalent to `a` being strictly below the infimum of the elements strictly above it. If `k`
is compact and `k ≰ a`, there is a completely meet-irreducible `m ≥ a` with `k ≰ m`. In a
compactly generated complete lattice every element is the infimum of a set of completely
meet-irreducible elements.

**Proof.** The classical one: by Zorn's lemma, an element maximal among those above `a` and
not above the compact `k` is completely meet-irreducible; an element is the meet of the
completely meet-irreducible elements above it because the lattice is compactly generated.

## Closure operators of finite character
`ClosureOperator.IsFinitary`, `ClosureOperator.IsFinitary.isCompactlyGenerated_closeds` · IASMathlibFinitaryClosure.lean

**Classical statement.** If a closure property is of finite character, its closed sets,
ordered by inclusion, form an algebraic lattice (Birkhoff and Frink).

**Lean.**

```lean
variable {α : Type*}
variable [CompleteLattice α] {c : ClosureOperator α}
-- ClosureOperator.IsFinitary · IASMathlibFinitaryClosure.lean
def IsFinitary (c : ClosureOperator α) : Prop :=
  ∀ ⦃D : Set α⦄, D.Nonempty → DirectedOn (· ≤ ·) D → (∀ x ∈ D, c.IsClosed x) →
    c.IsClosed (sSup D)

-- ClosureOperator.coe_sInf_closeds · IASMathlibFinitaryClosure.lean
theorem coe_sInf_closeds (S : Set c.Closeds) :
    ((sInf S : c.Closeds) : α) = sInf (Subtype.val '' S)

-- ClosureOperator.IsFinitary.isCompactlyGenerated_closeds · IASMathlibFinitaryClosure.lean
theorem IsFinitary.isCompactlyGenerated_closeds [IsCompactlyGenerated α] (hc : c.IsFinitary) :
    IsCompactlyGenerated c.Closeds

-- ClosureOperator.isFinitary_of_forall_finite · IASMathlibFinitaryClosure.lean
theorem isFinitary_of_forall_finite {X : Type*} {c : ClosureOperator (Set X)}
    (h : ∀ (s : Set X) (x : X), x ∈ c s → ∃ t : Set X, t ⊆ s ∧ t.Finite ∧ x ∈ c t) :
    c.IsFinitary

-- Set.isCompactlyGenerated · IASMathlibFinitaryClosure.lean
theorem Set.isCompactlyGenerated (X : Type*) : IsCompactlyGenerated (Set X)
```

**Reading.** `c.IsFinitary`: the supremum of a non-empty directed set of closed elements is
closed. The closed elements form a complete lattice whose infima are those of `α`. If `α` is
compactly generated and `c` is finitary, the lattice of closed elements is compactly
generated. For a closure operator on the subsets of a type, it is enough that every element
of the closure of a set is in the closure of a finite subset. The lattice of subsets of a
type is compactly generated.

## The closed sets of Remark 4.32
`Presentation.closureC`, `Presentation.sInfIrred_closeds_iff` · IASBirkhoffFrinkLattice.lean

**Lean.**

```lean
-- Presentation.closureC · IASBirkhoffFrinkLattice.lean
noncomputable def closureC (P : Presentation C M) : ClosureOperator (Set C)

-- Presentation.closureC_isClosed_iff · IASBirkhoffFrinkLattice.lean
theorem closureC_isClosed_iff (P : Presentation C M) (F : Set C) :
    P.closureC.IsClosed F ↔ P.IsClosedC F

-- Presentation.closureC_isFinitary · IASBirkhoffFrinkLattice.lean
theorem closureC_isFinitary (P : Presentation C M) (hfin : P.T.IsFinitary) :
    P.closureC.IsFinitary

-- Presentation.closureC_isCompactlyGenerated · IASBirkhoffFrinkLattice.lean
theorem closureC_isCompactlyGenerated (P : Presentation C M) (hfin : P.T.IsFinitary) :
    IsCompactlyGenerated P.closureC.Closeds

-- Presentation.coe_sInf_closureC · IASBirkhoffFrinkLattice.lean
theorem coe_sInf_closureC (P : Presentation C M) (S : Set P.closureC.Closeds) :
    ((sInf S : P.closureC.Closeds) : Set C) = ⋂₀ (Subtype.val '' S)

-- Presentation.sInfIrred_closeds_iff · IASBirkhoffFrinkLattice.lean
theorem sInfIrred_closeds_iff (P : Presentation C M) (F : P.closureC.Closeds) :
    sInfIrred F ↔ P.IsCMIClosedC (F : Set C)

-- Presentation.rem_4_32_birkhoffFrink · IASBirkhoffFrinkLattice.lean
theorem rem_4_32_birkhoffFrink (P : Presentation C M) (hfin : P.T.IsFinitary) {F : Set C}
    (hF : P.IsClosedC F) : ∃ K : Set (Set C), (∀ G ∈ K, P.IsCMIClosedC G) ∧ F = ⋂₀ K
```

**Reading.** `P.closureC` is a closure operator on the sets of constants whose closed sets
are the closed sets of the remark (`IsClosedC`, Part 4). If the terms are finite it is
finitary, so its closed sets form a compactly generated complete lattice. In that lattice
infima are intersections, and an element is completely meet-irreducible exactly when it is a
completely meet-irreducible closed set in the sense of the remark (`IsCMIClosedC`). The
decomposition theorem then gives: every closed set is an intersection of completely
meet-irreducible closed sets. Theorem 4.31 follows as the remark says
(`rem_4_32_thm_4_31_birkhoffFrink`, Part 4).
