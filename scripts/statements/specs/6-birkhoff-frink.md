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
@head - | sInfIrred, exists_sInfIrred_decomposition

**Classical statement.** An element `a` of a complete lattice is completely meet-irreducible
if `a = ⋀ S` implies `a ∈ S`. In an algebraic lattice every element is a meet of completely
meet-irreducible elements (Birkhoff and Frink).

**Lean.**

@lean sInfIrred, sInfIrred.ne_top, sInfIrred_iff_lt_sInf_Ioi, IsCompactElement.exists_sInfIrred_of_not_le, exists_sInfIrred_decomposition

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
@head - | ClosureOperator.IsFinitary, ClosureOperator.IsFinitary.isCompactlyGenerated_closeds

**Classical statement.** If a closure property is of finite character, its closed sets,
ordered by inclusion, form an algebraic lattice (Birkhoff and Frink).

**Lean.**

@lean ClosureOperator.IsFinitary, ClosureOperator.coe_sInf_closeds, ClosureOperator.IsFinitary.isCompactlyGenerated_closeds, ClosureOperator.isFinitary_of_forall_finite, Set.isCompactlyGenerated

**Reading.** `c.IsFinitary`: the supremum of a non-empty directed set of closed elements is
closed. The closed elements form a complete lattice whose infima are those of `α`. If `α` is
compactly generated and `c` is finitary, the lattice of closed elements is compactly
generated. For a closure operator on the subsets of a type, it is enough that every element
of the closure of a set is in the closure of a finite subset. The lattice of subsets of a
type is compactly generated.

## The closed sets of Remark 4.32
@head - | Presentation.closureC, Presentation.sInfIrred_closeds_iff

**Lean.**

@lean Presentation.closureC!sig, Presentation.closureC_isClosed_iff, Presentation.closureC_isFinitary, Presentation.closureC_isCompactlyGenerated, Presentation.coe_sInf_closureC, Presentation.sInfIrred_closeds_iff, Presentation.rem_4_32_birkhoffFrink

**Reading.** `P.closureC` is a closure operator on the sets of constants whose closed sets
are the closed sets of the remark (`IsClosedC`, Part 4). If the terms are finite it is
finitary, so its closed sets form a compactly generated complete lattice. In that lattice
infima are intersections, and an element is completely meet-irreducible exactly when it is a
completely meet-irreducible closed set in the sense of the remark (`IsCMIClosedC`). The
decomposition theorem then gives: every closed set is an intersection of completely
meet-irreducible closed sets. Theorem 4.31 follows as the remark says
(`rem_4_32_thm_4_31_birkhoffFrink`, Part 4).
