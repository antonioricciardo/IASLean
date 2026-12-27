/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
-- InfiniteAtomizedSemilattices: the root module of the library.
-- It imports every library module, in dependency order, so that `lake build` builds the
-- whole library; scripts/build_all.py reads the module order from this list.
-- The header is made of line comments because Lean accepts no command before `import`.

module

-- §2 Preliminaries
public import InfiniteAtomizedSemilattices.IASBasic
public import InfiniteAtomizedSemilattices.IASAtoms
public import InfiniteAtomizedSemilattices.IASDuples
public import InfiniteAtomizedSemilattices.IASTheories
public import InfiniteAtomizedSemilattices.IASPresentation
public import InfiniteAtomizedSemilattices.IASAxiomLemmas
public import InfiniteAtomizedSemilattices.IASCompatibleAtoms
public import InfiniteAtomizedSemilattices.IASTermsMonotone
public import InfiniteAtomizedSemilattices.IASInterpHom
-- §3 Freedom and full crossing
public import InfiniteAtomizedSemilattices.IASAtomJoin
public import InfiniteAtomizedSemilattices.IASFreedom
-- Prop 2.21 and Thm 2.22 (§2) come after IASFreedom: their uniqueness clauses use Prop 3.6
public import InfiniteAtomizedSemilattices.IASSpawned
public import InfiniteAtomizedSemilattices.IASSubdirect
public import InfiniteAtomizedSemilattices.IASFullCrossing
public import InfiniteAtomizedSemilattices.IASCrossingSets
-- congruences of join-semilattices, then the crossing congruences
public import InfiniteAtomizedSemilattices.IASSupCongruence
public import InfiniteAtomizedSemilattices.IASCongruences
public import InfiniteAtomizedSemilattices.IASAlignment
-- the ascending chain `c₀ < c₁ < ⋯ < c_∞` of the remarks of §2 and §3
public import InfiniteAtomizedSemilattices.IASExampleChain
-- §4 Atom redundancy in infinite semilattices
public import InfiniteAtomizedSemilattices.IASPinningTerms
public import InfiniteAtomizedSemilattices.IASRedundancy
public import InfiniteAtomizedSemilattices.IASRemovability
public import InfiniteAtomizedSemilattices.IASPinned
public import InfiniteAtomizedSemilattices.IASChainCondition
public import InfiniteAtomizedSemilattices.IASBirkhoffFrink
public import InfiniteAtomizedSemilattices.IASAtomCardinality
public import InfiniteAtomizedSemilattices.IASCompletions
public import InfiniteAtomizedSemilattices.IASLimitAtoms
public import InfiniteAtomizedSemilattices.IASClassification
public import InfiniteAtomizedSemilattices.IASFreestCompletion
-- the examples of §4: Ex 4.13, Ex 4.24 and Ex 4.36, Ex 4.4
public import InfiniteAtomizedSemilattices.IASExampleEveryRedundant
public import InfiniteAtomizedSemilattices.IASExamplesCompletionChain
public import InfiniteAtomizedSemilattices.IASExampleInfiniteChain
-- Rem 4.32 (no numbered result depends on it):
-- general lattice theory on Mathlib only, then the remark
public import InfiniteAtomizedSemilattices.IASMathlibCompletelyIrreducible
public import InfiniteAtomizedSemilattices.IASMathlibFinitaryClosure
public import InfiniteAtomizedSemilattices.IASBirkhoffFrinkAtoms
public import InfiniteAtomizedSemilattices.IASBirkhoffFrinkLattice
