/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
-- InfiniteAtomizedSemilattices: the root module of the library.
-- It imports every library module, in dependency order, so that `lake build` builds the
-- whole library; scripts/build_all.py reads the module order from this list.
-- The header is made of line comments because Lean accepts no command before `import`.

-- §2 Preliminaries
import InfiniteAtomizedSemilattices.IASBasic
import InfiniteAtomizedSemilattices.IASAtoms
import InfiniteAtomizedSemilattices.IASDuples
import InfiniteAtomizedSemilattices.IASTheories
import InfiniteAtomizedSemilattices.IASPresentation
import InfiniteAtomizedSemilattices.IASAxiomLemmas
import InfiniteAtomizedSemilattices.IASCompatibleAtoms
import InfiniteAtomizedSemilattices.IASTermsMonotone
import InfiniteAtomizedSemilattices.IASInterpHom
-- §3 Freedom and full crossing
import InfiniteAtomizedSemilattices.IASAtomJoin
import InfiniteAtomizedSemilattices.IASFreedom
-- Prop 2.21 and Thm 2.22 (§2) come after IASFreedom: their uniqueness clauses use Prop 3.6
import InfiniteAtomizedSemilattices.IASSpawned
import InfiniteAtomizedSemilattices.IASSubdirect
import InfiniteAtomizedSemilattices.IASFullCrossing
import InfiniteAtomizedSemilattices.IASCrossingSets
-- congruences of join-semilattices, then the crossing congruences
import InfiniteAtomizedSemilattices.IASSupCongruence
import InfiniteAtomizedSemilattices.IASCongruences
import InfiniteAtomizedSemilattices.IASAlignment
-- the ascending chain `c₀ < c₁ < ⋯ < c_∞` of the remarks of §2 and §3
import InfiniteAtomizedSemilattices.IASExampleChain
-- §4 Atom redundancy in infinite semilattices
import InfiniteAtomizedSemilattices.IASPinningTerms
import InfiniteAtomizedSemilattices.IASRedundancy
import InfiniteAtomizedSemilattices.IASRemovability
import InfiniteAtomizedSemilattices.IASPinned
import InfiniteAtomizedSemilattices.IASChainCondition
import InfiniteAtomizedSemilattices.IASBirkhoffFrink
import InfiniteAtomizedSemilattices.IASAtomCardinality
import InfiniteAtomizedSemilattices.IASCompletions
import InfiniteAtomizedSemilattices.IASLimitAtoms
import InfiniteAtomizedSemilattices.IASClassification
import InfiniteAtomizedSemilattices.IASFreestCompletion
-- the examples of §4: Ex 4.13, Ex 4.24 and Ex 4.36, Ex 4.4
import InfiniteAtomizedSemilattices.IASExampleEveryRedundant
import InfiniteAtomizedSemilattices.IASExamplesCompletionChain
import InfiniteAtomizedSemilattices.IASExampleInfiniteChain
-- Rem 4.32 (no numbered result depends on it):
-- general lattice theory on Mathlib only, then the remark
import InfiniteAtomizedSemilattices.IASMathlibCompletelyIrreducible
import InfiniteAtomizedSemilattices.IASMathlibFinitaryClosure
import InfiniteAtomizedSemilattices.IASBirkhoffFrinkAtoms
import InfiniteAtomizedSemilattices.IASBirkhoffFrinkLattice
