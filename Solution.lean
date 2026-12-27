/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
module

public import InfiniteAtomizedSemilattices

/-!
# Solution

The theorems stated in `Challenge.lean` are theorems of the library, under the same
names; importing the library provides them with their proofs.  `lake comparator` checks
that each has the statement given in the Challenge, that the definitions the statements
use are the same in both, and that the proofs use no axiom other than `propext`,
`Quot.sound` and `Classical.choice`.
-/
