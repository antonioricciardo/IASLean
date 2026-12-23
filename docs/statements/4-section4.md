# Part 4 — Section 4: atom redundancy in infinite semilattices

The numbered items of §4 other than its four examples (Ex 4.4, 4.13, 4.24, 4.36), which are
in Part 5. The general lattice theory behind Remark 4.32 is in Part 6.

Notation in force. Statements are about a semilattice `M` over `C` with terms `T`,
`P : Presentation C M`; `Ω(M)` is `P.Omega`; `R(M)`, `WR(M)`, `NR(M)`, `NWR(M)` are `P.RM`,
`P.WRM`, `P.NRM`, `P.NWRM`. "`φ` is a union of atoms of `W` different from `φ`" is
`Reducible φ W`, and "a union (join) of atoms of `W`" is `IsJoinOfAtoms φ W`. The two
conventions that open §4 are hypotheses on the set of terms: "finitely generated" is
`P.T.IsFinitary` and "complete" is `P.T.IsComplete` (Defs 2.1 and 2.2 in Part 1). A name
ending in `_theory` is the carrier-free form of the same item, for a set of terms `T` and a
set of atoms `A`.

Several items of §4 say "over an infinite set of constants `C`". No proof uses it, and no
Lean statement assumes it (§4.10 of the guide).

---

## Proposition 4.1 — a union of atoms can be removed and added
`proposition:atom_join_right_to_left` · `Presentation.prop_4_1`, `Presentation.prop_4_1_general` · IASRemovability.lean

**Paper.** "Let `M` be an atomized semilattice atomized by a set of atoms `A`. If an atom `φ`
is a union of atoms of `A` different from `φ`, both `A ∖ {φ}` and `A ∪ {φ}` atomize `M`. More
generally, if `B ⊆ Ω(M)` is a set of atoms such that every atom of `A` is a union of atoms of
`B`, then `B` atomizes `M`."

**Lean.**

```lean
-- Reducible · IASPinningTerms.lean
def Reducible (φ : Atom C) (W : Set (Atom C)) : Prop :=
  ∃ S ⊆ W \ {φ}, φ.Uc = ⋃ ψ ∈ S, ψ.Uc

-- IsJoinOfAtoms · IASPinningTerms.lean
def IsJoinOfAtoms (φ : Atom C) (W : Set (Atom C)) : Prop :=
  ∃ S ⊆ W, φ.Uc = ⋃ ψ ∈ S, ψ.Uc

-- RdcSet · IASRedundancy.lean
def RdcSet (W : Set (Atom C)) : Set (Atom C) := {φ | Reducible φ W}

-- Presentation.Removable · IASRemovability.lean
def Removable (P : Presentation C M) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  Atomizes P (A \ {φ}) ∧ Atomizes P (insert φ A)

-- Presentation.RemSet · IASRemovability.lean
def RemSet (P : Presentation C M) (A : Set (Atom C)) : Set (Atom C) :=
  {φ | P.Removable A φ}

-- Presentation.prop_4_1 · IASRemovability.lean
theorem prop_4_1 {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) : RdcSet A ⊆ P.RemSet A

-- Presentation.prop_4_1_general · IASRemovability.lean
theorem prop_4_1_general {P : Presentation C M} {A B : Set (Atom C)} (h : Atomizes P A)
    (hB : B ⊆ P.Omega) (hjoin : ∀ φ ∈ A, IsJoinOfAtoms φ B) : Atomizes P B

-- prop_4_1_theory · IASPinningTerms.lean
theorem prop_4_1_theory {A : Set (Atom C)} {φ : Atom C}
    (hU : Reducible φ A) (T : TermSet C) :
    posTh T (A \ {φ}) = posTh T A ∧ posTh T (insert φ A) = posTh T A ∧
      (Spawns T A → Spawns T (A \ {φ}))
```

**Reading.** `Reducible φ W`: `Uᶜ(φ)` is the union of the upper constant segments of a set of
atoms of `W` none of which is `φ`. `IsJoinOfAtoms φ W`: the same without the last condition.
`P.Removable A φ`: `A ∖ {φ}` and `A ∪ {φ}` both atomize `M`; `RdcSet A` and `P.RemSet A` are
the sets of the atoms with each property. First statement: if `A` atomizes `M`, every atom
that is a union of atoms of `A` different from itself has `A ∖ {φ}` and `A ∪ {φ}` atomizing
`M`. Second: if `A` atomizes `M`, `B ⊆ Ω(M)`, and every atom of `A` is a union of atoms of
`B`, then `B` atomizes `M`.

**Correspondence.** *Exact*. A union of atoms is a join (Def 3.2), written on the upper
constant segments; the union may be of a single atom. The carrier-free form says that
removing or adding `φ` does not change the positive theory, and that (AS6) is kept.

**Proof.** The paper's.

## Definition 4.2 — the pinning term `T_φ`
no label in the text · `FullPinMem`, `Presentation.Pins` · IASPinningTerms.lean, IASPinned.lean

**Paper.** "Let `φ` be an atom, `φ ≠ ⊖_C`. We say that the term
`T_φ = ⊙{c : c ∈ C ∖ Uᶜ(φ)}` is the *pinning term of `φ`*. We say that the pinning term
exists for `M` if `T_φ` is in `T`. If the pinning term exists, for each `c ∈ Uᶜ(φ)`, we say
that `(c, T_φ)` is a *pinning duple* of `φ`." After it: "we say that a term `s ∈ T` *pins*
`φ` if `C(s) ∩ Uᶜ(φ) = ∅` and `M ⊨ c ≤ s` for every `c ∈ C ∖ Uᶜ(φ)`. If `T_φ ∈ T`, it pins
`φ`, and every term pinning `φ` has the same value as `T_φ`."

**Lean.**

```lean
-- FullPinMem · IASPinningTerms.lean
def FullPinMem (T : TermSet C) (φ : Atom C) : Prop := T.mem φ.Ucᶜ

-- Presentation.Pins · IASPinned.lean
def Pins (P : Presentation C M) (s : Free P.T) (φ : Atom C) : Prop :=
  (∀ c ∈ s.constants, c ∉ φ.Uc) ∧ ∀ c, c ∉ φ.Uc → P.constM c ≤ P.nu s

-- Presentation.fullPin_pins · IASPinned.lean
theorem fullPin_pins {P : Presentation C M} {φ : Atom C} (h : P.T.mem φ.Ucᶜ) :
    P.Pins ⟨φ.Ucᶜ, h⟩ φ

-- Presentation.nu_eq_of_pins · IASPinned.lean
theorem nu_eq_of_pins {P : Presentation C M} {s s' : Free P.T} {φ : Atom C}
    (h : P.Pins s φ) (h' : P.Pins s' φ) : P.nu s = P.nu s'

-- Presentation.pins_isLUB · IASPinned.lean
theorem pins_isLUB {P : Presentation C M} {s : Free P.T} {φ : Atom C}
    (h : P.Pins s φ) : IsLUB (P.constM '' φ.Ucᶜ) (P.nu s)

-- Presentation.Pinned · IASPinned.lean
def Pinned [Nonempty C] (P : Presentation C M) : Prop :=
  ∀ φ ∈ P.Omega, φ ≠ Atom.zero C → ∃ s : Free P.T, P.Pins s φ
```

**Reading.** `FullPinMem T φ`: the set `C ∖ Uᶜ(φ)` is a term of `T`, that is, the pinning
term exists. `P.Pins s φ`: no constant of `s` is in `Uᶜ(φ)`, and every constant outside
`Uᶜ(φ)` is below `ν_M(s)`. The pinning term, when it is a term, pins `φ`. Two terms pinning
`φ` have the same value, and that value is the join of the constants outside `Uᶜ(φ)`.
`P.Pinned`: every atom of `Ω(M)` other than `⊖_C` is pinned by some term.

**Correspondence.** *Exact*. `T_φ` is the set `φ.Ucᶜ`; for `φ ≠ ⊖_C` it is non-empty, and it
is a term exactly when `FullPinMem` holds. Pinning duples have no name: they appear as
`({c}, φ.Ucᶜ)`. `Pinned` is not in the paper; it names the hypothesis under which the paper
obtains `R(M) = WR(M)` (after Prop 4.11, and Cor 4.28).

## Theorem 4.3 — complete semilattices
`theorem:complete_semilattice_atom_join` · `Presentation.thm_4_3` · IASPinned.lean

**Paper.** "Let `M` be a complete atomized semilattice. Assume that `M` is atomized by a set
of atoms `A`. Then, the sets `A ∖ {φ}` and `A ∪ {φ}` both atomize `M` if and only if `φ` is a
union of atoms of `A` different from `φ`."

**Lean.**

```lean
-- Presentation.thm_4_3 · IASPinned.lean
theorem thm_4_3 {P : Presentation C M} (hT : P.T.IsComplete) {A : Set (Atom C)}
    (h : Atomizes P A) (φ : Atom C) : P.Removable A φ ↔ Reducible φ A

-- thm_4_3_theory · IASPinningTerms.lean
theorem thm_4_3_theory {T : TermSet C} (hT : T.IsComplete) (A : Set (Atom C))
    {φ : Atom C} (hne : φ.Ucᶜ.Nonempty) :
    (posTh T (A \ {φ}) = posTh T A ∧ posTh T (insert φ A) = posTh T A) ↔
      Reducible φ A
```

**Reading.** If every non-empty set of constants is a term and `A` atomizes `M`: `A ∖ {φ}`
and `A ∪ {φ}` both atomize `M` if and only if `φ` is a union of atoms of `A` different from
`φ`. For every atom `φ`, the zero atom included.

**Correspondence.** *Exact*, with "complete" as the convention of §4.

**Proof.** The paper's, with the pinning duples `(c, T_φ)`; for `⊖_C`, whose pinning term
does not exist, by the remark after Def 4.7.

## Proposition 4.5 — redundancy relative to an atomization
`proposition:redundancy_if_complete` · `Presentation.prop_4_5` · IASPinned.lean

**Paper.** "Let `M` be a complete semilattice over a set of constants `C` atomized by a set
`A` of atoms. Let `φ` be an atom over `C`. Then `φ` is a union of atoms of `A` different from
`φ` if and only if `φ` is a union of atoms of `Ω(M)` different from `φ`."

**Lean.**

```lean
-- Presentation.prop_4_5 · IASPinned.lean
theorem prop_4_5 {P : Presentation C M} (hT : P.T.IsComplete) {A : Set (Atom C)}
    (h : Atomizes P A) (φ : Atom C) : Reducible φ A ↔ Reducible φ P.Omega

-- prop_4_5_theory · IASPinningTerms.lean
theorem prop_4_5_theory {T : TermSet C} (hT : T.IsComplete) (A : Set (Atom C))
    (φ : Atom C) :
    Reducible φ A ↔ Reducible φ (Omega T A)
```

**Reading.** As stated: `Reducible φ A ↔ Reducible φ P.Omega`, for a complete `M` atomized
by `A`.

**Correspondence.** *Exact*.

**Proof.** The paper's, through Thm 4.3.

## Theorem 4.6 — when an atom can be removed and added
`theorem:weakly_redundant_removable` · `Presentation.thm_4_6` · IASRemovability.lean

**Paper.** "Let `A` be a set of atoms atomizing `M` and let `φ` be an atom. The sets
`A ∖ {φ}` and `A ∪ {φ}` both atomize `M` if and only if for every constant `c ∈ Uᶜ(φ)` and
every `t ∈ T` with `C(t) ⊆ C ∖ Uᶜ(φ)`, there is an atom `ψ ∈ A` such that `ψ ≠ φ`, `ψ < c`,
`ψ ≮ t`, and for every constant `c ∈ Uᶜ(φ)` there is an atom `ψ ∈ A` such that `ψ ≠ φ`,
`ψ < c`."

**Lean.**

```lean
-- Presentation.thm_4_6 · IASRemovability.lean
theorem thm_4_6 {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A) (φ : Atom C) :
    P.Removable A φ ↔
      (∀ c ∈ φ.Uc, ∀ t : Free P.T, t.constants ⊆ φ.Ucᶜ →
          ∃ ψ ∈ A, ψ ≠ φ ∧ c ∈ ψ.Uc ∧ ¬ ψ.loSet t.constants) ∧
        ∀ c ∈ φ.Uc, ∃ ψ ∈ A, ψ ≠ φ ∧ c ∈ ψ.Uc

-- WeaklyRedundant · IASRedundancy.lean
def WeaklyRedundant (T : TermSet C) (W : Set (Atom C)) (φ : Atom C) : Prop :=
  (∀ (c : C) (X : Set C), T.mem X → Discriminates φ ({c}, X) →
      ∃ ψ ∈ W, ψ ≠ φ ∧ Discriminates ψ ({c}, X)) ∧
    ∀ c ∈ φ.Uc, ∃ ψ ∈ W, ψ ≠ φ ∧ c ∈ ψ.Uc

-- Presentation.removable_iff_weaklyRedundant · IASRemovability.lean
theorem removable_iff_weaklyRedundant {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) (φ : Atom C) : P.Removable A φ ↔ WeaklyRedundant P.T A φ

-- Presentation.wrM_eq_remM · IASRemovability.lean
theorem wrM_eq_remM (P : Presentation C M) : P.WRM = P.RemM
```

**Reading.** `thm_4_6` is the statement, with "`ψ < c`" written `c ∈ ψ.Uc`.
`WeaklyRedundant T W φ` is the pair of conditions of Def 4.7 relative to a set of atoms `W`;
for `W = A` it is equivalent to the right-hand side (`removable_iff_weaklyRedundant`). For
`A = Ω(M)`: the atoms weakly redundant with `M` are those `φ` for which `Ω(M) ∖ {φ}` and
`Ω(M) ∪ {φ}` atomize `M` (`wrM_eq_remM`; `P.RemM` is `P.RemSet P.Omega`).

**Correspondence.** *Exact*.

**Proof.** The paper's: the first condition is what (AS3) needs, the second what (AS6)
needs.

## Definition 4.7 — redundant, weakly redundant, and their negations
`definition:redundancy` · `Presentation.RM`, `Presentation.WRM`, `Presentation.NRM`, `Presentation.NWRM` · IASRemovability.lean

**Paper.** "We say that `φ` is: *redundant with `M`* if `φ` is a union of atoms of `Ω(M)`
different from `φ`; *weakly redundant with `M`* if for every constant `c ∈ C` and every term
`t ∈ T` such that `φ` discriminates `(c, t)` there is an atom `ψ ∈ Ω(M)` different from `φ`
that also discriminates `(c, t)`, and for every constant `c ∈ Uᶜ(φ)` there is an atom
`ψ ∈ Ω(M)` different from `φ` with `ψ < c`; *non-redundant with `M`* if `φ ∈ Ω(M)` and `φ` is
not redundant with `M`; *non-weakly-redundant with `M`* if `φ ∈ Ω(M)` and `φ` is not weakly
redundant with `M`. The sets of atoms redundant with `M`, weakly redundant with `M`,
non-redundant with `M`, and non-weakly-redundant with `M` are respectively denoted by
`R(M)`, `WR(M)`, `NR(M)`, and `NWR(M)`."

**Lean.**

```lean
-- WeaklyRedundant · IASRedundancy.lean
def WeaklyRedundant (T : TermSet C) (W : Set (Atom C)) (φ : Atom C) : Prop :=
  (∀ (c : C) (X : Set C), T.mem X → Discriminates φ ({c}, X) →
      ∃ ψ ∈ W, ψ ≠ φ ∧ Discriminates ψ ({c}, X)) ∧
    ∀ c ∈ φ.Uc, ∃ ψ ∈ W, ψ ≠ φ ∧ c ∈ ψ.Uc

-- IrrSet · IASRedundancy.lean
def IrrSet (W : Set (Atom C)) : Set (Atom C) := W \ RdcSet W

-- WRSet · IASRedundancy.lean
def WRSet (T : TermSet C) (W : Set (Atom C)) : Set (Atom C) := {φ | WeaklyRedundant T W φ}

-- Presentation.RM · IASRemovability.lean
def RM (P : Presentation C M) : Set (Atom C) := RdcSet P.Omega

-- Presentation.WRM · IASRemovability.lean
def WRM (P : Presentation C M) : Set (Atom C) := WRSet P.T P.Omega

-- Presentation.NRM · IASRemovability.lean
def NRM (P : Presentation C M) : Set (Atom C) := IrrSet P.Omega

-- Presentation.NWRM · IASRemovability.lean
def NWRM (P : Presentation C M) : Set (Atom C) :=
  {φ | φ ∈ P.Omega ∧ ¬ WeaklyRedundant P.T P.Omega φ}
```

```lean
-- RedundantM · IASRedundancy.lean
def RedundantM (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  Reducible φ (Omega T A)

-- WeaklyRedundantM · IASRedundancy.lean
def WeaklyRedundantM (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  WeaklyRedundant T (Omega T A) φ

-- NonRedundantM · IASRedundancy.lean
def NonRedundantM (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  φ ∈ Omega T A ∧ ¬ RedundantM T A φ

-- NonWeaklyRedundantM · IASRedundancy.lean
def NonWeaklyRedundantM (T : TermSet C) (A : Set (Atom C)) (φ : Atom C) : Prop :=
  φ ∈ Omega T A ∧ ¬ WeaklyRedundantM T A φ
```

**Reading.** `P.RM` is the set of the atoms that are unions of atoms of `Ω(M)` different from
themselves. `P.WRM` is the set of the atoms satisfying the two conditions of
`WeaklyRedundant` for `W = Ω(M)`: every duple `({c}, X)`, `X` a term, that `φ` discriminates
is discriminated by an atom of `Ω(M)` other than `φ`; and every constant of `Uᶜ(φ)` is in
`Uᶜ(ψ)` for an atom `ψ` of `Ω(M)` other than `φ`. `P.NRM` is `Ω(M) ∖ R(M)`, and `P.NWRM` the
set of the atoms of `Ω(M)` that are not weakly redundant. The second block is the same four
notions carrier-free, as predicates on an atom.

**Correspondence.** *Exact*. The first condition of weak redundancy alone has a name of its
own in the library, `WRDiscr` (`WRDiscrM` for `Ω(M)`), because most proofs work with it; for
`φ ≠ ⊖_C` it is equivalent to weak redundancy, as the paper remarks after the definition
("the second condition of weak redundancy only matters for the zero atom";
`weaklyRedundantM_iff_wrDiscrM_of_ne_zero`). No numbered statement is stated with it.

## Lemma 4.8 — redundant and weakly redundant atoms are compatible
`lemma:redundant_implies_in_model` · `Presentation.lem_4_8` · IASRemovability.lean

**Paper.** "If `φ` is redundant or weakly redundant with `M`, `φ ∈ Ω(M)`."

**Lean.**

```lean
-- Presentation.lem_4_8 · IASRemovability.lean
theorem lem_4_8 (P : Presentation C M) {φ : Atom C} (h : φ ∈ P.RM ∨ φ ∈ P.WRM) :
    φ ∈ P.Omega

-- lem_4_8_theory · IASRedundancy.lean
theorem lem_4_8_theory {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (h : RedundantM T A φ ∨ WeaklyRedundantM T A φ) : φ ∈ Omega T A
```

**Reading.** As stated.

**Correspondence.** *Exact*.

## Proposition 4.9 — non-weakly-redundant atoms
no label in the text · `Presentation.prop_4_9` · IASRemovability.lean

**Paper.** "An atom `φ ∈ Ω(M)` is non-weakly-redundant if and only if there exists a duple
`r` of `M` such that `M ⊨ r⁻` and such that `φ` is the only atom compatible with `M`
discriminating `r`, or there exists a constant `c` such that `φ` is the only atom compatible
with `M` lower than `c`."

**Lean.**

```lean
-- Presentation.prop_4_9 · IASRemovability.lean
theorem prop_4_9 (P : Presentation C M) {φ : Atom C} (hφ : φ ∈ P.Omega) :
    φ ∈ P.NWRM ↔
      (∃ r : Duple C, IsDupleOf P.T r ∧ r ∈ P.negTh ∧
          (∀ ψ ∈ P.Omega, Discriminates ψ r → ψ = φ) ∧ Discriminates φ r) ∨
        ∃ c ∈ φ.Uc, ∀ ψ ∈ P.Omega, c ∈ ψ.Uc → ψ = φ

-- prop_4_9_theory · IASRedundancy.lean
theorem prop_4_9_theory {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (hφ : φ ∈ Omega T A) :
    NonWeaklyRedundantM T A φ ↔
      (∃ r : Duple C, IsDupleOf T r ∧ r ∈ negTh T A ∧
          (∀ ψ ∈ Omega T A, Discriminates ψ r → ψ = φ) ∧ Discriminates φ r) ∨
        ∃ c ∈ φ.Uc, ∀ ψ ∈ Omega T A, c ∈ ψ.Uc → ψ = φ
```

**Reading.** For `φ ∈ Ω(M)`: `φ ∈ NWR(M)` if and only if either some negative duple `r` of
`M` is discriminated by `φ` and by no other atom of `Ω(M)`, or some constant `c ∈ Uᶜ(φ)` is
in the upper constant segment of no other atom of `Ω(M)`.

**Correspondence.** *Exact*; "the only atom discriminating `r`" is spelled as "`φ`
discriminates `r`, and every atom of `Ω(M)` discriminating `r` is `φ`".

## Corollary 4.10 — the intersection of all atomizations
`corollary:every_atomization_contains_non-weekly_redundant` · `Presentation.cor_4_10`, `Presentation.cor_4_10_subset`, `Presentation.cor_4_10_least` · IASRemovability.lean

**Paper.** "Then `NWR(M)` is the intersection of all atomizations of `M`; in particular,
`NWR(M) ⊆ A` for every atomization `A` of `M`. Consequently, `M` has a least atomization if
and only if `NWR(M)` atomizes `M`, and in that case the least atomization is `NWR(M)`."

**Lean.**

```lean
-- Presentation.cor_4_10 · IASRemovability.lean
theorem cor_4_10 (P : Presentation C M) :
    P.NWRM = ⋂₀ {A : Set (Atom C) | Atomizes P A}

-- Presentation.cor_4_10_subset · IASRemovability.lean
theorem cor_4_10_subset {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A) :
    P.NWRM ⊆ A

-- Presentation.IsLeastAtomization · IASRemovability.lean
def IsLeastAtomization (P : Presentation C M) (A : Set (Atom C)) : Prop :=
  Atomizes P A ∧ ∀ B : Set (Atom C), Atomizes P B → A ⊆ B

-- Presentation.cor_4_10_least · IASRemovability.lean
theorem cor_4_10_least (P : Presentation C M) :
    (∃ A : Set (Atom C), P.IsLeastAtomization A) ↔ Atomizes P P.NWRM

-- Presentation.IsLeastAtomization.eq_nwrM · IASRemovability.lean
theorem IsLeastAtomization.eq_nwrM {P : Presentation C M} {A : Set (Atom C)}
    (hA : P.IsLeastAtomization A) : A = P.NWRM
```

**Reading.** `NWR(M)` is the intersection of the sets of atoms that atomize `M`; it is
contained in each of them. `P.IsLeastAtomization A`: `A` atomizes `M` and is contained in
every set that atomizes `M`. Such an `A` exists if and only if `NWR(M)` atomizes `M`; and
then `A = NWR(M)`.

**Correspondence.** *Exact*, the four sentences.

**Proof.** The paper's, from Thm 4.6.

## Proposition 4.11 — redundant and weakly redundant
`proposition:redundancy_and_weak_redundancy` · `Presentation.prop_4_11_1`, `Presentation.prop_4_11_2` · IASRemovability.lean, IASPinned.lean

**Paper.** "Let `φ ∈ Ω(M)` be an atom. (1) If `φ` is redundant, it is weakly redundant.
(2) If `φ` is weakly redundant and some term of `T` pins `φ`, it is redundant." After it:
"if `M` is a complete semilattice … an atom is redundant in `M` if and only if it is weakly
redundant … Thus, if `M` is complete, `NR(M) = NWR(M)`, so, by Corollary 4.10, `NR(M)` is
contained in every atomization of `M`, and `M` has a least atomization if and only if `NR(M)`
atomizes `M`."

**Lean.**

```lean
-- Presentation.prop_4_11_1 · IASRemovability.lean
theorem prop_4_11_1 (P : Presentation C M) : P.RM ⊆ P.WRM

-- Presentation.prop_4_11_2 · IASPinned.lean
theorem prop_4_11_2 {P : Presentation C M} {s : Free P.T} {φ : Atom C} (hs : P.Pins s φ)
    (h : φ ∈ P.WRM) : φ ∈ P.RM
```

```lean
-- Presentation.rM_eq_wrM_of_isComplete · IASPinned.lean
theorem rM_eq_wrM_of_isComplete [Nonempty C] {P : Presentation C M} (hT : P.T.IsComplete) :
    P.RM = P.WRM

-- Presentation.nrM_eq_nwrM_of_isComplete · IASPinned.lean
theorem nrM_eq_nwrM_of_isComplete [Nonempty C] {P : Presentation C M}
    (hT : P.T.IsComplete) : P.NRM = P.NWRM

-- Presentation.nrM_subset_of_atomizes_of_isComplete · IASPinned.lean
theorem nrM_subset_of_atomizes_of_isComplete [Nonempty C] {P : Presentation C M}
    (hT : P.T.IsComplete) {A : Set (Atom C)} (h : Atomizes P A) : P.NRM ⊆ A

-- Presentation.exists_isLeastAtomization_iff_of_isComplete · IASPinned.lean
theorem exists_isLeastAtomization_iff_of_isComplete [Nonempty C] {P : Presentation C M}
    (hT : P.T.IsComplete) :
    (∃ A : Set (Atom C), P.IsLeastAtomization A) ↔ Atomizes P P.NRM
```

**Reading.** (1) `R(M) ⊆ WR(M)`. (2) If a term `s` pins `φ` and `φ` is weakly redundant, `φ`
is redundant. Second block, for a complete `M`: `R(M) = WR(M)`; `NR(M) = NWR(M)`; `NR(M)` is
contained in every atomization; and `M` has a least atomization if and only if `NR(M)`
atomizes it.

**Correspondence.** *Exact*. The hypothesis `φ ∈ Ω(M)` is not written: it follows from either
form of redundancy (Lem 4.8).

**Proof.** The paper's.

## Proposition 4.12 — non-weakly-redundant atoms are the pinned non-redundant ones
`proposition:NWR_pinned` · `Presentation.prop_4_12` · IASClassification.lean

**Paper.** "Let `φ ∈ Ω(M)`, `φ ≠ ⊖_C`. Then `φ` is non-weakly-redundant if and only if `φ` is
non-redundant and some term of `T` pins `φ`." After it: the atoms that are non-redundant and
weakly redundant are the non-redundant atoms other than `⊖_C` that no term pins.

**Lean.**

```lean
-- Presentation.prop_4_12 · IASClassification.lean
theorem prop_4_12 [Nonempty C] (P : Presentation C M) {φ : Atom C} (_hφ : φ ∈ P.Omega)
    (hne : φ ≠ Atom.zero C) :
    φ ∈ P.NWRM ↔ φ ∈ P.NRM ∧ ∃ t : Free P.T, P.Pins t φ

-- Presentation.nrM_diff_nwrM · IASClassification.lean
theorem nrM_diff_nwrM [Nonempty C] (P : Presentation C M) :
    P.NRM \ P.NWRM =
      {φ | φ ∈ P.NRM ∧ φ ≠ Atom.zero C ∧ ¬ ∃ t : Free P.T, P.Pins t φ}
```

**Reading.** As stated; and `NR(M) ∖ NWR(M)` is the set of the atoms of `NR(M)` other than
`⊖_C` that no term pins.

**Correspondence.** *Exact*. The hypothesis `φ ∈ Ω(M)` is not used (both sides imply it); it
is kept, as `_hφ`.

**Proof.** The paper's, with the atom `φ′ :< {d : M ⊨ (d ≰ t)}` (`pinAtom`).

## Definition 4.14 — finite, infinite, cofinite and coinfinite atoms
no label in the text · `Atom.Uc` · IASAtoms.lean

**Paper.** "We say that `φ` is: *finite* if `Uᶜ(φ)` is finite; *infinite* if `Uᶜ(φ)` is
infinite; *cofinite* if `C ∖ Uᶜ(φ)` is finite; *coinfinite* if `C ∖ Uᶜ(φ)` is infinite."

**Lean.** No declaration: the four conditions are written where they are used, as
`φ.Uc.Finite`, `φ.Uc.Infinite`, `φ.Ucᶜ.Finite`, `φ.Ucᶜ.Infinite`.

**Reading.** `φ.Uc` is `Uᶜ(φ)` and `φ.Ucᶜ` its complement in `C`.

**Correspondence.** *Exact*.

## Proposition 4.15 — atomizations by finite atoms
`proposition:finite_constant_segments_non_redundant` · `Presentation.prop_4_15` · IASAtomCardinality.lean

**Paper.** "Let `M` be a semilattice. Assume that `M` can be atomized by a set of finite
atoms `A`. Then `M` is atomized by `NR(M)`."

**Lean.**

```lean
-- Presentation.prop_4_15 · IASAtomCardinality.lean
theorem prop_4_15 {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A)
    (hfin : ∀ φ ∈ A, φ.Uc.Finite) : Atomizes P P.NRM

-- Presentation.isJoinOf_nrM_of_finite · IASAtomCardinality.lean
theorem isJoinOf_nrM_of_finite (P : Presentation C M) {φ : Atom C} (hφ : φ ∈ P.Omega)
    (hfin : φ.Uc.Finite) : IsJoinOfAtoms φ P.NRM

-- prop_4_15_theory · IASAtomCardinality.lean
theorem prop_4_15_theory (T : TermSet C) {A : Set (Atom C)}
    (hfin : ∀ φ ∈ A, φ.Uc.Finite) :
    posTh T (NRSetM T A) = posTh T A ∧
      (Spawns T A → Spawns T (NRSetM T A))
```

**Reading.** If `A` atomizes `M` and every atom of `A` is finite, `NR(M)` atomizes `M`. On
the way: every finite atom compatible with `M` is a union of atoms of `NR(M)`.

**Correspondence.** *Exact*.

**Proof.** The paper's: a redundant finite atom is a union of atoms with strictly smaller
upper constant segments, and the process ends because the atoms are finite; then Prop 4.1.
The process is an induction on the size of `Uᶜ(φ)`.

## Corollary 4.16 — finite atoms after a full crossing
`corollary:finite-implies-finite-after-crossing` · `Presentation.cor_4_16` · IASAtomCardinality.lean

**Paper.** "Let `M` be a semilattice atomized by a set of finite atoms `A`. Let `r` be a
duple of `M`. Then `□_r M` can also be atomized by a set of finite atoms. In particular, it
is atomized by `NR(□_r M)`."

**Lean.**

```lean
-- Presentation.cor_4_16 · IASAtomCardinality.lean
theorem cor_4_16 {P : Presentation C M} {A : Set (Atom C)} (_h : Atomizes P A)
    (hfin : ∀ φ ∈ A, φ.Uc.Finite) {r : Duple C} (_hr : IsDupleOf P.T r)
    {N : Type w} [SemilatticeSup N] {Q : Presentation C N}
    (hQ : Atomizes Q (fullCross A r)) :
    (∀ χ ∈ fullCross A r, χ.Uc.Finite) ∧ Atomizes Q Q.NRM

-- cor_4_16_theory · IASAtomCardinality.lean
theorem cor_4_16_theory (T : TermSet C) {A : Set (Atom C)}
    (hfin : ∀ φ ∈ A, φ.Uc.Finite) (r : Duple C) :
    (∀ χ ∈ fullCross A r, χ.Uc.Finite) ∧
      posTh T (NRSetM T (fullCross A r)) = posTh T (fullCross A r) ∧
      (Spawns T (fullCross A r) → Spawns T (NRSetM T (fullCross A r)))
```

**Reading.** `Q` presents a semilattice atomized by the full crossing of `r` in `A`
(Def 3.10), that is, `□_r M`. Then every atom of that full crossing is finite, and `NR(□_r M)`
atomizes `□_r M`.

**Correspondence.** *Encoded*: `□_r M` is any semilattice atomized by `fullCross A r`, which
determines it up to isomorphism (Prop 2.21). The hypotheses that `A` atomizes `M` and that
`r` is a duple of `M` are not used and are kept as `_h` and `_hr`.

## Corollary 4.17 — `F_{C;T}(R)` for a finite `R`
`corollary:finite_theory_non_redundant` · `Presentation.cor_4_17` · IASAtomCardinality.lean

**Paper.** "Let `C` be a set of constants, `T` a set of terms over `C` and `R` a finite set
of duples of `T`. Then `F_{C;T}(R)` is atomized by its non-redundant atoms." After it: "in
the case of complete models, this equivalently tells us that the model is atomized by its
non-weakly-redundant atoms, which then form its least atomization, Corollary 4.10."

**Lean.**

```lean
-- Presentation.cor_4_17 · IASAtomCardinality.lean
theorem cor_4_17 {P : Presentation C M} (R : List (Duple C))
    (hR : ∀ r ∈ R, IsDupleOf P.T r) {A : Set (Atom C)} (h : Atomizes P A)
    (hA : IsFreest P.T {d | d ∈ R} A) : Atomizes P P.NRM

-- cor_4_17_crossList · IASAtomCardinality.lean
theorem cor_4_17_crossList {T : TermSet C} (R : List (Duple C))
    (hR : ∀ r ∈ R, IsDupleOf T r) :
    (∀ χ ∈ crossList (singletonAtoms C) R, χ.Uc.Finite) ∧
      IsFreest T {d | d ∈ R} (crossList (singletonAtoms C) R) ∧
      posTh T (NRSetM T (crossList (singletonAtoms C) R)) =
        posTh T (crossList (singletonAtoms C) R) ∧
      Spawns T (NRSetM T (crossList (singletonAtoms C) R))

-- Presentation.isLeastAtomization_nwrM_of_isFreest_of_isComplete · IASAtomCardinality.lean
theorem isLeastAtomization_nwrM_of_isFreest_of_isComplete [Nonempty C] {P : Presentation C M}
    (hT : P.T.IsComplete) (R : List (Duple C)) (hR : ∀ r ∈ R, IsDupleOf P.T r)
    {A : Set (Atom C)} (h : Atomizes P A) (hA : IsFreest P.T {d | d ∈ R} A) :
    P.IsLeastAtomization P.NWRM
```

**Reading.** `R` is a list of duples of `M`, and `M` is atomized by a set `A` that is freest
for `R` (Def 3.12): `M` is `F_{C;T}(R)`. Then `NR(M)` atomizes `M`. Carrier-free: the set of
atoms obtained from the atoms `ψ_c` by crossing the duples of `R` consists of finite atoms,
is freest for `R`, and its non-redundant atoms have its positive theory and satisfy (AS6). If
moreover `M` is complete, `NWR(M)` is the least atomization of `M`.

**Correspondence.** *Encoded*: a finite set is a list, and "`M = F_{C;T}(R)`" is the
hypothesis `hA`.

**Proof.** The paper's: `F_{C;T}(∅)` is atomized by the finite atoms `ψ_c` (Prop 2.18);
Thm 3.13 and Cor 4.16, once for each duple; Prop 4.15.

## Proposition 4.18 — decompositions of `Ω(M)`
`proposition:compatible_atoms_decomposition` · `Presentation.prop_4_18_1`, `Presentation.prop_4_18_2` · IASRemovability.lean

**Paper.** "(1) `Ω(M)` is the union of the set of redundant atoms with `M` and the set of
atoms non-redundant with `M`. (2) `Ω(M)` is the union of the set of weakly redundant atoms
with `M` and the set of atoms non-redundant with `M`."

**Lean.**

```lean
-- Presentation.prop_4_18_1 · IASRemovability.lean
theorem prop_4_18_1 (P : Presentation C M) :
    P.Omega = P.RM ∪ P.NRM

-- Presentation.prop_4_18_2 · IASRemovability.lean
theorem prop_4_18_2 (P : Presentation C M) : P.Omega = P.WRM ∪ P.NRM
```

**Reading.** `Ω(M) = R(M) ∪ NR(M)` and `Ω(M) = WR(M) ∪ NR(M)`.

**Correspondence.** *Exact*.

## Proposition 4.19 — completions and positive duples
`proposition:completion_atomization_base` · `Presentation.prop_4_19_1`, `Presentation.prop_4_19_2` · IASFreestCompletion.lean

**Paper.** "Let `S` be a semilattice over a constant set `C` with terms `T`, and let `M` be a
complete semilattice over `C`. (1) `M` is a completion of `S` if and only if `S` and `M` have
the same positive duples over `T`. (2) If `M` is a completion of `S`, any atomization of `M`
is also an atomization of `S`."

**Lean.**

```lean
variable {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
-- Presentation.prop_4_19_1 · IASFreestCompletion.lean
theorem prop_4_19_1 {P : Presentation C M} {Q : Presentation C N} (hT : Q.T.IsComplete) :
    P.HasCompletion Q ↔ ∀ r : Duple C, IsDupleOf P.T r → (r ∈ P.posTh ↔ r ∈ Q.posTh)

-- Presentation.prop_4_19_2 · IASFreestCompletion.lean
theorem prop_4_19_2 {P : Presentation C M} {Q : Presentation C N}
    (hc : P.HasCompletion Q) {B : Set (Atom C)} (hB : Atomizes Q B) : Atomizes P B

-- Presentation.omega_subset_of_hasCompletion · IASFreestCompletion.lean
theorem omega_subset_of_hasCompletion {P : Presentation C M} {Q : Presentation C N}
    (hc : P.HasCompletion Q) : Q.Omega ⊆ P.Omega
```

**Reading.** `P` presents `S` and `Q` presents `M`, whose terms are all the non-empty sets of
constants. (1) `M` is a completion of `S` (Def 2.9) if and only if every duple of `T` is
positive in `S` exactly when it is positive in `M`. (2) If `M` is a completion of `S`, every
set of atoms that atomizes `M` atomizes `S`; hence `Ω(M) ⊆ Ω(S)`.

**Correspondence.** *Exact*; "a complete semilattice over `C`" is the convention of §4.

## Definition 4.20 — completely equivalent atomizations
no label in the text · `CompletelyEquivalent` · IASCompletions.lean

**Paper.** "We say that two atomizations `A₁` and `A₂` of `S` are *completely equivalent* if
the complete semilattices they spawn have the same positive theories over the set of every
duple over `C`, with finite or infinite terms."

**Lean.**

```lean
-- CompletelyEquivalent · IASCompletions.lean
def CompletelyEquivalent (A₁ A₂ : Set (Atom C)) : Prop :=
  posTh (TermSet.all C) A₁ = posTh (TermSet.all C) A₂
```

**Reading.** `A₁` and `A₂` have the same positive theory with respect to the set of all
non-empty sets of constants as terms.

**Correspondence.** *Exact*: the complete semilattice spawned by `A_i` is
`spawned (TermSet.all C) A_i`, whose positive theory is `posTh (TermSet.all C) A_i`.

## Proposition 4.21 — completely equivalent atomizations share their non-redundant atoms
no label in the text · `Presentation.prop_4_21` · IASFreestCompletion.lean

**Paper.** "Let `S` be a semilattice and let `A₁` and `A₂` be completely equivalent
atomizations of `S`. Then, `A₁ ∩ NR(S) = A₂ ∩ NR(S)` and `A₁ ∩ NWR(S) = A₂ ∩ NWR(S)`."

**Lean.**

```lean
variable {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
-- Presentation.prop_4_21 · IASFreestCompletion.lean
theorem prop_4_21 {P : Presentation C M} {A₁ A₂ : Set (Atom C)} (h₁ : Atomizes P A₁)
    (h₂ : Atomizes P A₂) (heq : CompletelyEquivalent A₁ A₂) :
    A₁ ∩ P.NRM = A₂ ∩ P.NRM ∧ A₁ ∩ P.NWRM = A₂ ∩ P.NWRM
```

**Reading.** As stated.

**Correspondence.** *Exact*.

## Theorem 4.22 — the freest completion
`theorem:freest_completion` · `Presentation.IsFreestCompletion`, `Presentation.thm_4_22`, `Presentation.IsFreestCompletion.atomizes_Omega` · IASFreestCompletion.lean

**Paper.** Before it: "We say that a completion of `S` is the *freest completion* of `S` if
it is freer or as free as every completion of `S`, Definition 3.5; it is unique up to an
interpretation-preserving isomorphism". The theorem: "Let `S` be a semilattice over a set of
constants `C` with terms `T`. Then, `Ω(S)` is an atomization for the freest completion of
`S`."

**Lean.**

```lean
variable {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
-- Presentation.IsFreestCompletion · IASFreestCompletion.lean
def IsFreestCompletion (P : Presentation C M) (Q : Presentation C N) : Prop :=
  P.HasCompletion Q ∧
    ∀ (N' : Type u) [SemilatticeSup N'] (Q' : Presentation C N'),
      P.HasCompletion Q' → FreerOrAsFree Q Q'

-- Presentation.thm_4_22 · IASFreestCompletion.lean
theorem thm_4_22 (P : Presentation C M) :
    IsFreestCompletion P (spawned (TermSet.all C) P.Omega)

-- Presentation.thm_4_22_Omega_atomizes · IASFreestCompletion.lean
theorem thm_4_22_Omega_atomizes [Nonempty C] (P : Presentation C M) :
    Atomizes (spawned (TermSet.all C) P.Omega) P.Omega

-- Presentation.IsFreestCompletion.atomizes_Omega · IASFreestCompletion.lean
theorem IsFreestCompletion.atomizes_Omega [Nonempty C] {P : Presentation C M}
    {Q : Presentation C N} (h : IsFreestCompletion P Q) : Atomizes Q P.Omega

-- Presentation.IsFreestCompletion.interpIso · IASFreestCompletion.lean
theorem IsFreestCompletion.interpIso {P : Presentation C M} {Q₁ : Presentation C N}
    {N₂ : Type w'} [SemilatticeSup N₂] {Q₂ : Presentation C N₂}
    (h₁ : IsFreestCompletion P Q₁) (h₂ : IsFreestCompletion P Q₂) :
    InterpIso Q₁ Q₂
```

**Reading.** `P.IsFreestCompletion Q`: `Q` presents a completion of `S`, freer or as free as
every completion of `S`. The semilattice spawned by `Ω(S)` with all non-empty sets of
constants as terms is a freest completion of `S`, and `Ω(S)` atomizes it. Every freest
completion of `S` is atomized by `Ω(S)`. Two freest completions are isomorphic by an
interpretation-preserving isomorphism.

**Correspondence.** *Encoded*: "the" freest completion is any `Q` with the property; the
theorem is stated both for the one that `Ω(S)` spawns and for an arbitrary one. In the
definition, the completions compared with `Q` have their carrier in the universe of `C`
(§4.11 of the guide); `IsFreestCompletion.freerOrAsFree` removes the restriction.

**Proof.** The paper's: every atom compatible with a completion of `S` is compatible with
`S`.

## Corollary 4.23 — the freest completion has the same compatible atoms
`corollary:freest_completion_same_atoms` · `Presentation.cor_4_23` · IASFreestCompletion.lean

**Paper.** "Let `S` be a semilattice over a set of constants `C` and let `M` be the freest
completion of `S`. Then, `Ω(M) = Ω(S)`."

**Lean.**

```lean
variable {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
-- Presentation.cor_4_23 · IASFreestCompletion.lean
theorem cor_4_23 [Nonempty C] {P : Presentation C M} {Q : Presentation C N}
    (h : IsFreestCompletion P Q) : Q.Omega = P.Omega

-- Presentation.IsFreestCompletion.nrM_eq · IASFreestCompletion.lean
theorem IsFreestCompletion.nrM_eq [Nonempty C] {P : Presentation C M}
    {Q : Presentation C N} (h : IsFreestCompletion P Q) : Q.NRM = P.NRM
```

**Reading.** If `Q` presents a freest completion of `S`, then `Ω(M) = Ω(S)`; hence also
`NR(M) = NR(S)`.

**Correspondence.** *Exact*.

## Proposition 4.25 — a chain of redundant atoms
`proposition:reduntant_not_union_infinite_atom_chain` · `Presentation.prop_4_25` · IASLimitAtoms.lean

**Paper.** "Let `M` be an atomized semilattice over an infinite set of constants `C`. If `φ`
is redundant with `M` but not equal to a union of atoms non-redundant with `M`, then there is
an infinite ascending chain `φ = φ₀ < φ₁ < φ₂ < ⋯` of distinct redundant atoms with `M`."

**Lean.**

```lean
-- AscendingChain · IASLimitAtoms.lean
def AscendingChain (f : ℕ → Atom C) : Prop :=
  ∀ i, (f (i + 1)).Uc ⊂ (f i).Uc

-- Presentation.prop_4_25 · IASLimitAtoms.lean
theorem prop_4_25 (P : Presentation C M) {φ : Atom C} (hred : φ ∈ P.RM)
    (hnot : ¬ Reducible φ P.NRM) :
    ∃ f : ℕ → Atom C, AscendingChain f ∧ f 0 = φ ∧ ∀ i, f i ∈ P.RM

-- exists_redundantM_notUnionNR_narrower · IASLimitAtoms.lean
theorem exists_redundantM_notUnionNR_narrower {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C} (hred : RedundantM T A φ) (hnot : ¬ Reducible φ (NRSetM T A)) :
    ∃ ψ : Atom C, ψ.Uc ⊂ φ.Uc ∧ RedundantM T A ψ ∧ ¬ Reducible ψ (NRSetM T A)
```

**Reading.** `AscendingChain f`: `Uᶜ(f (i+1))` is strictly contained in `Uᶜ(f i)` for every
`i`, which is `f 0 < f 1 < ⋯` in the order of Def 3.1. If `φ ∈ R(M)` is not a union of atoms
of `NR(M)`, there is such a chain of atoms of `R(M)` starting at `φ`. The step: such a `φ`
has a strictly narrower atom with the same two properties.

**Correspondence.** *Exact*. The atoms of a strictly ascending chain are distinct. "Not equal
to a union of atoms non-redundant with `M`" is `¬ Reducible φ P.NRM`; since `φ` is redundant
it is not in `NR(M)`, so "different from `φ`" adds nothing.

**Proof.** The paper's; one atom is chosen at each step.

## Proposition 4.26 — a chain of terms
`proposition:ascending_chain_terms` · `Presentation.prop_4_26` · IASLimitAtoms.lean

**Paper.** "If `φ` is redundant with `M` but not equal to a union of atoms non-redundant with
`M`, there is an infinite ascending chain of terms of `T`, distinct in `M`, such that
`t₁ < t₂ < t₃ < ⋯`."

**Lean.**

```lean
-- Presentation.prop_4_26 · IASLimitAtoms.lean
theorem prop_4_26 (P : Presentation C M) {φ : Atom C} (hred : φ ∈ P.RM)
    (hnot : ¬ Reducible φ P.NRM) :
    ∃ t : ℕ → Free P.T, ∀ i, P.nu (t i) < P.nu (t (i + 1))

-- prop_4_26_theory · IASLimitAtoms.lean
theorem prop_4_26_theory {T : TermSet C} {A : Set (Atom C)}
    {φ : Atom C}
    (hred : RedundantM T A φ) (hnot : ¬ Reducible φ (NRSetM T A)) :
    ∃ t : ℕ → Set C,
      (∀ i, (t i).Finite ∧ (t i).Nonempty ∧ T.mem (t i)) ∧
      ∀ i, (t i, t (i + 1)) ∈ posTh T A ∧
        (t (i + 1), t i) ∈ negTh T A
```

**Reading.** There is a sequence of terms with `ν_M(t_i) < ν_M(t_{i+1})` for every `i`.
Carrier-free: the terms can be taken finite, with `(t_i, t_{i+1})` positive and
`(t_{i+1}, t_i)` negative.

**Correspondence.** *Exact*; the sequence is indexed from `0`.

**Proof.** The paper's, from the chain of Prop 4.25.

## Corollary 4.27 — without ascending chains of terms
no label in the text · `Presentation.cor_4_27` · IASLimitAtoms.lean

**Paper.** "If there is no infinite ascending chain of terms of `T`, distinct in `M`,
`t₀ < t₁ < t₂ < ⋯`, every redundant atom with `M` is a union of atoms non-redundant with
`M`."

**Lean.**

```lean
-- Presentation.AscendingChainCondition · IASPinned.lean
def AscendingChainCondition (P : Presentation C M) : Prop :=
  ¬ ∃ t : ℕ → Free P.T, ∀ i, P.nu (t i) < P.nu (t (i + 1))

-- Presentation.acc_iff_no_chain · IASPinned.lean
theorem acc_iff_no_chain (P : Presentation C M) :
    P.AscendingChainCondition ↔ ¬ ∃ f : ℕ → M, ∀ i, f i < f (i + 1)

-- Presentation.cor_4_27 · IASLimitAtoms.lean
theorem cor_4_27 (P : Presentation C M) (hacc : P.AscendingChainCondition) {φ : Atom C}
    (hred : φ ∈ P.RM) : Reducible φ P.NRM
```

**Reading.** `P.AscendingChainCondition`: there is no sequence of terms with
`ν_M(t_i) < ν_M(t_{i+1})` for all `i`. Equivalently, `M` has no infinite strictly ascending
sequence of elements, whatever the set of terms. Under it, every atom of `R(M)` is a union of
atoms of `NR(M)`.

**Correspondence.** *Exact*.

## Corollary 4.28 — the least atomization without ascending chains
`corollary:ascending_chain_least_atomization` · `Presentation.cor_4_28` · IASLimitAtoms.lean

**Paper.** "Assume there is no infinite ascending chain of terms of `T`, distinct in `M`.
Then every atom `φ ∈ Ω(M)`, `φ ≠ ⊖_C`, is pinned by a finite term of `T`. Consequently,
`R(M) = WR(M)`, `NR(M) = NWR(M)`, and `NR(M)` is the least atomization of `M`." The paragraph
after it: the hypothesis "does not depend on `T`"; "every non-empty set `U` of constants has
a join in `M`, equal to `ν_M(u₀)` for some finite `u₀ ⊆ U`. Hence `M` is both finitely
generated and complete"; "both readings of `M` have the same compatible atoms and the same
atomizations".

**Lean.**

```lean
-- Presentation.cor_4_28 · IASLimitAtoms.lean
theorem cor_4_28 [Nonempty C] (P : Presentation C M) (hacc : P.AscendingChainCondition) :
    (∀ φ ∈ P.Omega, φ ≠ Atom.zero C →
        ∃ s : Free P.T, s.constants.Finite ∧ P.Pins s φ) ∧
      P.RM = P.WRM ∧ P.NRM = P.NWRM ∧ P.IsLeastAtomization P.NRM
```

```lean
-- Presentation.exists_finite_join_of_acc · IASChainCondition.lean
theorem exists_finite_join_of_acc (P : Presentation C M) (hacc : P.AscendingChainCondition)
    {U : Set C} (hU : U.Nonempty) :
    ∃ u : Free P.T, u.constants ⊆ U ∧ u.constants.Finite ∧
      IsLUB (P.constM '' U) (P.nu u)

-- Presentation.complete_and_finitelyGenerated_of_acc · IASChainCondition.lean
theorem complete_and_finitelyGenerated_of_acc (P : Presentation C M)
    (hacc : P.AscendingChainCondition) : P.Complete ∧ P.FinitelyGenerated

-- Presentation.readings_agree_of_acc · IASChainCondition.lean
theorem readings_agree_of_acc (P₁ P₂ : Presentation C M)
    (hc : ∀ c, P₁.constM c = P₂.constM c) (_hT₁ : P₁.T.IsFinitary)
    (hT₂ : P₂.T.IsComplete) (hacc : P₁.AscendingChainCondition) :
    P₁.Omega = P₂.Omega ∧ ∀ A : Set (Atom C), (Atomizes P₁ A ↔ Atomizes P₂ A)
```

**Reading.** Under the hypothesis: every atom of `Ω(M)` other than `⊖_C` is pinned by a term
with finitely many constants; `R(M) = WR(M)`; `NR(M) = NWR(M)`; and `NR(M)` is the least
atomization. Second block: every non-empty set `U` of constants has a least upper bound,
which is the value of a finite term with constants in `U`; `M` is complete and finitely
generated (Defs 2.1, 2.2); and two presentations of `M` with the same constants, one with
finite terms and one with all non-empty sets as terms, have the same compatible atoms and the
same atomizations.

**Correspondence.** *Exact*. "Both readings of `M`" are two presentations of the same `M`
with the same constants. In `readings_agree_of_acc` the hypothesis that the terms of the
first are finite is not used, and is kept as `_hT₁`.

**Proof.** The paper's: a finite set of constants outside `Uᶜ(φ)` of maximal value pins `φ`;
then Prop 4.11, Cor 4.27, Prop 4.1 and Cor 4.10. The maximal value is obtained by dependent
choice.

## Proposition 4.29 — the atom of a chain
`proposition:limit_atom_finite_generated` · `Presentation.prop_4_29` · IASLimitAtoms.lean

**Paper.** "Let `S` be a finitely generated atomized semilattice over an infinite set of
constants `C`, and let `Φ` be a non-empty chain of atoms in `Ω(S)` with no greatest element,
for instance an infinite ascending chain `φ₀ < φ₁ < φ₂ < ⋯`. If
`U = ∩_{φ∈Φ} Uᶜ(φ) ≠ ∅`, then `ψ :< U` is in `Ω(S)` and is weakly redundant with `S`."

**Lean.**

```lean
-- Presentation.prop_4_29 · IASLimitAtoms.lean
theorem prop_4_29 (P : Presentation C M) (hfin : P.T.IsFinitary) {Φ : Set (Atom C)}
    (hΦ : Φ ⊆ P.Omega) (hΦne : Φ.Nonempty) (hchain : IsChain (· ≤ ·) Φ)
    (hno : ¬ ∃ μ ∈ Φ, ∀ χ ∈ Φ, μ.Uc ⊆ χ.Uc) (hU : (⋂₀ (Atom.Uc '' Φ)).Nonempty) :
    Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU ∈ P.Omega ∧
      Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU ∈ P.WRM

-- Presentation.prop_4_29_clauses · IASLimitAtoms.lean
theorem prop_4_29_clauses (P : Presentation C M) (hfin : P.T.IsFinitary) {Φ : Set (Atom C)}
    (hΦ : Φ ⊆ P.Omega) (hΦne : Φ.Nonempty) (hchain : IsChain (· ≤ ·) Φ)
    (hU : (⋂₀ (Atom.Uc '' Φ)).Nonempty) :
    Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU ∈ P.Omega ∧
      (∀ r : Duple C, IsDupleOf P.T r →
        Discriminates (Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU) r → ∃ φ ∈ Φ, Discriminates φ r) ∧
      ((∀ φ ∈ Φ, φ.Uc ≠ ⋂₀ (Atom.Uc '' Φ)) →
        Atom.ofUc (⋂₀ (Atom.Uc '' Φ)) hU ∈ P.WRM)

-- prop_4_29_ascending · IASLimitAtoms.lean
theorem prop_4_29_ascending {T : TermSet C} {A : Set (Atom C)} (hfin : T.IsFinitary)
    {f : ℕ → Atom C} (hchain : AscendingChain f)
    (hΩ : ∀ i, f i ∈ Omega T A) (hU : (⋂ i, (f i).Uc).Nonempty) :
    Atom.ofUc (⋂ i, (f i).Uc) hU ∈ Omega T A ∧
      WeaklyRedundantM T A (Atom.ofUc (⋂ i, (f i).Uc) hU)
```

**Reading.** The terms are finite; `Φ` is a non-empty set of atoms of `Ω(S)`, a chain for
the order of atoms; no atom of `Φ` has its upper constant segment contained in all the
others (`hno`); and the intersection `U` of the segments is non-empty. Then `ψ :< U` is in
`Ω(S)` and in `WR(S)`. `prop_4_29_clauses` separates what needs `hno`: compatibility, and
the fact that every duple discriminated by `ψ` is discriminated by an atom of `Φ`, hold for
every non-empty chain; weak redundancy needs that `U` is the segment of no atom of `Φ`.
`prop_4_29_ascending` is the case of a sequence `φ₀ < φ₁ < ⋯`.

**Correspondence.** *Exact*. A greatest element of `Φ` for the paper's order (Def 3.1) is an
atom of `Φ` with the smallest upper constant segment, which is how `hno` is written.

**Proof.** The paper's: the sets `C(t) ∩ Uᶜ(φ)`, `φ ∈ Φ`, are finite, non-empty and totally
ordered by inclusion, so there is a least one.

## Definition 4.30 — limit atom
no label in the text · `LimitAtom` · IASLimitAtoms.lean

**Paper.** "A limit atom of `M` is an atom of `Ω(M)` whose upper constant segment is equal to
the non-empty intersection of the upper constant segments of the atoms of a non-empty chain
of atoms with no greatest element."

**Lean.**

```lean
-- LimitAtom · IASLimitAtoms.lean
def LimitAtom (T : TermSet C) (A : Set (Atom C)) (ψ : Atom C) : Prop :=
  ψ ∈ Omega T A ∧ ∃ Φ : Set (Atom C), Φ ⊆ Omega T A ∧ Φ.Nonempty ∧
    (∀ φ ∈ Φ, ∀ χ ∈ Φ, φ.Uc ⊆ χ.Uc ∨ χ.Uc ⊆ φ.Uc) ∧
    (∀ φ ∈ Φ, φ.Uc ≠ ⋂₀ (Atom.Uc '' Φ)) ∧ ψ.Uc = ⋂₀ (Atom.Uc '' Φ)

-- LimitAtom.weaklyRedundantM · IASLimitAtoms.lean
theorem LimitAtom.weaklyRedundantM {T : TermSet C} {A : Set (Atom C)} {ψ : Atom C}
    (hfin : T.IsFinitary) (h : LimitAtom T A ψ) : WeaklyRedundantM T A ψ
```

**Reading.** Carrier-free. `ψ ∈ Ω(M)`, and there is a non-empty set `Φ` of atoms of `Ω(M)`,
totally ordered by the inclusion of upper constant segments, none of whose segments is the
intersection, with `Uᶜ(ψ)` equal to the intersection. In a finitely generated semilattice a
limit atom is weakly redundant (Prop 4.29).

**Correspondence.** *Encoded* on one point: the chain is taken in `Ω(M)`, as in Prop 4.29;
the definition says "a chain of atoms". The intersection is
non-empty because it is `Uᶜ(ψ)`.

## Theorem 4.31 — redundant atoms of a finitely generated semilattice
`theorem:finitely_generated_join_redundant` · `Presentation.thm_4_31` · IASLimitAtoms.lean

**Paper.** "Let `S` be a finitely generated atomized semilattice over an infinite set of
constants `C`. Every atom redundant with `S` is equal to a union of atoms non-redundant with
`S`."

**Lean.**

```lean
-- Presentation.thm_4_31 · IASLimitAtoms.lean
theorem thm_4_31 (P : Presentation C M) (hfin : P.T.IsFinitary) {φ : Atom C}
    (hred : φ ∈ P.RM) : Reducible φ P.NRM

-- thm_4_31_theory · IASLimitAtoms.lean
theorem thm_4_31_theory {T : TermSet C} {A : Set (Atom C)} (hfin : T.IsFinitary)
    {φ : Atom C} (hred : RedundantM T A φ) : Reducible φ (NRSetM T A)
```

**Reading.** If the terms are finite, every atom of `R(S)` is a union of atoms of `NR(S)`.

**Correspondence.** *Exact*.

**Proof.** The paper's, by transfinite recursion: if `φ` were not such a union, a strictly
ascending chain of atoms indexed by the ordinals below the successor cardinal of `2^|C|`
would be built (`atomChain`), with Prop 4.29 at the limit steps, and there are at most
`2^|C|` atoms. A second proof, from the theorem of Birkhoff and Frink, is under Rem 4.32.

## Remark 4.32 — the theorem of Birkhoff and Frink
`remark:Birkhoff_Frink` · `Presentation.IsClosedC`, `Presentation.rem_4_32_compatible_iff_closed`, `Presentation.rem_4_32_thm_4_31_birkhoffFrink` · IASBirkhoffFrink.lean, IASBirkhoffFrinkLattice.lean

**Paper.** "Theorem 4.31 can also be proved from the theorem of Birkhoff and Frink that
every element of the lattice of subalgebras of an algebra with finitary operations, an
algebraic lattice, is a meet of completely meet-irreducible elements. … Call a set `F ⊆ C`
closed if `c ∈ F` whenever `S ⊨ (c ≤ t)` for a term `t` with `C(t) ⊆ F`. Since the terms of
`S` are finite, closedness is a closure property of finite character … For an atom `φ` write
`F_φ = C ∖ Uᶜ(φ)`. The atom `φ` discriminates `(t, s)` exactly when `C(s) ⊆ F_φ` and
`C(t) ⊄ F_φ`, so `φ ∈ Ω(S)` exactly when `F_φ` is closed, and every closed set other than `C`
is `F_φ` for a unique `φ ∈ Ω(S)`. Joins of atoms correspond to intersections,
`F_{▽_i φ_i} = ∩_i F_{φ_i}`, so `φ` is non-redundant with `S` exactly when `F_φ` is
completely meet-irreducible, that is, not an intersection of closed sets different from
`F_φ`. By the theorem of Birkhoff and Frink, `F_φ` is an intersection of completely
meet-irreducible closed sets `F_{ψ_i}`, so `φ = ▽_i ψ_i` with every `ψ_i` non-redundant with
`S`. In these terms, Proposition 4.29, used in the limit step of the proof above, says that
the union of a chain of closed sets is closed."

**Lean.**

```lean
-- Presentation.IsClosedC · IASBirkhoffFrink.lean
def IsClosedC (P : Presentation C M) (F : Set C) : Prop :=
  ∀ s : Free P.T, s.constants ⊆ F → ∀ c, P.constM c ≤ P.nu s → c ∈ F

-- rem_4_32_discriminates_iff · IASBirkhoffFrinkAtoms.lean
theorem rem_4_32_discriminates_iff (φ : Atom C) (r : Duple C) :
    Discriminates φ r ↔ r.2 ⊆ φ.Ucᶜ ∧ ¬ r.1 ⊆ φ.Ucᶜ

-- Presentation.rem_4_32_compatible_iff_closed · IASBirkhoffFrink.lean
theorem rem_4_32_compatible_iff_closed (P : Presentation C M) (_hfin : P.T.IsFinitary)
    (φ : Atom C) : φ ∈ P.Omega ↔ P.IsClosedC φ.Ucᶜ

-- Presentation.rem_4_32_existsUnique · IASBirkhoffFrinkAtoms.lean
theorem rem_4_32_existsUnique (P : Presentation C M) (hfin : P.T.IsFinitary) {F : Set C}
    (hF : P.IsClosedC F) (hne : F ≠ Set.univ) :
    ∃! φ : Atom C, φ ∈ P.Omega ∧ φ.Ucᶜ = F

-- rem_4_32_join · IASBirkhoffFrinkAtoms.lean
theorem rem_4_32_join {ι : Sort*} [Nonempty ι] (f : ι → Atom C) :
    (Atom.iJoin f).Ucᶜ = ⋂ i, (f i).Ucᶜ

-- Presentation.IsCMIClosedC · IASBirkhoffFrinkAtoms.lean
def IsCMIClosedC (P : Presentation C M) (F : Set C) : Prop :=
  P.IsClosedC F ∧ ∀ K : Set (Set C), (∀ G ∈ K, P.IsClosedC G) → F = ⋂₀ K → F ∈ K

-- Presentation.rem_4_32_nr_iff · IASBirkhoffFrinkAtoms.lean
theorem rem_4_32_nr_iff (P : Presentation C M) (hfin : P.T.IsFinitary) (φ : Atom C) :
    φ ∈ P.NRM ↔ P.IsCMIClosedC φ.Ucᶜ
```

```lean
-- Presentation.closureC · IASBirkhoffFrinkLattice.lean
noncomputable def closureC (P : Presentation C M) : ClosureOperator (Set C)

-- Presentation.closureC_isFinitary · IASBirkhoffFrinkLattice.lean
theorem closureC_isFinitary (P : Presentation C M) (hfin : P.T.IsFinitary) :
    P.closureC.IsFinitary

-- Presentation.closureC_isCompactlyGenerated · IASBirkhoffFrinkLattice.lean
theorem closureC_isCompactlyGenerated (P : Presentation C M) (hfin : P.T.IsFinitary) :
    IsCompactlyGenerated P.closureC.Closeds

-- Presentation.rem_4_32_birkhoffFrink · IASBirkhoffFrinkLattice.lean
theorem rem_4_32_birkhoffFrink (P : Presentation C M) (hfin : P.T.IsFinitary) {F : Set C}
    (hF : P.IsClosedC F) : ∃ K : Set (Set C), (∀ G ∈ K, P.IsCMIClosedC G) ∧ F = ⋂₀ K

-- Presentation.rem_4_32_thm_4_31_birkhoffFrink · IASBirkhoffFrinkLattice.lean
theorem rem_4_32_thm_4_31_birkhoffFrink (P : Presentation C M) (hfin : P.T.IsFinitary)
    {φ : Atom C} (hred : φ ∈ P.RM) : Reducible φ P.NRM

-- Presentation.rem_4_32_prop_4_29 · IASBirkhoffFrinkAtoms.lean
theorem rem_4_32_prop_4_29 (P : Presentation C M) (hfin : P.T.IsFinitary)
    {K : Set (Set C)} (hK : ∀ F ∈ K, P.IsClosedC F)
    (hchain : ∀ F ∈ K, ∀ G ∈ K, F ⊆ G ∨ G ⊆ F) : P.IsClosedC (⋃₀ K)
```

**Reading.** First block, the dictionary. `P.IsClosedC F`: for every term whose constants are
in `F`, every constant below its value is in `F`. An atom discriminates `(X, Y)` exactly when
`Y ⊆ F_φ` and `X ⊄ F_φ`. `φ ∈ Ω(S)` if and only if `F_φ` is closed. A closed set other than
`C` is `F_φ` for exactly one `φ ∈ Ω(S)`. `F` of a join is the intersection.
`P.IsCMIClosedC F`: `F` is closed and belongs to every family of closed sets whose
intersection it is. When the terms are finite, `φ ∈ NR(S)` if and only if `F_φ` is
completely meet-irreducible. Second block, the proof. `P.closureC` is the closure operator whose closed
sets are the closed sets; when the terms are finite it is of finite character, and its
closed sets form a compactly generated complete lattice. Every closed set is an intersection
of completely meet-irreducible closed sets. Hence Thm 4.31. Last: the union of a chain of
closed sets is closed.

**Correspondence.** *Exact*, claim by claim. "The lattice of subalgebras of an algebra with
finitary operations" is not built: the closure operator takes the place of the algebra, and
"algebraic lattice" is "compactly generated complete lattice", the hypothesis under which the
decomposition theorem is proved (Part 6). `rem_4_32_thm_4_31_birkhoffFrink` does not use
`thm_4_31`: it is an independent proof. `rem_4_32_prop_4_29` is derived from Prop 4.29.
`rem_4_32_compatible_iff_closed` carries the hypothesis that the terms are finite, unused, as
`_hfin`.

## Proposition 4.33 — atoms of a completion of a finitely generated semilattice
`proposition:completion_finitely_generated_NR` · `Presentation.prop_4_33` · IASFreestCompletion.lean

**Paper.** "Every atom of a completion of a finitely generated semilattice `S` is obtainable
as a join of the non-redundant atoms of `S`." In its proof: "since `Ω(S)` atomizes `S`, `S`
itself is atomized by `NR(S)`, Proposition 4.1."

**Lean.**

```lean
variable {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]
-- Presentation.prop_4_33 · IASFreestCompletion.lean
theorem prop_4_33 (P : Presentation C M) (hfin : P.T.IsFinitary) {Q : Presentation C N}
    (hc : P.HasCompletion Q) {φ : Atom C} (hφ : φ ∈ Q.Omega) : IsJoinOfAtoms φ P.NRM

-- Presentation.prop_4_33_atomizes · IASLimitAtoms.lean
theorem prop_4_33_atomizes (P : Presentation C M) (hfin : P.T.IsFinitary) :
    Atomizes P P.NRM
```

**Reading.** If the terms of `S` are finite and `M` is a completion of `S`, every atom
compatible with `M` is a union of atoms of `NR(S)`. And `NR(S)` atomizes `S`.

**Correspondence.** *Exact*; "an atom of a completion" is an atom compatible with it.

**Proof.** The paper's: Prop 4.19 (2) and Thm 4.31.

## Proposition 4.34 — coinfinite atoms
`proposition:coinfinite_weakly_redundant` · `Presentation.prop_4_34` · IASClassification.lean

**Paper.** "Let `φ` be a coinfinite atom compatible with `M`. Then either `φ` is weakly
redundant or there exists `t ∈ T` such that for every `c ∈ C ∖ Uᶜ(φ)`, `c ≤ t`."

**Lean.**

```lean
-- Presentation.prop_4_34 · IASClassification.lean
theorem prop_4_34 (P : Presentation C M) {φ : Atom C} (hφ : φ ∈ P.Omega)
    (hco : φ.Ucᶜ.Infinite) :
    φ ∈ P.WRM ∨ ∃ t : Free P.T, ∀ c ∈ φ.Ucᶜ, P.constM c ≤ P.nu t

-- prop_4_34_theory · IASClassification.lean
theorem prop_4_34_theory {T : TermSet C} {A : Set (Atom C)} {φ : Atom C}
    (hφ : φ ∈ Omega T A) (hco : φ.Ucᶜ.Infinite) :
    WeaklyRedundantM T A φ ∨
      ∃ X : Set C, T.mem X ∧ ∀ c ∈ φ.Ucᶜ, (({c}, X) : Duple C) ∈ posTh T A
```

**Reading.** As stated: `φ ∈ WR(M)`, or some term `t` has every constant outside `Uᶜ(φ)`
below its value.

**Correspondence.** *Exact*.

**Proof.** The paper's, by crossing the duple `(c, T_φ)` in the freest completion of `M`
(Thm 4.22) and Prop 3.11.

## Proposition 4.35 — coinfinite atoms of `F_C(R)`
no label in the text · `Presentation.prop_4_35` · IASClassification.lean

**Paper.** "Let `C` be a set of constants and let `R` be a finite set of finite duples over
`C`. Let `M = F_C(R)`. If `φ` is a coinfinite atom compatible with `M`, it is weakly
redundant with `M`."

**Lean.**

```lean
-- Presentation.prop_4_35 · IASClassification.lean
theorem prop_4_35 {P : Presentation C M} (hT : P.T = TermSet.fin C) (R : List (Duple C))
    (hR : ∀ r ∈ R, IsFGDuple r) {A : Set (Atom C)} (h : Atomizes P A)
    (hA : IsFreest P.T {d | d ∈ R} A) {φ : Atom C} (hφ : φ ∈ P.Omega)
    (hco : φ.Ucᶜ.Infinite) : φ ∈ P.WRM

-- prop_4_35_theory · IASClassification.lean
theorem prop_4_35_theory {R : List (Duple C)} (hR : ∀ r ∈ R, IsFGDuple r)
    {A : Set (Atom C)} (hA : IsFreest (TermSet.fin C) {d | d ∈ R} A) {φ : Atom C}
    (hφ : φ ∈ Omega (TermSet.fin C) A) (hco : φ.Ucᶜ.Infinite) :
    WeaklyRedundantM (TermSet.fin C) A φ
```

**Reading.** The terms of `M` are the finite non-empty sets of constants; `R` is a list of
finitely generated duples; `M` is atomized by a set `A` that is freest for `R`. Then every
coinfinite atom of `Ω(M)` is in `WR(M)`.

**Correspondence.** *Encoded*: "`M = F_C(R)`" is the pair of hypotheses `hT` and `hA`, as in
Cor 4.17.

**Proof.** The paper's, with the two-element semilattice in which one constant is `1` and
the others are `0`.

## Proposition 4.37 — cofinite atoms
`proposition:atom_classification_finitely_generated` · `Presentation.prop_4_37_1`, `Presentation.prop_4_37_2` · IASClassification.lean

**Paper.** "(1) If a cofinite atom in `Ω(M)` is weakly redundant with `M`, then it is
redundant. (2) An atom weakly redundant with `M` that is non-redundant with `M` is
coinfinite."

**Lean.**

```lean
-- Presentation.prop_4_37_1 · IASClassification.lean
theorem prop_4_37_1 (P : Presentation C M) {φ : Atom C} (hcof : φ.Ucᶜ.Finite)
    (_hφ : φ ∈ P.Omega) (hwr : φ ∈ P.WRM) : φ ∈ P.RM

-- Presentation.prop_4_37_2 · IASClassification.lean
theorem prop_4_37_2 (P : Presentation C M) {φ : Atom C} (hwr : φ ∈ P.WRM)
    (hnr : φ ∈ P.NRM) : φ.Ucᶜ.Infinite
```

**Reading.** As stated.

**Correspondence.** *Exact*; in (1) the hypothesis `φ ∈ Ω(M)` is not used and is kept as
`_hφ`.

## Corollary 4.38 — non-redundant cofinite atoms are in every atomization
no label in the text · `Presentation.cor_4_38` · IASClassification.lean

**Paper.** "If `φ ∈ Ω(M)` is non-redundant and cofinite, then `φ ∈ A` for any atomization `A`
of `M`."

**Lean.**

```lean
-- Presentation.cor_4_38 · IASClassification.lean
theorem cor_4_38 {P : Presentation C M} {A : Set (Atom C)} (h : Atomizes P A)
    {φ : Atom C} (hnr : φ ∈ P.NRM) (hcof : φ.Ucᶜ.Finite) : φ ∈ A

-- cor_4_38_theory · IASClassification.lean
theorem cor_4_38_theory {T : TermSet C} {A B : Set (Atom C)} {φ : Atom C}
    (hpos : posTh T B = posTh T A) (hsp : Spawns T B)
    (hNR : NonRedundantM T A φ) (hcof : φ.Ucᶜ.Finite) : φ ∈ B
```

**Reading.** As stated.

**Correspondence.** *Exact*.

**Proof.** The paper's: Prop 4.37 (1) and Cor 4.10.

## Prose of Section 4

**After Def 4.7.** "The zero atom `⊖_C` discriminates no duple, so it is weakly redundant
with `M` if and only if … `⊖_C` is redundant with `M` … this happens if and only if `M` has
no least element."

```lean
-- Presentation.zero_mem_WRM_iff_mem_RM · IASRemovability.lean
theorem zero_mem_WRM_iff_mem_RM [Nonempty C] (P : Presentation C M) :
    Atom.zero C ∈ P.WRM ↔ Atom.zero C ∈ P.RM

-- Presentation.zero_mem_NRM_iff_exists_least · IASRemovability.lean
theorem zero_mem_NRM_iff_exists_least [Nonempty C] (P : Presentation C M) :
    Atom.zero C ∈ P.NRM ↔ ∃ b : M, ∀ x : M, b ≤ x
```

**After Def 4.2.** Pinning terms "always exist in complete semilattices".

```lean
-- Presentation.fullPin_pins_of_isComplete · IASPinned.lean
theorem fullPin_pins_of_isComplete [Nonempty C] {P : Presentation C M} (hT : P.T.IsComplete)
    {φ : Atom C} (hne : φ ≠ Atom.zero C) :
    P.Pins ⟨φ.Ucᶜ, hT _ (Atom.compl_nonempty_of_ne_zero hne)⟩ φ
```
