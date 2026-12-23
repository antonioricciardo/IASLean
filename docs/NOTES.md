# Notes on the formalization: where the library and the text differ

The library `InfiniteAtomizedSemilattices` formalizes Sections 2, 3 and 4 of *Infinite
Atomized Semilattices*. These notes say where a Lean statement is not the sentence of the
paper word for word, what each of the two contains that the other does not, and how the
correspondence was checked. "The text" is `paper/InfiniteSemilattices2026.tex`; every number
and `\label` is that file's. The comparison item by item is in `docs/statements/`; these
notes are its summary and refer to its Parts and to the sections of its guide
(`docs/statements/0-guide.md`).

---

## 1. Summary

- All 87 numbered items of §2–§4 are stated under their number and proved. In the
  comparison, 56 are *exact* (the Lean statement reads back as the sentence of the text),
  30 are *encoded* (the same content under a change of representation) and 1 is *stronger*
  (Cor 3.4); two more are stronger in one part (Thm 2.22 (1), Cor 3.15).
- No Lean statement is weaker than the statement of the text it formalizes, and no
  statement of the text was left unproved.
- The differences are of four kinds: representation (§2), hypotheses (§4), content that
  one has and the other has not (§5), and details of proofs (§6). None changes the
  mathematics. All of them are places where a reader has to agree that the Lean statement
  says what the text says, and §8 says where to start.

---

## 2. Differences of representation

These are the conventions on which the encoded entries rest. The guide has them in full
(its §4).

**2.1 Atoms are their upper constant segments.** In the text an atomized semilattice is a
semilattice "together with a set of special elements", and (AS5) then shows that an atom is
determined by `Uᶜ(φ)`. In the library an atom over `C` *is* a non-empty set of constants
(`Atom C`). So (AS1) and (AS5) hold by construction, (AS2) holds because atoms and elements
have different types, and (AS4) is built into the relation `φ < t` of Def 2.15. What is left
of Def 2.10 is (AS3) and (AS6): that is `Atomizes P A`. The six axioms as the text writes
them are the structure `SpelledAxioms`, and `atomizes_iff_exists_spelledAxioms` proves that
`A` atomizes `M` if and only if some relation `<` between the atoms of `A` and the elements
of `M` satisfies them. `SpelledAxioms` is also about atoms that are sets of constants (its
field `lo_const` says that `φ < c` if and only if `c ∈ Uᶜ(φ)`): atoms as abstract elements
are never a Lean object.

**2.2 A semilattice over `C` with terms `T` is one object.** `P : Presentation C M` carries
the set of terms `P.T` and the map `ν_M = P.nu`, with the two conditions of Def 2.6 as
fields. The map `C → M` is not separate data: the constant `c` is `P.nu` of the term `{c}`.

**2.3 Two settings.** Statements about `M` are about `P`. Many depend on `M` only through
its terms and the atoms of an atomization, and are also stated *carrier-free*, for a set of
terms `T : TermSet C` and a set of atoms `A`, with `posTh T A` for `Th₀⁺(M)` and `Omega T A`
for `Ω(M)`. Section 3 up to Cor 3.21 is carrier-free: a full crossing is a set of atoms, and
"the model atomized by" it is the semilattice it spawns (Prop 2.21). From Def 3.22 on the
numbered statements are about `P`, and a carrier-free form has the suffix `_theory`. The
bridges are `Atomizes.posTh_eq` (if `A` atomizes `M`, the two positive theories coincide),
`Atomizes.Omega_eq`, and `interpIso_of_posTh_eq` (two semilattices with the same terms and
the same positive theory are isomorphic by an interpretation-preserving isomorphism).

**2.4 Objects given by a universal property are properties.**
- `F_{C;T}(R)` (Def 3.12): "the semilattice atomized by `A` is `F_{C;T}(R)`" is
  `IsFreest T R A`, stated on positive theories through Prop 3.6. It is used in this form
  in Thm 3.13, Prop 3.20, Cor 4.17 and Prop 4.35. Existence and uniqueness as a semilattice,
  with homomorphisms, are Cor 3.21 (1).
- The freest completion: `P.IsFreestCompletion Q` is a property of `Q`; Thm 4.22 is stated
  for the semilattice that `Ω(S)` spawns and for any `Q` with the property.
- "`□_R M = M/θ`" is `θ = ker h_R`, which is how the text defines the notation. In
  Thm 3.26 (1) and (3) it is stated as "the quotient `M/θ` is atomized by the set of atoms
  that defines the full crossing".

**2.5 Equality of semilattices** is never equality of types. It is stated as equality of
positive theories (Cor 3.15, Cor 3.21 (2)), as "atomized by the same set of atoms"
(Thm 3.26 (1), (3), Cor 4.16), or as an interpretation-preserving isomorphism (`InterpIso`:
Prop 2.21, Cor 3.21 (1), Thm 4.22). By 2.3 these say the same thing.

**2.6 Conditions on the terms.** Def 2.8 asks `T ⊆ T′` and Def 3.5 asks that `M` and `N`
have the same terms. The Lean structures `InterpHom` and `FreerOrAsFree` do not: an
`InterpHom` preserves the value of every term common to the two sets. The condition is a
hypothesis of each statement that uses them (`hT : P.T = Q.T` in Prop 3.6, Lem 3.24,
Cor 3.21), or holds by construction (completions, quotients).

**2.7 "Finitely generated" and "complete" in §4.** The text opens §4 with the convention
that "finitely generated" means `T` = the finite subsets and "complete" means `T` = all
non-empty subsets. The Lean statements take exactly that as hypothesis:
- `P.T.IsComplete` in Thm 4.3, Prop 4.5, Prop 4.19 (for `M`), Thm 4.22, Cor 4.23, and
  `TermSet.all C` in Def 4.20;
- `P.T.IsFinitary` in Prop 4.29, Thm 4.31, Rem 4.32, Prop 4.33, and `TermSet.fin C` in
  Prop 4.35 and Ex 4.36.

Defs 2.1 and 2.2 themselves are `P.FinitelyGenerated` and `P.Complete`, and they follow from
the conventions (`finitelyGenerated_of_isFinitary`, `complete_of_isComplete`). The
convention matters: the equivalence of Thm 4.3 fails for the chain of Ex 4.4 read with
finite terms, which is complete in the sense of Def 2.2.

**2.8 Smaller points.**
- A duple is a pair of sets of constants; "duple of `M`", "finitely generated duple" are
  predicates, and the sign of a duple is membership in `posTh` or `negTh`.
- The text writes `φ < ψ` when `φ` is wider. Lean's order on atoms is inclusion of upper
  constant segments, so that reads `ψ < φ`; the statements write `Atom.Wider` or the
  inclusion explicitly.
- A finite set of duples is a list (Def 3.16, Cor 3.15, Cor 4.17).
- An infinite join `⊙_i` is a least upper bound (`IsLUB`), as the text says in §2.
- "No infinite ascending chain of terms of `T`, distinct in `M`" (Cors 4.27, 4.28) is "no
  sequence of terms with strictly increasing values"; `acc_iff_no_chain` shows it is the
  same as "no strictly increasing sequence of elements of `M`".
- `M_φ` in Thm 2.22 is the two-element type `Bool`, identified with the spawned semilattice
  by an isomorphism.
- In `IsFreestCompletion` the completions compared have their carrier in the universe of
  `C`; `IsFreestCompletion.freerOrAsFree` extends it to every universe.

---

## 3. Item by item

Only the items where something differs. "E" encoded, "S" stronger, "x" exact with a note.

| item | | difference |
|---|---|---|
| Def 2.1, 2.2 | E/x | Def as written, plus the convention of §4 as `IsFinitary`, `IsComplete` (2.7) |
| Def 2.3, 2.4 | E | "the set of all finite (all) non-empty subsets of `C`" is taken as the definition |
| Def 2.6 | E | one object `Presentation` (2.2) |
| Def 2.7 | E | pairs of sets; signs as membership (2.8) |
| Def 2.8 | E | `T ⊆ T′` not part of the structure (2.6) |
| Def 2.9 | x | literal: injective, and `M` has all non-empty subsets as terms; "complete" follows |
| Def 2.10 | E | reduced to (AS3) + (AS6); equivalence with the six axioms proved (2.1) |
| Def 2.16 | x | contrapositive: "`φ` discriminates no positive duple" |
| Prop 2.13 | E | stated for abstract relations; (AS4) enters as (AS4f); "partial order" as antisymmetry |
| Prop 2.14 | x/E | (4): the infinite join is `IsLUB`; (1) and half of (4) hold without an atomization |
| Prop 2.19 | x/E | "regarded as atomized": stated for any atomization `A`; (2) repeats `φ ∈ Ω(M)` |
| Prop 2.20 | E | "discriminates in `M`" read through Prop 2.19 (2) |
| Prop 2.21 | E | existence is a construction, `spawned T A`; uniqueness is an isomorphism |
| Thm 2.22 | E/S | subdirect product as an embedding with surjective projections; `M_φ = Bool` |
| Cor 3.4 | S | for any set of duples in place of `Th₀⁺(M)`; `M` need not be atomized |
| Def 3.5 | x | same terms is a hypothesis of the statements (2.6) |
| Prop 3.9 | E | `M + N` is the semilattice atomized by `A ∪ B` |
| Def 3.10, 3.17 | E | the full crossing is a set of atoms (2.3) |
| Def 3.12 | E | `IsFreest` (2.4) |
| Cor 3.14 | E | the atomization "admitted" is the full crossing |
| Cor 3.15 | E/S | equality of positive theories; lists may differ in order and in repetitions |
| Def 3.16 | E | a list |
| Cor 3.21 | E | (1) with homomorphisms, in three statements; (2) equality of positive theories |
| `θ_R`, `h_R` | E | `h_R` is obtained from Prop 3.6; its target is computed from `Ω(M)`, written through an atomization `A` of `M`, on which it does not depend |
| Thm 3.26 | E | 2.4; `a`, `b` are the values of the two terms of a duple; "finitely generated congruence" is a finite join of principal ones |
| Def 4.2 | x | `T_φ` is the set `C ∖ Uᶜ(φ)`; pinning duples have no name; "`s` pins `φ`" is `P.Pins s φ` |
| Def 4.7 | x | exact; the first condition of weak redundancy alone has its own name (`WRDiscr`), used in proofs only |
| Cor 4.16 | E | `□_r M` is any semilattice atomized by the full crossing |
| Cor 4.17, Prop 4.35 | E | "`M = F_{C;T}(R)`" is the hypothesis `IsFreest` (2.4); `R` a list in Cor 4.17 |
| Thm 4.22 | E | 2.4; universe note (2.8) |
| Def 4.30 | E | the chain is taken in `Ω(M)`, as in Prop 4.29; the text says "a chain of atoms" |
| Rem 4.32 | x | claim by claim; "the lattice of subalgebras of an algebra" is not built: a closure operator takes its place |
| Ex 4.4 and the chain | E | carrier `ℕ∞`, constants `ℕ ⊕ Unit` |
| Ex 4.13, 4.24 | E | `C = ℕ`; the complete semilattices are the spawned ones, as in the text |
| Ex 4.36 | E | the descending chain is the semilattice spawned by `A` with finite terms, not a carrier of its own; `chain36_mem_posTh_single` shows that in it `c_x ≤ c_y` exactly when `y ≤ x` |

---

## 4. Hypotheses

**4.1 Stated by the text and not used by its proof.** Lean accepts an unused hypothesis; the
library either leaves it out or keeps it under a name beginning with an underscore.

Left out:
- "over an infinite set of constants `C`" in Props 4.25, 4.26, 4.29, Cors 4.27, 4.28,
  Def 4.30, Thm 4.31. In particular Thm 4.31 is proved for every `C`, finite or infinite;
- "`M` has at least two elements" in Thm 2.22, except in the one claim that needs it
  (`A′ ≠ ∅`, `thm_2_22_1_nonempty`);
- `φ ∈ Ω(M)` in Prop 4.11 (both forms of redundancy imply it, Lem 4.8).

Kept with an underscore:
- (AS4f) in Prop 2.13 (3);
- "the terms of `M/θ` are those of `M`" in Lem 3.24, (b)⇒(c);
- `φ ∈ Ω(M)` in Prop 4.12 and Prop 4.37 (1);
- "`A` atomizes `M`" and "`r` is a duple of `M`" in Cor 4.16;
- "the terms are finite" in the first claim of Rem 4.32 (compatible ⇔ closed) and, for the
  first of the two readings, in the paragraph after Cor 4.28.

**4.2 Written in Lean and implicit in the text.**
- `[Nonempty C]` wherever `⊖_C` is mentioned. A non-empty `M` forces `C ≠ ∅`.
- `h : Atomizes P A` where the text says "an atomized semilattice" or "regarded as
  atomized", and `hR : every r ∈ R is a duple of T` where it says "a set of duples of `M`".
- The same-terms hypotheses of 2.6.

**4.3 Stated more generally than in the text.** Cor 3.4 (any set of duples); Prop 3.3
(2)–(4) (any set of constants, not only terms); Prop 2.14 (1) and the first half of (4)
(no atomization needed); Def 3.17 (crossing in any set of atoms `W`, used with `W = Ω(M)`
and with `W` all atoms); Cor 3.15 (lists with the same members); Thm 2.22 (1); and the
items of 4.1.

---

## 5. What one has and the other has not

**5.1 In the text, not in the library.**
- §1 (Introduction). It states no result of its own.
- The results cited from *Finite Atomized Semilattices* for comparison with the finite
  case. The library does not import a formalization of the finite case; it depends on
  Mathlib only.
- Explanatory prose. The library states the prose that an item or an example relies on:
  the sentences after Defs 2.6, 2.15, 2.16, 4.2, 4.7 and after Props 2.13, 2.20; the
  definition of `θ_R` and `h_R`; "`ker ν_M` is `T`-aligned and `M = F_{C;T}(∅)/ker ν_M`";
  every claim about the ascending chain and about Exs 4.4, 4.13, 4.24, 4.36 (Part 5); the
  paragraph after Cor 4.28. It does not state, as declarations of their own, remarks such
  as: "every finite semilattice is both finitely generated and complete" (§2); "the zero
  atom cannot be dispensed with in the proof of Thm 3.19"; the discussion after Thm 4.3 on
  the atoms `ψ_r`; "a semilattice has as many classes of completely equivalent atomizations
  as different completions" (after Def 4.20); "a limit atom may be redundant or
  non-redundant" (after Def 4.30). None of these is used by a numbered item.

**5.2 In the library, not in the text.**
- The theorems the text cites are proved, for join-semilattices: congruences, principal
  congruences, quotients, the instances of the Homomorphism and Correspondence Theorems
  that the proofs use (`IASSupCongruence`), and the two theorems of Birkhoff and Frink
  behind Rem 4.32 (`IASMathlibCompletelyIrreducible`, `IASMathlibFinitaryClosure`, Part 6).
- Carrier-free forms (`_theory`) of the items of §4, and the bridges of 2.3.
- Names for things the text describes in words: `Pinned` (every atom of `Ω(M)` other than
  `⊖_C` is pinned by a term: the hypothesis behind `R(M) = WR(M)`), `Removable` ("`A ∖ {φ}`
  and `A ∪ {φ}` both atomize `M`"), `IsLeastAtomization`, `AscendingChainCondition`,
  `WRDiscr`, `IsFinitary`, `IsComplete`, `SpelledAxioms`.
- Auxiliary lemmas. Of the 1,060 declarations (1,056 public, 4 private), 205 carry the
  number of an item and 195 are definitions; the rest are lemmas used by the proofs or by
  the examples.

---

## 6. Proofs

The proofs follow the arguments of the text; the entries of Parts 2–4 say so item by item
and name the steps. Points where the Lean proof makes explicit something the text leaves
informal:

- Thm 3.19: the set `{φ_s} ∪ {⊖_C}` is written with `Uᶜ = C` for the zero atom, so the
  theorem does not need `C ≠ ∅`.
- `h_R` is obtained by choice from Prop 3.6. It is unique (an interpretation-preserving
  homomorphism is determined on the values of terms), so `ker h_R` does not depend on the
  choice.
- Thm 3.26 (2) goes through the quotient by the congruence of the first `n − 1` duples and
  the Correspondence Theorem, as in the text, with that instance of the theorem proved in
  the library.
- Prop 4.15: "the process must finish" is an induction on the size of `Uᶜ(φ)`.
- Cor 4.28: "among their values there is a maximal one, otherwise we could build an
  infinite ascending chain" is dependent choice.
- Paragraph after Cor 4.28: the step "an atom compatible with the finitely generated
  reading is lower than no constant `d` of `t`" is used for the atoms that are not lower
  than `t₀`, which is the case the argument needs. The conclusions of the paragraph are
  `readings_agree_of_acc`.
- Thm 4.31: transfinite recursion on the ordinals below the successor cardinal of
  `2^|C|`, with Prop 4.29 at limit steps; the contradiction is that the chain would have
  more than `2^|C|` atoms. The second proof (Rem 4.32, through Birkhoff–Frink) is
  independent of the first.
- Choice is used where the text uses it: Prop 3.6, Thm 3.19, Prop 4.19 (1), Props 4.25 and
  4.26, Cor 4.28, Thm 4.31, and Zorn's lemma in Part 6.

---

## 7. How the correspondence was checked

By program, and repeatable from the package (see the README, "Building"):
- the library compiles, has no `sorry`, and uses only the axioms `propext`,
  `Classical.choice` and `Quot.sound` (`scripts/build_all.py`: one `#print axioms` for each
  of the 1,056 public declarations, and a sweep over all the constants of the library);
- every block of Lean code in `docs/statements/` is extracted from the sources when the
  documents are built (`scripts/statements/build.py`, which with `--check` compares the
  documents on disk with the sources);
- every item of the text has an entry (87 of 87), every one is quoted by number in the
  documentation of a declaration, and every `\label` of an item occurs in the sources (62
  of 62; the other 25 items have no label in the text and are quoted by number only);
- every name quoted in the README, in `statementsMap.md`, in these notes and in
  `docs/statements/` is a declaration of the library, and every item number in them is an
  item of the text with that kind (`build.py --check`).

By reading: that each Lean statement says what the text says. No program can check this.
The entries of `docs/statements/` were compared one by one with the text by Antonio
Ricciardo in December 2026.

---

## 8. Checking it yourself

Lean guarantees that every statement follows from the definitions. It cannot guarantee that
the definitions and the statements say what the text says. A reader who wants to check that
can go in this order:

1. **Def 2.10** (Part 1). Everything rests on it: `SpelledAxioms` against the six axioms of
   the text, and the points of 2.1.
2. **The definitions.** About forty definitions carry all the statements: `TermSet`, `Free`,
   `Presentation`, `Atom`, `loSet`, `Discriminates`, `posTh`, `negTh`, `Compatible`,
   `Omega`, `InterpHom`, `IsCompletion`, `InterpIso`, `Wider`, the join of atoms,
   `FreerOrAsFree`, `dis`, `fullCross`, `crossList`, `crossSet`, `IsFreest`,
   `SupCongruence`, `principal`, `Aligned`, `crossingCongruence`, `crossHom`, `FullPinMem`,
   `Pins`, `Reducible`, `WeaklyRedundant`, `RM`, `WRM`, `NRM`, `NWRM`, `Removable`,
   `IsLeastAtomization`, `CompletelyEquivalent`, `IsFreestCompletion`,
   `AscendingChainCondition`, `LimitAtom`, `IsClosedC`, `IsSubdirectEmbedding`. Their
   bodies are shown in full in Part 1 and in the entries of Parts 2–4 that introduce them.
   A wrong definition is the one kind of mistake that the compiler cannot see.
3. **The 30 encoded entries**, marked in the table at the end of the guide. The 56 exact
   ones are quick to confirm.
