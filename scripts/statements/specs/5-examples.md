# Part 5 — The examples

The ascending chain `c₀ < c₁ < ⋯ < c_∞`, which the paper uses in the prose of §2 and §3 and
in Example 4.4, and Examples 4.13, 4.24 and 4.36 with the remarks of §4 that refer to them.
An example is a list of claims about one concrete semilattice; each entry gives the encoding
of that semilattice, then the claims in the order of the paper with the declaration that
proves each. All are in the namespace `IASExamples` (the chain in
`IASExamples.Chain` and `IASExamples.InfiniteChain`).

---

## The ascending chain `c₀ < c₁ < ⋯ < c_∞`
@head - | IASExamples.Chain.PM, IASExamples.InfiniteChain.PF
@kind encoded

**Paper.** A semilattice `M` over `C = {c₀, c₁, …, c_∞}` "whose constants form the ascending
chain `c₀ < c₁ < c₂ < ⋯ < c_∞`", "with `M` consisting only of the constants", and the
infinite term `t` with `C(t) = {c_i | i ∈ ℕ}`. It is read in two ways: with `T` the finite
subsets of `C`, and with `T` all non-empty subsets, where `ν_M(t) = c_∞`.

**Lean.**

@lean IASExamples.Chain.Const, IASExamples.Chain.sm, IASExamples.Chain.q, IASExamples.Chain.γ, IASExamples.Chain.nuM, IASExamples.Chain.PM!data, IASExamples.InfiniteChain.nuFin, IASExamples.InfiniteChain.PF!data, IASExamples.Chain.t₀, IASExamples.Chain.nuM_t0, IASExamples.InfiniteChain.phiInf, IASExamples.InfiniteChain.Kc, IASExamples.InfiniteChain.phiC, IASExamples.InfiniteChain.A4

**Reading.** The constants are `ℕ ⊕ Unit`: `sm n` is `c_n` and `q` is `c_∞`. The semilattice
is `ℕ∞`, the natural numbers with a top element, and `γ` sends `c_n` to `n` and `c_∞` to
`⊤`. `PM` presents it with all non-empty sets of constants as terms, and `PF` with the finite
ones; in both, the value of a term is the supremum of its constants (`nuM`, `nuFin`). `t₀`
is the term `t`, and its value in `PM` is `⊤`. `phiInf` is `φ_∞ :< {c_∞}`; `Kc i` is
`{c_i, c_{i+1}, …, c_∞}`, `phiC i` is `φ_i :< Kc i`, and `A4` is `{φ_i : i ∈ ℕ}`.

**Correspondence.** *Encoded*: the chain is this carrier, `ℕ∞` with `c_i ↦ i` and
`c_∞ ↦ ⊤`, which consists only of the constants.

### Remark 2.12

"With `T` the finite subsets of `C`, the join of the constants `c_i` is `c_∞`, yet the atom
`φ_∞ :< {c_∞}` is lower than `c_∞` and lower than no `c_i`."

@lean IASExamples.InfiniteChain.isLUB_sm_PF, IASExamples.InfiniteChain.phiInf_lower, IASExamples.InfiniteChain.phiInf_mem_Omega_PF

### After Definition 2.8

"Consider `{0 < 1}` as a semilattice over `C` through the map sending every `n ∈ ℕ` to `0`
and `∞` to `1`. This map preserves the constants, but not the interpretation of the term `t`
with `C(t) = ℕ`." Here `{0 < 1}` is `Bool`, presented by `PN`, in which the value of a term
is `true` exactly when `c_∞` is one of its constants; the map is `π`.

@lean IASExamples.Chain.nuN, IASExamples.Chain.PN!data, IASExamples.Chain.π, IASExamples.Chain.π_constM, IASExamples.Chain.π_not_interpPreserving

### After Proposition 2.13

"The atoms `φ_n`, `n ∈ ℕ`, together with `φ_∞`, atomize `M` with respect to the former [the
finite subsets] but not the latter [all non-empty subsets]."

@lean IASExamples.InfiniteChain.insert_phiInf_atomizes_PF, IASExamples.InfiniteChain.not_atomizes_PM_insert_phiInf

### After Theorem 2.22

"The map sending every `c_i` to `0` and `c_∞` to `1` is a surjective homomorphism, but the
atom `φ_∞ :< {c_∞}` it would define is not compatible with `M`."

@lean IASExamples.Chain.π_surjective_hom_not_interpPreserving, IASExamples.InfiniteChain.phiInf_not_mem_Omega_PM

### Before Definition 3.23

"Let `θ` be the congruence with the two classes `{c_i | i ∈ ℕ}` and `{c_∞}`. Then
`M/θ = {⊥ < ⊤}` … The duple `(c_∞, t)` is positive in `M` but negative in `M/θ`." The
congruence is `collapse`, the kernel of `π`; `M/θ` is the semilattice `Bool` of `PN`.

@lean IASExamples.Chain.collapse!sig, IASExamples.Chain.collapse_rel_iff, IASExamples.Chain.qt0_pos_M_neg_N

### After Corollary 3.27

"Let `R = {(c_i, c₀) : i ∈ ℕ}` … `θ_R` has the two classes `{c_i | i ∈ ℕ}` and `{c_∞}`, that
is, it is the congruence `θ` considered before Definition 3.23. Thus `θ_R` is not
`T`-aligned, its first class has no greatest element, and the condition of Corollary 3.27
fails for `m = c₀` and `t`, since a finite `R₀ ⊆ R` identifies `c₀` with only finitely many
`c_i`. On the other hand, a `T`-aligned congruence identifying `c₀` with every `c_i` also
identifies `c₀` with `ν_M(t) = c_∞`, so `ker h_R = M × M` and `□_R M` is the one-element
semilattice." And "for an infinite set `R` the inclusion `θ_R ⊆ ker h_R` may be strict".

@lean IASExamples.Chain.R, IASExamples.Chain.crossingCongruence_eq_collapse, IASExamples.Chain.not_aligned, IASExamples.Chain.class_zero_no_max, IASExamples.Chain.cor_3_27_condition_fails, IASExamples.Chain.rel_all_of_aligned, IASExamples.Chain.ker_hR_rel_all, IASExamples.Chain.crossing_subsingleton, IASExamples.Chain.thetaR_lt_ker

**Proof.** As in the paper: the condition of Cor 3.27 fails because the congruence of a
finite `R₀` is below one that identifies only `0, …, k`
(`exists_crossingCongruence_le_upTo`); `ker h_R` is everything because it is aligned and
contains `θ_R` (Thm 3.26).

## Example 4.4 — the ascending chain, and the remark after Proposition 4.12
@head Ex 4.4 | IASExamples.InfiniteChain.A4_atomizes_PF, IASExamples.InfiniteChain.A4_atomizes_PM
@kind encoded

**Paper.** For the chain above: `A = {φ₀, φ₁, …}` "atomizes such a model, with a caveat … if
the model is complete, this atomization is not able to discriminate between `c_∞` and any
infinite join of the remaining constants. Therefore, adding the atom `φ_∞` … would change
the model if the semilattice is complete, but not if it is finitely generated. Notice
further that this atom `φ_∞` cannot be written as a join of the atoms in our atomization."
After Prop 4.12, in the finitely generated reading: `φ_∞` is weakly redundant and not
redundant; `Ω(M) = A ∪ {φ_∞}`; every atom of `Ω(M)` is non-redundant; for `i ≥ 1`, `φ_i` is
the only atom of `Ω(M)` discriminating `(c_i, c_{i−1})`, and `φ₀ = ⊖_C` is
non-weakly-redundant; "hence `A = NWR(M)` is the least atomization of `M`, and it omits the
non-redundant atom `φ_∞`".

**Lean.**

@lean IASExamples.InfiniteChain.A4_atomizes_PF, IASExamples.InfiniteChain.A4_atomizes_PM, IASExamples.InfiniteChain.topDuple, IASExamples.InfiniteChain.top_duple_pos_PM, IASExamples.InfiniteChain.insert_phiInf_different, IASExamples.InfiniteChain.insert_phiInf_atomizes_PF, IASExamples.InfiniteChain.phiInf_not_reducible_A4

@lean IASExamples.InfiniteChain.phiInf_mem_WRM, IASExamples.InfiniteChain.phiInf_mem_NRM, IASExamples.InfiniteChain.Omega_PF, IASExamples.InfiniteChain.NR_PF_eq_Omega, IASExamples.InfiniteChain.phiC_succ_unique_discriminator, IASExamples.InfiniteChain.phiC_zero, IASExamples.InfiniteChain.phiC_zero_mem_NWRM, IASExamples.InfiniteChain.A4_eq_NWRM, IASExamples.InfiniteChain.A4_least, IASExamples.InfiniteChain.NR_PF_not_subset_A4

**Reading.** First block. `A` atomizes both readings. `topDuple` is `(c_∞, t)`; it is
positive in the complete reading, and it is not positive for `A ∪ {φ_∞}` with all terms, so
adding `φ_∞` changes the complete model; with finite terms `A ∪ {φ_∞}` still atomizes.
`φ_∞` is not a union of atoms of `A`. Second block, for `PF`: `φ_∞ ∈ WR(M)` and
`φ_∞ ∈ NR(M)`; `Ω(M) = A ∪ {φ_∞}`; `NR(M) = Ω(M)`; an atom of `Ω(M)` discriminating
`(c_{i+1}, c_i)` is `φ_{i+1}`; `φ₀` is the zero atom and is in `NWR(M)`; `A = NWR(M)`; `A` is
the least atomization; and `NR(M) ⊄ A`.

**Correspondence.** *Encoded* through the carrier; each claim is then *exact*.

## Example 4.13 — an atomization made of redundant atoms
@head Ex 4.13 | IASExamples.ex_4_13_atomizes, IASExamples.ex_4_13_redundant
@kind encoded

**Paper.** "Let `C = {c₀, c₁, c₂, …}`. Consider the atomization provided by atoms
`φ_{ij} :< {c_k | k = j mod 2^i}`, where `i = 0, 1, 2, …` and `j ∈ {0, 1, …, 2^i − 1}`. If we
consider `M` a finitely generated model over `C` with this atomization, it is the freest
model … this atomization consists exclusively of redundant (and thus weakly redundant)
atoms, as `φ_{ij} = φ_{i+1,j} ▽ φ_{i+1,j+2^i}` … `NWR(F_C(∅)) = ∅`, so … `F_C(∅)` has no
least atomization. Nonetheless, `F_C(∅)` is atomized by `NR(F_C(∅))` … we can also consider
the complete model `M` over `C` spawned by the same atoms. This model is not the freest
complete semilattice over `C`, as the duple `(c₀, ⊙_{i>0} c_i)` is clearly positive … it is
still the case that `NWR(M) = ∅`, but … `NR(M) = ∅`." After Prop 4.5: for `φ :< {c₀, c₁}`,
`φ` "is a union of atoms of `Ω(M)` different from `φ` … However, `φ` is not a union of atoms
of `A`". After Prop 4.29: "for any constant `c ∈ C`, we can gather infinite ascending chains
of atoms so that the intersection of their upper constant segments is `{c}` … `φ :< {c}` is
an atom weakly redundant with the model."

**Lean.**

@lean IASExamples.resAtom!sig, IASExamples.A13, IASExamples.ex_4_13_atomizes, IASExamples.ex_4_13_redundant, IASExamples.ex_4_13_weaklyRedundant, IASExamples.ex_4_13_NWR_empty, IASExamples.ex_4_13_no_least_atomization, IASExamples.ex_4_13_nr_atomizes

@lean IASExamples.Mc13, IASExamples.ex_4_13_atomizes_Mc, IASExamples.ex_4_13_duple_pos_Mc, IASExamples.ex_4_13_Mc_ne_freest, IASExamples.ex_4_13_NWR_Mc_empty, IASExamples.ex_4_13_NR_Mc_empty, IASExamples.ex_4_13_every_compatible_redundant_Mc

@lean IASExamples.eta13, IASExamples.ex_4_13_eta_rM, IASExamples.ex_4_13_eta_not_reducible_A, IASExamples.ex_4_13_prop_4_5_fails, IASExamples.ex_4_13_single_weaklyRedundant

**Reading.** `C` is `ℕ`, `c_k` being `k`; `resAtom i j` is `φ_{ij}` and `A13` the set of
these atoms. First block, for `F_C(∅)` (`Pfree (TermSet.fin ℕ)`): `A` atomizes it; every atom
of `A` is redundant and weakly redundant; `NWR = ∅`; there is no least atomization; `NR`
atomizes it. Second block: `Mc13` is the complete semilattice spawned by `A`; `A` atomizes
it; the duple `(c₀, {c_i : i > 0})` is positive in it; its positive theory is not that of
the freest complete semilattice; `NWR = ∅`; `NR = ∅`; every atom compatible with it is a
union of compatible atoms different from itself. Third block: `eta13` is `φ :< {c₀, c₁}`;
it is redundant with `F_C(∅)` and is not a union of atoms of `A`, so the set of the unions
of atoms of `A` is not `R(F_C(∅))`; and every `ψ_c :< {c}` is weakly redundant with
`F_C(∅)`.

**Correspondence.** *Encoded* through the carrier; each claim is then *exact*. The claims of
the first block on single atoms are stated carrier-free, for the pair
`(TermSet.fin ℕ, A13)`, whose `Ω` is the set of all atoms.

## Example 4.24 — two atomizations of `F_C(∅)` and the freest completion
@head Ex 4.24 | IASExamples.ex_4_24_A_atomizes_S, IASExamples.ex_4_24_MA_not_freest
@kind encoded

**Paper.** "Consider `C = {c₀, c₁, c₂, …}` and consider `r = (c₀, ⊙_{i≥1} c_i)` a duple over
`C`. This duple cannot be considered on a finitely generated semilattice, but we can atomize
a complete semilattice where that duple is positive by using
`A = {φ₁, φ₂, …} ∪ {φ₀₁, φ₀₂, …}`, where `φ_i :< {c_i}` and `φ_{0i} :< {c₀, c_i}`. However, in
the case of a finitely generated semilattice `S` over `C`, `A` is an atomization for the
freest model. Another atomization … would be `B = {φ₀, φ₁, φ₂, …}`. In `S`, `φ₀` is
non-redundant but weakly redundant … In fact, the atoms in `B` are weakly redundant in `S` …
`φ₀` is an atom compatible with `S` that is not in the set `A`, nor can it be formed as a
union of atoms of `A` … By Corollary 4.23, `φ₀` is also non-redundant with the freest
completion of `S` … Hence, the complete model generated by `A` is not the freest completion
of `S`. On the other hand, every atom of `Ω(S)` is either in `B` or it can be formed as a
union of atoms of `B`. Therefore … `B` and `Ω(S)` atomize the same model, and in agreement
with Theorem 4.22, `B` atomizes the freest complete semilattice over `C`."

**Lean.**

@lean IASExamples.phiA1_24, IASExamples.phiA0_24, IASExamples.A24, IASExamples.r24, IASExamples.ex_4_24_r_not_fg, IASExamples.MA24, IASExamples.ex_4_24_A_atomizes_MA, IASExamples.ex_4_24_r_pos_MA, IASExamples.ex_4_24_A_atomizes_S

@lean IASExamples.ex_4_24_B_nonRedundant_weaklyRedundant, IASExamples.ex_4_24_phi0_notMem_A, IASExamples.ex_4_24_phi0_not_isJoinOf_A, IASExamples.ex_4_24_MA_not_freest, IASExamples.ex_4_24_isJoinOf_B, IASExamples.ex_4_24_completelyEquivalent, IASExamples.ex_4_24_B_atomizes_freest, IASExamples.ex_4_24_freest_eq_Ftilde

**Reading.** `C` is `ℕ`; `phiA1_24 i` is `φ_{i+1}`, `phiA0_24 i` is `φ_{0,i+1}` and `A24` is
`A`; `B` is the set of the atoms `ψ_c`, `singletonAtoms ℕ`; `S` is `F_C(∅)`,
`Pfree (TermSet.fin ℕ)`. First block: `r` is not a finitely generated duple; `MA24` is the complete semilattice spawned by `A`, which `A`
atomizes and in which `r` is positive; and `A` atomizes `S`. Second block: `B` atomizes `S`
and each of its atoms is non-redundant and weakly redundant with `S`; `φ₀ ∉ A`, and `φ₀` is
not a union of atoms of `A`; `MA24` is not a freest completion of `S`; every atom is a union
of atoms of `B`; `B` and `Ω(S)` are completely equivalent (Def 4.20); `B` atomizes the
freest completion of `S`, which is isomorphic to `F̃_C(∅)`.

**Correspondence.** *Encoded* through the carrier; each claim is then *exact*.

## Example 4.36 — the descending chain, and the remark after Definition 4.2
@head Ex 4.36 | IASExamples.ex_4_36_Omega_eq, IASExamples.ex_4_36_nonWeaklyRedundant
@kind encoded

**Paper.** "Let `C = {c_i | i ∈ ℕ}`. Consider `M` to be the infinite descending chain
`c₀ > c₁ > c₂ > ⋯` … `M` is atomized by `A = {φ_i :< {c₀, c₁, …, c_i} : i ∈ ℕ}`. These are,
in fact, the only atoms compatible with the model other than `⊖_C` … `Ω(M) = A ∪ {⊖_C}`.
Since `M` has no least element, `⊖_C = ▽_i φ_i` is redundant … each of the `φ_i` is
non-weakly-redundant with `M` … Nonetheless, `φ_i` is also coinfinite … `c_{i+1}` is a finite
term such that `c ≤ c_{i+1}`, for every `c ∈ C ∖ Uᶜ(φ_i)`." After Def 4.2, for the same
chain: "`T_{φ_i}` is not a term, but `c_{i+1}` pins `φ_i`."

**Lean.**

@lean IASExamples.φ36, IASExamples.A36, IASExamples.chain36_mem_posTh_single, IASExamples.ex_4_36_Omega_eq, IASExamples.ex_4_36_zero_redundant, IASExamples.ex_4_36_nonWeaklyRedundant, IASExamples.ex_4_36_coinfinite, IASExamples.ex_4_36_pin, IASExamples.ex_4_36_fullPin_not_term, IASExamples.ex_4_36_pins

**Reading.** Carrier-free: `C` is `ℕ`, the terms are the finite ones, `φ36 i` is
`φ_i :< {c₀, …, c_i}` and `A36` their set; `M` is the semilattice they spawn, in which
`c_x ≤ c_y` exactly when `y ≤ x`. Then: `Ω(M) = A ∪ {⊖_C}`; `⊖_C` is redundant; each `φ_i`
is non-weakly-redundant and coinfinite; some finite term is above every constant outside
`Uᶜ(φ_i)`; the pinning term of `φ_i` is not a term; and `{c_{i+1}}` satisfies the two
conditions for pinning `φ_i`.

**Correspondence.** *Encoded*: the descending chain is the semilattice spawned by `A36`
(Prop 2.21), and "`c_{i+1}` pins `φ_i`" is written on the positive theory.
