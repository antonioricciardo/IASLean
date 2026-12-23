# Statements map

Where each numbered item of `paper/InfiniteSemilattices2026.tex` (Sections 2 to 4) is stated
in the Lean library `InfiniteAtomizedSemilattices/`: first by item, in the order of the text,
then by file.

A declaration named `prop_2_14_1` is Proposition 2.14 (1); `thm_`, `cor_`, `lem_` and `rem_`
are read the same way. A name ending in `_theory` is the carrier-free form of the item (a
statement on a set of terms `T` and a set of atoms `A`); the name without the suffix is the
statement for a semilattice. `(+ …)` lists further forms of the same item. When an item is
spread over several files, the first one listed holds its main statement. The documentation
of each declaration quotes the number of its item and, when the text gives one, its
`\label`, so a search for the label in the library finds it. Of the 87 numbered items, 25
have no label in the text (`—` below).

The comparison of every statement with the text is in `docs/statements/`.

## By item

### Section 2 — Preliminaries

| item | label | file | Lean declarations |
|---|---|---|---|
| Def 2.1 | — | IASPresentation.lean, IASBasic.lean | `Presentation.FinitelyGenerated`, `TermSet.IsFinitary` (+ `Presentation.finitelyGenerated_of_isFinitary`) |
| Def 2.2 | — | IASPresentation.lean, IASBasic.lean | `Presentation.Complete`, `TermSet.IsComplete` (+ `Presentation.complete_of_isComplete`) |
| Def 2.3 | — | IASBasic.lean | `TermSet.fin` |
| Def 2.4 | — | IASBasic.lean | `TermSet.all` |
| Def 2.5 | — | IASBasic.lean | `TermSet`, `Free`, `Free.constants` |
| Def 2.6 | `definition:admissible_terms` | IASPresentation.lean | `Presentation` |
| Def 2.7 | `definition:duples` | IASDuples.lean | `IsDupleOver`, `IsDupleOf`, `IsFGDuple` |
| Def 2.8 | `definition:interpretation_preserving` | IASInterpHom.lean | `InterpHom`, `InterpHom.map_nu_of_subset`, `InterpHom.map_const` |
| Def 2.9 | `definition:completion` | IASInterpHom.lean | `InterpHom.IsCompletion`, `InterpHom.IsCompletion.complete`, `InterpHom.IsCompletion.subset`, `Presentation.HasCompletion`, `Presentation.HasCompletion.allTerms` |
| Def 2.10 | `definition:atomized_semilattice` | IASPresentation.lean | `SpelledAxioms`, `Atomizes` |
| Rem 2.11 | — | IASBasic.lean | `Free.le_iff_constants_subset` |
| Rem 2.12 | — (eq. `axiom:AS4f`) | IASAxiomLemmas.lean, IASExampleInfiniteChain.lean | `AxAS4f`, `SpelledAxioms.as4f`, `rem_2_12_as4_of_as4f`, `Atomizes.lo_sup`; the chain: `IASExamples.InfiniteChain.isLUB_sm_PF`, `phiInf_lower`, `phiInf_mem_Omega_PF` |
| Prop 2.13 | — (eq. `eq:AS3b`) | IASAxiomLemmas.lean | `prop_2_13_1`, `prop_2_13_2`, `prop_2_13_3`, `SpelledAxioms.as4f` |
| Prop 2.14 | `proposition:atomizations_and_order` | IASAxiomLemmas.lean | `Presentation.prop_2_14_1`, `Atomizes.prop_2_14_2`, `Atomizes.prop_2_14_3`, `Atomizes.prop_2_14_4`, `Presentation.prop_2_14_4_isLUB`, `Atomizes.prop_2_14_5` |
| Def 2.15 | `definition:atom_from_ucs` | IASAtoms.lean, IASDuples.lean | `Atom`, `Atom.ofUc`, `Atom.loSet`, `Discriminates` |
| Def 2.16 | `definition:compatible` | IASTheories.lean, IASPresentation.lean | `Compatible`, `Omega`, `Presentation.Omega` |
| Prop 2.17 | `proposition:all_atoms_fit_freest` | IASCompatibleAtoms.lean | `prop_2_17`; `Omega_Pfree_eq_univ`, `univ_atomizes_Pfree` |
| Prop 2.18 | `proposition:freest_admits_atomization` | IASCompatibleAtoms.lean | `prop_2_18` |
| Prop 2.19 | `proposition:atoms_and_freest_model` | IASCompatibleAtoms.lean | `Presentation.prop_2_19_1`, `Atomizes.prop_2_19_2` |
| Prop 2.20 | — | IASCompatibleAtoms.lean | `prop_2_20` |
| Prop 2.21 | `proposition:spawned` | IASSpawned.lean | `Spawned`, `spawned`, `prop_2_21_1`, `prop_2_21_2`, `prop_2_21_3`, `prop_2_21_3'` |
| Thm 2.22 | `theorem:subdirect` | IASSubdirect.lean | `thm_2_22_1`, `thm_2_22_2`, `thm_2_22_roundtrip_atom` |

### Section 3 — Freedom and full crossing

| item | label | file | Lean declarations |
|---|---|---|---|
| Def 3.1 | — | IASAtomJoin.lean | `Atom.Wider` |
| Def 3.2 | `definition:atom_join` | IASAtomJoin.lean | `Atom.join`, `Atom.iJoin` |
| Prop 3.3 | `proposition:join_properties` | IASAtomJoin.lean | `prop_3_3_1`, `prop_3_3_2`, `prop_3_3_3`, `prop_3_3_4`, `prop_3_3_5` |
| Cor 3.4 | `corollary:join_still_in_model` | IASAtomJoin.lean | `cor_3_4`, `cor_3_4_pair`, `cor_3_4_sJoin` |
| Def 3.5 | `definition:freer_or_as_free` | IASFreedom.lean | `FreerHom`, `FreerOrAsFree` |
| Prop 3.6 | `proposition:characterization_of_freedom` | IASFreedom.lean | `prop_3_6` |
| Def 3.7 | — | IASFreedom.lean | `dis`, `disSet` |
| Def 3.8 | — | IASTheories.lean, IASPresentation.lean | `posTh`, `negTh`, `Presentation.posTh`, `Presentation.negTh` |
| Prop 3.9 | — | IASFreedom.lean | `prop_3_9_1`, `prop_3_9_2` |
| Def 3.10 | `definition:full_crossing` | IASFullCrossing.lean | `fullCross` |
| Prop 3.11 | `proposition:logical_cosequences` | IASFullCrossing.lean | `prop_3_11` |
| Def 3.12 | `definition:freest_over_duples` | IASFullCrossing.lean | `IsFreest` |
| Thm 3.13 | `theorem:full_crossing_freest` | IASFullCrossing.lean | `thm_3_13` |
| Cor 3.14 | `corollary:cardinal_atomization_crossing` | IASFullCrossing.lean | `cor_3_14` |
| Cor 3.15 | `corollary:commutativity` | IASFullCrossing.lean | `cor_3_15` |
| Def 3.16 | `definition:full_crossing_finite` | IASFullCrossing.lean | `crossList` |
| Def 3.17 | `definition:full_crossing_infinite` | IASCrossingSets.lean | `crossSet` |
| Lem 3.18 | `lemma:compatible_atom_exists` | IASCrossingSets.lean | `Presentation.lem_3_18` |
| Thm 3.19 | `theorem:every_semilattice_atomizable` | IASCrossingSets.lean | `Presentation.thm_3_19`; `Presentation.chosenAtoms`, `Presentation.atomizes_chosenAtoms`, `Presentation.atomizes_Omega` |
| Prop 3.20 | `proposition:full_crossing_freest` | IASCrossingSets.lean | `prop_3_20` |
| Cor 3.21 | `corollary:freest_models` | IASCrossingSets.lean | `cor_3_21_1_models`, `cor_3_21_1_freest`, `cor_3_21_1_unique`, `cor_3_21_2` |
| Def 3.22 | — | IASSupCongruence.lean | `SupCongruence`, `SupCongruence.principal`, `SupCongruence.sSup`, `SupCongruence.join`, `SupCongruence.proj` |
| Def 3.23 | `definition:aligned` | IASCongruences.lean | `Presentation.Aligned`, `Presentation.aligned_iff_rel` |
| Lem 3.24 | `lemma:aligned` | IASAlignment.lean | `Presentation.lem_3_24_ab`, `Presentation.lem_3_24_bc`, `Presentation.lem_3_24_ca`, `Presentation.lem_3_24_posTh`, `Presentation.lem_3_24_finitary` |
| Lem 3.25 | `lemma:principal_aligned` | IASSupCongruence.lean, IASAlignment.lean | `SupCongruence.lem_3_25_1`, `SupCongruence.lem_3_25_1_greatest`, `Presentation.lem_3_25_2`, `Presentation.lem_3_25` |
| Thm 3.26 | `theorem:congruences` | IASAlignment.lean | `Presentation.thm_3_26` (+ `_hR`), `Presentation.thm_3_26_iff` (+ `_hR`), `Presentation.thm_3_26_1`, `Presentation.thm_3_26_2` (+ `_aligned`, `_hR`, `_atomizes`, `_fg`), `Presentation.thm_3_26_3` |
| Cor 3.27 | `corollary:compactness` | IASAlignment.lean | `Presentation.cor_3_27` (+ `_mp`, `_mpr`) |
| prose, §2–§3 (the ascending chain) | — | IASExampleChain.lean, IASExampleInfiniteChain.lean | after Def 2.8: `IASExamples.Chain.π_constM`, `π_not_interpPreserving`; after Prop 2.13: `IASExamples.InfiniteChain.insert_phiInf_atomizes_PF`, `not_atomizes_PM_insert_phiInf`; after Thm 2.22: `Chain.π_surjective`, `π_map_sup`, `π_surjective_hom_not_interpPreserving`, `InfiniteChain.phiInf_not_mem_Omega_PM`; before Def 3.23: `Chain.collapse`, `qt0_pos_M_neg_N`; after Cor 3.27: `Chain.crossingCongruence_eq_collapse`, `not_thetaR_rel_zero_top`, `not_aligned`, `class_zero_no_max`, `exists_crossingCongruence_le_upTo`, `cor_3_27_condition_fails`, `rel_all_of_aligned`, `ker_hR_rel_all`, `crossing_subsingleton`, `thetaR_lt_ker` |
| prose after Cor 3.27 | — | IASAlignment.lean | `Presentation.ker_nu_aligned`, `Presentation.quot_ker_nu_interpIso`; `Presentation.quot_ker_interpIso` |

### Section 4 — Atom redundancy in infinite semilattices

| item | label | file | Lean declarations |
|---|---|---|---|
| Prop 4.1 | `proposition:atom_join_right_to_left` | IASRemovability.lean, IASPinningTerms.lean | `Presentation.prop_4_1`, `Presentation.prop_4_1_general`, `prop_4_1_theory` |
| Def 4.2 | — | IASPinningTerms.lean, IASPinned.lean | `FullPinMem`, `Presentation.Pins`, `Presentation.fullPin_pins`, `Presentation.nu_eq_of_pins`, `Presentation.pins_isLUB` |
| Thm 4.3 | `theorem:complete_semilattice_atom_join` | IASPinned.lean, IASPinningTerms.lean | `Presentation.thm_4_3`; `thm_4_3_theory`, `Presentation.remSet_eq_rdcSet_of_pinned` |
| Ex 4.4 | `example:infinite_chain` | IASExampleInfiniteChain.lean | `IASExamples.InfiniteChain.A4_atomizes_PF`, `A4_atomizes_PM`, `top_duple_pos_PM`, `insert_phiInf_atomizes_PF`, `insert_phiInf_different`, `phiInf_not_reducible_A4`; after Prop 4.12: `phiInf_mem_WRM`, `phiInf_mem_NRM`, `Omega_PF`, `NR_PF_eq_Omega`, `phiC_succ_unique_discriminator`, `phiC_succ_mem_NWRM`, `phiC_zero_mem_NWRM`, `A4_eq_NWRM`, `A4_least`, `NR_PF_not_subset_A4` |
| Prop 4.5 | `proposition:redundancy_if_complete` | IASPinned.lean, IASPinningTerms.lean | `Presentation.prop_4_5`; `prop_4_5_theory`, `Presentation.rdcSet_eq_rM_of_pinned` |
| Thm 4.6 | `theorem:weakly_redundant_removable` | IASRemovability.lean, IASPinningTerms.lean | `Presentation.thm_4_6`, `Presentation.removable_iff_weaklyRedundant`, `Presentation.wrM_eq_remM`, `Presentation.nwrM_eq_nremM`; `posTh_diff_insert_iff_criterion`, `Presentation.spawns_diff_singleton_iff` |
| Def 4.7 | `definition:redundancy` | IASRedundancy.lean, IASRemovability.lean | `RedundantM`, `NonRedundantM`, `WeaklyRedundantM`, `NonWeaklyRedundantM`, `RSetM`, `NRSetM`, `WRSetM`, `NWRSetM`, `Presentation.RM`, `Presentation.NRM`, `Presentation.WRM`, `Presentation.NWRM`; `WeaklyRedundant` (the two conditions for any set of atoms) |
| Lem 4.8 | `lemma:redundant_implies_in_model` | IASRemovability.lean, IASRedundancy.lean | `Presentation.lem_4_8`, `lem_4_8_theory` |
| Prop 4.9 | — | IASRemovability.lean, IASRedundancy.lean | `Presentation.prop_4_9`, `prop_4_9_theory` |
| Cor 4.10 | `corollary:every_atomization_contains_non-weekly_redundant` | IASRemovability.lean | `Presentation.cor_4_10`, `Presentation.cor_4_10_subset`, `Presentation.cor_4_10_least`, `Presentation.IsLeastAtomization.eq_nwrM` |
| Prop 4.11 | `proposition:redundancy_and_weak_redundancy` | IASRemovability.lean, IASPinned.lean, IASRedundancy.lean | `Presentation.prop_4_11_1`, `Presentation.prop_4_11_2`, `prop_4_11_1_theory` |
| Prop 4.12 | `proposition:NWR_pinned` | IASClassification.lean | `Presentation.prop_4_12`, `Presentation.nrM_diff_nwrM` |
| Ex 4.13 | `example:every_atom_redundant` | IASExampleEveryRedundant.lean | `IASExamples.ex_4_13_atomizes`, `ex_4_13_redundant`, `ex_4_13_weaklyRedundant`, `ex_4_13_NWR_empty`, `ex_4_13_no_least_atomization`, `ex_4_13_nr_atomizes`, `ex_4_13_duple_pos_Mc`, `ex_4_13_Mc_ne_freest`, `ex_4_13_NWR_Mc_empty`, `ex_4_13_NR_Mc_empty`, `ex_4_13_every_compatible_redundant_Mc`; after Prop 4.5: `ex_4_13_eta_rM`, `ex_4_13_eta_not_reducible_A`, `ex_4_13_prop_4_5_fails`; after Prop 4.29: `ex_4_13_single_weaklyRedundant` |
| Def 4.14 | — | IASAtomCardinality.lean (header) | no named predicate: `φ.Uc.Finite`, `φ.Uc.Infinite`, `φ.Ucᶜ.Finite`, `φ.Ucᶜ.Infinite` |
| Prop 4.15 | `proposition:finite_constant_segments_non_redundant` | IASAtomCardinality.lean | `Presentation.prop_4_15`, `prop_4_15_theory`; `Presentation.isJoinOf_nrM_of_finite` |
| Cor 4.16 | `corollary:finite-implies-finite-after-crossing` | IASAtomCardinality.lean | `Presentation.cor_4_16`, `cor_4_16_theory` |
| Cor 4.17 | `corollary:finite_theory_non_redundant` | IASAtomCardinality.lean | `Presentation.cor_4_17`, `cor_4_17_crossList`; `Presentation.isLeastAtomization_nwrM_of_isFreest_of_isComplete` |
| Prop 4.18 | `proposition:compatible_atoms_decomposition` | IASRemovability.lean, IASRedundancy.lean | `Presentation.prop_4_18_1`, `Presentation.prop_4_18_2`, `prop_4_18_1`, `prop_4_18_2` |
| Prop 4.19 | `proposition:completion_atomization_base` | IASFreestCompletion.lean, IASCompletions.lean | `Presentation.prop_4_19_1`, `Presentation.prop_4_19_2`, `Presentation.omega_subset_of_hasCompletion`; `prop_4_19_2_atoms` |
| Def 4.20 | — | IASCompletions.lean | `CompletelyEquivalent` |
| Prop 4.21 | — | IASFreestCompletion.lean, IASCompletions.lean | `Presentation.prop_4_21`, `prop_4_21_theory` |
| Thm 4.22 | `theorem:freest_completion` | IASFreestCompletion.lean, IASCompletions.lean | `Presentation.IsFreestCompletion`, `Presentation.thm_4_22`, `Presentation.thm_4_22_Omega_atomizes`, `Presentation.IsFreestCompletion.atomizes_Omega`, `Presentation.IsFreestCompletion.interpIso`; `thm_4_22_isFreest` |
| Cor 4.23 | `corollary:freest_completion_same_atoms` | IASFreestCompletion.lean, IASCompletions.lean | `Presentation.cor_4_23`, `Presentation.cor_4_23_spawned`, `Presentation.IsFreestCompletion.nrM_eq`; `cor_4_23_theory` |
| Ex 4.24 | — | IASExamplesCompletionChain.lean | `IASExamples.ex_4_24_r_not_fg`, `ex_4_24_A_atomizes_MA`, `ex_4_24_r_pos_MA`, `ex_4_24_A_atomizes_S`, `ex_4_24_isJoinOf_B`, `ex_4_24_completelyEquivalent`, `ex_4_24_single_nonRedundant`, `ex_4_24_single_weaklyRedundant`, `ex_4_24_B_nonRedundant_weaklyRedundant`, `ex_4_24_phi0_notMem_A`, `ex_4_24_phi0_not_isJoinOf_A`, `ex_4_24_MA_not_freest`, `ex_4_24_B_atomizes_freest`, `ex_4_24_freest_eq_Ftilde` |
| Prop 4.25 | `proposition:reduntant_not_union_infinite_atom_chain` | IASLimitAtoms.lean | `Presentation.prop_4_25`, `prop_4_25_theory`, `exists_redundantM_notUnionNR_narrower` |
| Prop 4.26 | `proposition:ascending_chain_terms` | IASLimitAtoms.lean | `Presentation.prop_4_26`, `prop_4_26_theory` |
| Cor 4.27 | — | IASLimitAtoms.lean | `Presentation.cor_4_27` |
| Cor 4.28 | `corollary:ascending_chain_least_atomization` | IASLimitAtoms.lean, IASChainCondition.lean, IASPinned.lean | `Presentation.cor_4_28`, `Presentation.exists_finite_pins_of_acc`, `Presentation.pinned_of_acc`; the paragraph after it: `Presentation.acc_iff_no_chain`, `Presentation.exists_finite_join_of_acc`, `Presentation.complete_and_finitelyGenerated_of_acc`, `Presentation.readings_agree_of_acc` |
| Prop 4.29 | `proposition:limit_atom_finite_generated` | IASLimitAtoms.lean | `Presentation.prop_4_29`, `Presentation.prop_4_29_clauses`, `prop_4_29_theory`, `prop_4_29_ascending` |
| Def 4.30 | — | IASLimitAtoms.lean | `LimitAtom`, `LimitAtom.weaklyRedundantM` |
| Thm 4.31 | `theorem:finitely_generated_join_redundant` | IASLimitAtoms.lean | `Presentation.thm_4_31`, `thm_4_31_theory`; `nextAtom`, `atomChain`, `atomChain_inv` |
| Rem 4.32 | `remark:Birkhoff_Frink` | IASBirkhoffFrink.lean, IASBirkhoffFrinkAtoms.lean, IASBirkhoffFrinkLattice.lean, IASMathlibCompletelyIrreducible.lean, IASMathlibFinitaryClosure.lean | `Presentation.IsClosedC`, `Presentation.rem_4_32_compatible_iff_closed`, `rem_4_32_discriminates_iff`, `Presentation.isClosedC_ne_univ_iff`, `Presentation.rem_4_32_existsUnique`, `rem_4_32_join`, `Presentation.rem_4_32_nr_iff`, `Presentation.closureC_isFinitary`, `Presentation.rem_4_32_birkhoffFrink`, `Presentation.rem_4_32_thm_4_31_birkhoffFrink`, `Presentation.rem_4_32_prop_4_29` |
| Prop 4.33 | `proposition:completion_finitely_generated_NR` | IASFreestCompletion.lean, IASLimitAtoms.lean | `Presentation.prop_4_33`, `Presentation.prop_4_33_atomizes`; `isJoinOf_nrSetM_of_mem_Omega_of_finitary` |
| Prop 4.34 | `proposition:coinfinite_weakly_redundant` | IASClassification.lean | `Presentation.prop_4_34`, `prop_4_34_theory` |
| Prop 4.35 | — | IASClassification.lean | `Presentation.prop_4_35`, `prop_4_35_theory` |
| Ex 4.36 | — | IASExamplesCompletionChain.lean | `IASExamples.ex_4_36_Omega_eq`, `ex_4_36_zero_redundant`, `ex_4_36_nonWeaklyRedundant`, `ex_4_36_coinfinite`; after Def 4.2: `ex_4_36_fullPin_not_term`, `ex_4_36_pin`, `ex_4_36_pins` |
| Prop 4.37 | `proposition:atom_classification_finitely_generated` | IASClassification.lean | `Presentation.prop_4_37_1`, `Presentation.prop_4_37_2` |
| Cor 4.38 | — | IASClassification.lean | `Presentation.cor_4_38`, `cor_4_38_theory` |

## By file

In the order in which the root module `InfiniteAtomizedSemilattices.lean` imports them.

| file | items |
|---|---|
| IASBasic.lean | Def 2.1, Def 2.2, Def 2.3, Def 2.4, Def 2.5, Rem 2.11 |
| IASAtoms.lean | Def 2.15 |
| IASDuples.lean | Def 2.7, Def 2.15 |
| IASTheories.lean | Def 2.16, Def 3.8 |
| IASPresentation.lean | Def 2.1, Def 2.2, Def 2.6, Def 2.10, Def 2.16, Def 3.8 |
| IASAxiomLemmas.lean | Rem 2.12, Prop 2.13, Prop 2.14 |
| IASCompatibleAtoms.lean | Prop 2.17, Prop 2.18, Prop 2.19, Prop 2.20 |
| IASTermsMonotone.lean | no numbered item: two sentences of the prose of §2 — the value of a term does not depend on `T` (after Def 2.6), and an atomization with respect to `T′ ⊇ T` is one with respect to `T` (after Prop 2.13) |
| IASInterpHom.lean | Def 2.8, Def 2.9 |
| IASAtomJoin.lean | Def 3.1, Def 3.2, Prop 3.3, Cor 3.4 |
| IASFreedom.lean | Def 3.5, Prop 3.6, Def 3.7, Prop 3.9 |
| IASSpawned.lean | Prop 2.21 |
| IASSubdirect.lean | Thm 2.22 |
| IASFullCrossing.lean | Def 3.10, Prop 3.11, Def 3.12, Thm 3.13, Cor 3.14, Cor 3.15, Def 3.16 |
| IASCrossingSets.lean | Def 3.17, Lem 3.18, Thm 3.19, Prop 3.20, Cor 3.21 |
| IASSupCongruence.lean | Def 3.22, Lem 3.25 — congruences and quotients of join-semilattices |
| IASCongruences.lean | Def 3.23 — and the prose before Thm 3.26: the congruence `θ_R`, the homomorphism `h_R`, kernel congruences |
| IASAlignment.lean | Lem 3.24, Lem 3.25, Thm 3.26, Cor 3.27, prose after Cor 3.27 |
| IASExampleChain.lean | prose of §2–§3 (the ascending chain) |
| IASPinningTerms.lean | Prop 4.1, Def 4.2, Thm 4.3, Prop 4.5, Thm 4.6 |
| IASRedundancy.lean | Def 4.7, Lem 4.8, Prop 4.9, Prop 4.11, Prop 4.18 |
| IASRemovability.lean | Prop 4.1, Thm 4.6, Def 4.7, Lem 4.8, Prop 4.9, Cor 4.10, Prop 4.11, Prop 4.18 |
| IASPinned.lean | Def 4.2, Thm 4.3, Prop 4.5, Prop 4.11, Cor 4.28 |
| IASChainCondition.lean | Cor 4.28 |
| IASBirkhoffFrink.lean | Rem 4.32 — the closed sets of constants |
| IASAtomCardinality.lean | Def 4.14, Prop 4.15, Cor 4.16, Cor 4.17 |
| IASCompletions.lean | Prop 4.19, Def 4.20, Prop 4.21, Thm 4.22, Cor 4.23 — carrier-free forms |
| IASLimitAtoms.lean | Prop 4.25, Prop 4.26, Cor 4.27, Cor 4.28, Prop 4.29, Def 4.30, Thm 4.31, Prop 4.33 |
| IASClassification.lean | Prop 4.12, Prop 4.34, Prop 4.35, Prop 4.37, Cor 4.38 |
| IASFreestCompletion.lean | Prop 4.19, Prop 4.21, Thm 4.22, Cor 4.23, Prop 4.33 |
| IASExampleEveryRedundant.lean | Ex 4.13 |
| IASExamplesCompletionChain.lean | Ex 4.24, Ex 4.36 |
| IASExampleInfiniteChain.lean | Rem 2.12, prose of §2–§3 (the ascending chain), Ex 4.4 |
| IASMathlibCompletelyIrreducible.lean | Rem 4.32 — general lattice theory on Mathlib only: completely meet-irreducible elements and the decomposition theorem of Birkhoff and Frink in a compactly generated complete lattice |
| IASMathlibFinitaryClosure.lean | Rem 4.32 — general lattice theory on Mathlib only: closure operators of finite character, whose closed elements form an algebraic lattice |
| IASBirkhoffFrinkAtoms.lean | Rem 4.32 — atoms and closed sets |
| IASBirkhoffFrinkLattice.lean | Rem 4.32 — Thm 4.31 from the theorem of Birkhoff and Frink |
