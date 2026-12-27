module

import all InfiniteAtomizedSemilattices.IASBasic
import all InfiniteAtomizedSemilattices.IASAtoms
import all InfiniteAtomizedSemilattices.IASDuples
import all InfiniteAtomizedSemilattices.IASTheories
import all InfiniteAtomizedSemilattices.IASPresentation
import all InfiniteAtomizedSemilattices.IASAxiomLemmas
import all InfiniteAtomizedSemilattices.IASCompatibleAtoms
import all InfiniteAtomizedSemilattices.IASTermsMonotone
import all InfiniteAtomizedSemilattices.IASInterpHom
import all InfiniteAtomizedSemilattices.IASAtomJoin
import all InfiniteAtomizedSemilattices.IASFreedom
import all InfiniteAtomizedSemilattices.IASSpawned
import all InfiniteAtomizedSemilattices.IASSubdirect
import all InfiniteAtomizedSemilattices.IASFullCrossing
import all InfiniteAtomizedSemilattices.IASCrossingSets
import all InfiniteAtomizedSemilattices.IASSupCongruence
import all InfiniteAtomizedSemilattices.IASCongruences
import all InfiniteAtomizedSemilattices.IASAlignment
import all InfiniteAtomizedSemilattices.IASExampleChain
import all InfiniteAtomizedSemilattices.IASPinningTerms
import all InfiniteAtomizedSemilattices.IASRedundancy
import all InfiniteAtomizedSemilattices.IASRemovability
import all InfiniteAtomizedSemilattices.IASPinned
import all InfiniteAtomizedSemilattices.IASChainCondition
import all InfiniteAtomizedSemilattices.IASBirkhoffFrink
import all InfiniteAtomizedSemilattices.IASAtomCardinality
import all InfiniteAtomizedSemilattices.IASCompletions
import all InfiniteAtomizedSemilattices.IASLimitAtoms
import all InfiniteAtomizedSemilattices.IASClassification
import all InfiniteAtomizedSemilattices.IASFreestCompletion
import all InfiniteAtomizedSemilattices.IASExampleEveryRedundant
import all InfiniteAtomizedSemilattices.IASExamplesCompletionChain
import all InfiniteAtomizedSemilattices.IASExampleInfiniteChain
import all InfiniteAtomizedSemilattices.IASMathlibCompletelyIrreducible
import all InfiniteAtomizedSemilattices.IASMathlibFinitaryClosure
import all InfiniteAtomizedSemilattices.IASBirkhoffFrinkAtoms
import all InfiniteAtomizedSemilattices.IASBirkhoffFrinkLattice
/-! # Axiom audit

Part 1 is one `#print axioms` for every declaration of the library, module by module in the
order of the root module, and in each module in the order of the file: 1056 declarations in
37 modules. The expected output line for each is

    '<name>' depends on axioms: [propext, Classical.choice, Quot.sound]

or a line with a subset of these three, or `'<name>' does not depend on any axioms`. What
must never appear is `sorryAx`, or any axiom other than these three. The 4 private lemmas of
the library cannot be named here; they are covered by Part 2.

Part 2 is a sweep over every constant declared in a module of the library, the private and
the automatically generated ones included: it collects the axioms of each (`collectAxioms`,
the function behind `#print axioms`), prints one summary line, and fails if any constant
depends on an axiom other than the three above.

Run from the package root once the library is built:
    lake env lean scripts/AxiomAudit.lean
`scripts/build_all.py` runs it last and checks the output.
-/

/-! ## Part 1: every declaration, by module -/

-- IASBasic: sets of terms and the freest semilattices (paper §2)
#print axioms le_iff_join_eq_right
#print axioms TermSet
#print axioms TermSet.fin
#print axioms TermSet.all
#print axioms TermSet.IsComplete
#print axioms TermSet.IsFinitary
#print axioms TermSet.all_isComplete
#print axioms TermSet.fin_isFinitary
#print axioms TermSet.IsComplete.mem_of_nonempty
#print axioms TermSet.mem_coe
#print axioms TermSet.mem_of_finite_of_nonempty
#print axioms Free
#print axioms Free.constants
#print axioms Free.constants_nonempty
#print axioms Free.const
#print axioms Free.constants_const
#print axioms Free.constants_sup
#print axioms Free.le_def
#print axioms Free.le_iff_constants_subset
#print axioms Free.toAll
#print axioms Free.toAll_injective
#print axioms Free.toAll_sup
#print axioms Free.toAll_constants
#print axioms Free.toAll_const
#print axioms Free.ofFin
#print axioms Free.ofFin_injective
#print axioms Free.ofFin_sup
#print axioms Free.ofFin_const

-- IASAtoms: atoms over `C` and the relation `φ < t` (paper §2)
#print axioms Atom
#print axioms Atom.Uc
#print axioms Atom.Uc_nonempty
#print axioms Atom.ofUc
#print axioms Atom.ofUc_Uc
#print axioms Atom.ext
#print axioms Atom.Uc_injective
#print axioms Atom.single
#print axioms Atom.single_Uc
#print axioms Atom.single_injective
#print axioms Atom.zero
#print axioms Atom.zero_Uc
#print axioms Atom.loSet
#print axioms Atom.loSet_iff_exists
#print axioms Atom.loSet_mono
#print axioms Atom.loSet_singleton
#print axioms Atom.loSet_union
#print axioms Atom.loSet_sUnion
#print axioms Atom.loSet_iUnion
#print axioms Atom.single_loSet
#print axioms Atom.zero_loSet
#print axioms Free.lo
#print axioms Free.lo_def
#print axioms Free.lo_iff_loSet
#print axioms Free.lo_mono
#print axioms Free.lo_sup
#print axioms Free.lo_const
#print axioms Free.zero_lo
#print axioms Free.lo_toAll
#print axioms Free.lo_ofFin

-- IASDuples: duples and discrimination (paper §2)
#print axioms Duple
#print axioms IsDupleOver
#print axioms IsDupleOf
#print axioms IsFGDuple
#print axioms IsDupleOf.isDupleOver
#print axioms IsFGDuple.isDupleOf
#print axioms Discriminates
#print axioms discriminates_iff
#print axioms Discriminates.mono_left
#print axioms Discriminates.anti_right
#print axioms Discriminates.of_singleton_left
#print axioms Discriminates.exists_singleton_left

-- IASTheories: the theories of a set of atoms (paper §2 and §3)
#print axioms atOrder
#print axioms atOrder_refl
#print axioms atOrder_trans
#print axioms atOrder_of_subset
#print axioms atOrder_anti_atoms
#print axioms atOrder_union_left
#print axioms atOrder_union_right
#print axioms atOrder_union_left_iff
#print axioms atOrder_union_atoms
#print axioms posTh
#print axioms negTh
#print axioms mem_posTh
#print axioms mem_negTh
#print axioms disjoint_posTh_negTh
#print axioms posTh_union_negTh
#print axioms posTh_anti
#print axioms posTh_union_atoms
#print axioms negTh_union_atoms
#print axioms La
#print axioms mem_La
#print axioms La_subset
#print axioms La_mono
#print axioms La_union
#print axioms atOrder_iff_La_subset
#print axioms Compatible
#print axioms compatible_iff_not_discriminates
#print axioms Compatible.anti
#print axioms Omega
#print axioms mem_Omega
#print axioms subset_Omega
#print axioms mem_Omega_iff_discriminates_neg
#print axioms posTh_union_of_subset_Omega
#print axioms mem_Omega_iff_posTh_insert
#print axioms posTh_Omega
#print axioms Omega_eq_of_posTh_eq
#print axioms Omega_idem
#print axioms zero_mem_Omega
#print axioms Spawns
#print axioms Spawns.mono
#print axioms spawns_iff_La_nonempty
#print axioms spawns_of_zero_mem
#print axioms spawns_insert_zero

-- IASPresentation: semilattices over `C` and atomizations (paper §2)
#print axioms Presentation
#print axioms Presentation.constM
#print axioms Presentation.nu_const
#print axioms Presentation.isLUB_constM_image
#print axioms Presentation.nu_sup
#print axioms Presentation.nu_mono
#print axioms Presentation.posTh
#print axioms Presentation.negTh
#print axioms Presentation.mem_posTh
#print axioms Presentation.isDupleOf_of_mem_posTh
#print axioms Presentation.pair_mem_posTh
#print axioms Presentation.lo
#print axioms Presentation.Omega
#print axioms Presentation.mem_Omega
#print axioms Presentation.FinitelyGenerated
#print axioms Presentation.Complete
#print axioms Presentation.finitelyGenerated_of_isFinitary
#print axioms Presentation.complete_of_isComplete
#print axioms Atomizes
#print axioms Atomizes.nu_eq_iff
#print axioms Atomizes.loSet_congr
#print axioms Atomizes.lo_nu
#print axioms Atomizes.lo_constM
#print axioms Atomizes.nu_isLUB'
#print axioms Atomizes.posTh_eq
#print axioms Atomizes.negTh_eq
#print axioms Atomizes.Omega_eq
#print axioms Atomizes.subset_Omega
#print axioms Atomizes.union_of_subset_Omega
#print axioms atomizes_iff_posTh_eq
#print axioms SpelledAxioms
#print axioms Atomizes.spelledAxioms
#print axioms SpelledAxioms.atomizes
#print axioms atomizes_iff_exists_spelledAxioms
#print axioms SpelledAxioms.lo_eq_intrinsic
#print axioms Free.isLUB_const_image
#print axioms Pfree
#print axioms Pfree_fin_finitelyGenerated
#print axioms Pfree_all_complete

-- IASAxiomLemmas: (AS3b), and the order of an atomized semilattice and its lower atomic segments
--   (paper §2, Propositions 2.13 and 2.14)
#print axioms La_iUnion
#print axioms AxAS3
#print axioms AxAS3b
#print axioms AxAS4f
#print axioms AxAntisymm
#print axioms Determined
#print axioms prop_2_13_1
#print axioms prop_2_13_2
#print axioms prop_2_13_3
#print axioms SpelledAxioms.as4f
#print axioms rem_2_12_as4_of_as4f
#print axioms Presentation.La
#print axioms Presentation.mem_La
#print axioms Presentation.La_subset_atoms
#print axioms Presentation.prop_2_14_1
#print axioms Presentation.nu_iUnion_isLUB
#print axioms Presentation.prop_2_14_4_isLUB
#print axioms Atomizes.La_nu
#print axioms Atomizes.prop_2_14_2
#print axioms Atomizes.prop_2_14_3
#print axioms Atomizes.prop_2_14_4
#print axioms Atomizes.prop_2_14_5
#print axioms Atomizes.lo_sup
#print axioms Atomizes.La_sup
#print axioms Atomizes.eq_iff_La_eq

-- IASCompatibleAtoms: compatible atoms and the freest semilattices (paper §2)
#print axioms Atomizes.omega_atomizes
#print axioms Atomizes.mem_Omega_iff_posTh_insert
#print axioms Atomizes.le_iff_not_exists_omega_discriminates
#print axioms mem_Omega_Pfree
#print axioms Omega_Pfree_eq_univ
#print axioms prop_2_17
#print axioms prop_2_18
#print axioms univ_atomizes_Pfree
#print axioms Presentation.prop_2_19_1
#print axioms Atomizes.lo_nu_of_mem_Omega
#print axioms Atomizes.lo_sup_of_mem_Omega
#print axioms Atomizes.prop_2_19_2
#print axioms prop_2_20
#print axioms posTh_insert_zero
#print axioms spawns_iff_cover
#print axioms spawns_iff_biUnion_Uc_eq_univ
#print axioms Atomizes.atomizes_insert_iff
#print axioms atomizes_iff_as3_and_cover

-- IASTermsMonotone: the dependence on the set of terms (paper §2, prose after Definition 2.6 and
--   after Proposition 2.13)
#print axioms Presentation.nu_eq_of_constM_eq
#print axioms Presentation.atomizes_mono_terms

-- IASInterpHom: interpretation-preserving homomorphisms and completions (paper §2, Definitions 2.8
--   and 2.9)
#print axioms InterpHom
#print axioms InterpHom.map_nu_of_subset
#print axioms InterpHom.map_const
#print axioms InterpHom.mono
#print axioms InterpHom.id
#print axioms InterpHom.comp
#print axioms InterpHom.ext_of_map_nu
#print axioms InterpHom.ext_apply
#print axioms Presentation.nuHom
#print axioms Presentation.nuHom_toFun
#print axioms InterpHom.IsCompletion
#print axioms InterpHom.IsCompletion.complete
#print axioms InterpHom.IsCompletion.subset
#print axioms Presentation.HasCompletion
#print axioms Presentation.HasCompletion.allTerms
#print axioms Presentation.InterpIso
#print axioms Presentation.InterpIso.refl
#print axioms Presentation.InterpIso.symm
#print axioms Presentation.InterpIso.of_bijective

-- IASAtomJoin: the join of atoms (paper §3, opening)
#print axioms Atom.join
#print axioms Atom.join_Uc
#print axioms Atom.le_iff_Uc_subset
#print axioms Atom.lt_iff_Uc_ssubset
#print axioms Atom.iJoin
#print axioms Atom.iJoin_Uc
#print axioms Atom.sJoin
#print axioms Atom.sJoin_Uc
#print axioms Atom.Wider
#print axioms Atom.wider_iff_Uc_ssubset
#print axioms Atom.wider_iff_lt
#print axioms Atom.loSet_join
#print axioms Atom.loSet_iJoin
#print axioms Atom.loSet_sJoin
#print axioms prop_3_3_1
#print axioms prop_3_3_2
#print axioms prop_3_3_3
#print axioms prop_3_3_4
#print axioms cor_3_4
#print axioms cor_3_4_pair
#print axioms cor_3_4_sJoin
#print axioms join_mem_Omega
#print axioms iJoin_mem_Omega
#print axioms Presentation.join_mem_Omega
#print axioms Presentation.iJoin_mem_Omega
#print axioms prop_3_3_5

-- IASFreedom: relative freedom, discriminants and theories (paper §3)
#print axioms Free.transport
#print axioms Free.constants_transport
#print axioms Free.transport_mk
#print axioms Free.transport_sup
#print axioms Free.transport_const
#print axioms Free.transport_transport
#print axioms FreerHom
#print axioms FreerOrAsFree
#print axioms FreerHom.map_nu_transport
#print axioms FreerHom.map_const
#print axioms FreerHom.mono
#print axioms FreerHom.id
#print axioms FreerHom.comp
#print axioms FreerHom.ext_of_map_nu
#print axioms FreerHom.nu
#print axioms freerOrAsFree_Pfree
#print axioms nu_transport_le_of_posTh_subset
#print axioms nu_transport_eq_of_posTh_subset
#print axioms FreerHom.ofSubsetFun
#print axioms FreerHom.ofSubsetFun_nu
#print axioms FreerHom.ofPosThSubset
#print axioms FreerHom.ofPosThSubset_toFun
#print axioms freerOrAsFree_iff_posTh_subset
#print axioms prop_3_6
#print axioms FreerHom.eq_iff_pair_mem_posTh
#print axioms iso_of_posTh_eq
#print axioms interpIso_of_posTh_eq
#print axioms interpIso_of_freerOrAsFree_both
#print axioms dis
#print axioms mem_dis
#print axioms dis_subset
#print axioms mem_dis_iff_discriminates
#print axioms disSet
#print axioms mem_disSet
#print axioms disSet_subset
#print axioms dis_eq_empty_iff
#print axioms dis_eq_empty_iff_mem_posTh
#print axioms Atomizes.dis_nu
#print axioms prop_3_9_1
#print axioms prop_3_9_2

-- IASSpawned: the semilattice spawned by a set of atoms (paper §2, Proposition 2.21)
#print axioms Spawned
#print axioms Spawned.ofTerm
#print axioms Spawned.ofTerm_val
#print axioms Spawned.le_def
#print axioms Spawned.sup_val
#print axioms spawned
#print axioms spawned_T
#print axioms spawned_nu
#print axioms prop_2_21_1
#print axioms atomizes_spawned_of_spawns
#print axioms prop_2_21_2
#print axioms spawned_posTh
#print axioms Atomizes.toSpawned
#print axioms Atomizes.toSpawned_toFun_val
#print axioms Atomizes.toSpawned_injective
#print axioms Atomizes.toSpawned_surjective
#print axioms prop_2_21_3
#print axioms prop_2_21_3'
#print axioms spawned_lo_iff

-- IASSubdirect: atomized semilattices as subdirect products of two-element semilattices (paper §2,
--   Theorem 2.22)
#print axioms bool_eq_of_iff
#print axioms bool_eq_sup_of_iff
#print axioms bool_le_iff_imp
#print axioms bool_eq_true_of_true_le
#print axioms bool_isLUB_eq_true_iff
#print axioms Atom.exists_notMem_Uc_of_ne_zero
#print axioms Subdirect.factorNu
#print axioms Subdirect.factorNu_eq_true_iff
#print axioms Subdirect.factorNu_eq_false_of_not
#print axioms Subdirect.factorNu_const_eq_true_iff
#print axioms Subdirect.factor
#print axioms Subdirect.factor_T
#print axioms Subdirect.factor_nu
#print axioms Subdirect.atomizes_factor
#print axioms Subdirect.factor_interpIso_spawned
#print axioms Subdirect.chi
#print axioms Subdirect.chi_pos
#print axioms Subdirect.chi_neg
#print axioms Subdirect.chi_eq_true_iff
#print axioms Subdirect.chiHom
#print axioms Subdirect.chiHom_toFun
#print axioms Subdirect.factorOf
#print axioms Subdirect.prodMap
#print axioms Subdirect.prodMap_apply
#print axioms Subdirect.IsSubdirectEmbedding
#print axioms thm_2_22_1
#print axioms thm_2_22_1_nonempty
#print axioms Subdirect.U
#print axioms Subdirect.mem_U
#print axioms Subdirect.nu_eq_true_iff
#print axioms Subdirect.U_nonempty
#print axioms Subdirect.atomOf
#print axioms Subdirect.atomOf_Uc
#print axioms Subdirect.nu_eq_true_iff_loSet
#print axioms Subdirect.exists_notMem_U
#print axioms Subdirect.atomOf_ne_zero
#print axioms Subdirect.pi_nu
#print axioms Subdirect.pi_nu_eq_true_iff
#print axioms Subdirect.thm_2_22_2_atomizes
#print axioms Subdirect.thm_2_22_2_lo_iff
#print axioms Subdirect.thm_2_22_2_pi_eq_chi
#print axioms Subdirect.thm_2_22_2_atomizes_factor
#print axioms Subdirect.thm_2_22_2_iso
#print axioms thm_2_22_2
#print axioms thm_2_22_roundtrip
#print axioms thm_2_22_roundtrip_atom

-- IASFullCrossing: the full crossing of one duple, and of a finite list of duples (paper §3)
#print axioms joinSet
#print axioms mem_joinSet
#print axioms fullCross
#print axioms fullCross_subset_Omega
#print axioms fullCross_spawns
#print axioms posTh_subset_fullCross
#print axioms mem_posTh_fullCross
#print axioms prop_3_11
#print axioms IsFreest
#print axioms IsFreest.posTh_eq
#print axioms IsFreest.union_posTh_trans
#print axioms thm_3_13
#print axioms fullCross_of_mem_posTh
#print axioms cor_3_14
#print axioms crossList
#print axioms crossList_nil
#print axioms crossList_cons
#print axioms crossList_isFreest
#print axioms cor_3_15

-- IASCrossingSets: crossing a set of duples, atomizability, freest models (paper §3)
#print axioms crossSet
#print axioms crossSet_subset
#print axioms mem_crossSet
#print axioms fullCross_omega_eq
#print axioms Presentation.lem_3_18
#print axioms Presentation.zero_compatible
#print axioms Presentation.chosenAtoms
#print axioms Presentation.chosenAtoms_compatible
#print axioms Presentation.atomizes_chosenAtoms
#print axioms Presentation.thm_3_19
#print axioms Presentation.atomizes_Omega
#print axioms crossSet_spawns
#print axioms prop_3_20
#print axioms crossSet_posTh_eq_crossList
#print axioms Omega_univ_eq
#print axioms crossSet_univ_isFreest
#print axioms zero_mem_crossSet_univ
#print axioms cor_3_21_1_models
#print axioms cor_3_21_1_freest
#print axioms cor_3_21_1_unique
#print axioms cor_3_21_2
#print axioms cor_3_21_2_iso

-- IASSupCongruence: congruences of join-semilattices (paper §3, Def 3.22 to Lem 3.25)
#print axioms SupCongruence
#print axioms SupCongruence.rel
#print axioms SupCongruence.rel_refl
#print axioms SupCongruence.rel_symm
#print axioms SupCongruence.rel_trans
#print axioms SupCongruence.rel_sup_congr
#print axioms SupCongruence.ext
#print axioms SupCongruence.le_def
#print axioms SupCongruence.sInf
#print axioms SupCongruence.sInf_rel
#print axioms SupCongruence.sInf_le
#print axioms SupCongruence.le_sInf
#print axioms SupCongruence.principal
#print axioms SupCongruence.principal_rel
#print axioms SupCongruence.principal_le_iff
#print axioms SupCongruence.sSup
#print axioms SupCongruence.le_sSup
#print axioms SupCongruence.sSup_le
#print axioms SupCongruence.join
#print axioms SupCongruence.left_le_join
#print axioms SupCongruence.right_le_join
#print axioms SupCongruence.join_le
#print axioms SupCongruence.Quot
#print axioms SupCongruence.proj
#print axioms SupCongruence.proj_eq
#print axioms SupCongruence.instMaxQuot
#print axioms SupCongruence.proj_sup
#print axioms SupCongruence.instSemilatticeSupQuot
#print axioms SupCongruence.proj_surjective
#print axioms SupCongruence.proj_le
#print axioms SupCongruence.proj_mono
#print axioms SupCongruence.principal_join_eq
#print axioms SupCongruence.rel_of_rel_sup_both
#print axioms SupCongruence.PrincipalRel
#print axioms SupCongruence.PrincipalRel.symm
#print axioms SupCongruence.PrincipalRel.trans
#print axioms SupCongruence.PrincipalRel.sup_right
#print axioms SupCongruence.principalCongr
#print axioms SupCongruence.lem_3_25_1
#print axioms SupCongruence.lem_3_25_1_greatest
#print axioms SupCongruence.diag
#print axioms SupCongruence.sSup_empty_rel
#print axioms SupCongruence.comap
#print axioms SupCongruence.comap_rel
#print axioms SupCongruence.le_comap
#print axioms SupCongruence.quotCongr
#print axioms SupCongruence.quotCongr_rel_proj
#print axioms SupCongruence.comap_principal_proj

-- IASCongruences: `T`-aligned congruences, `θ_R`, `h_R` and its kernel (paper §3)
#print axioms posTh_lub_closed
#print axioms Presentation.quotMap
#print axioms Presentation.Aligned
#print axioms Presentation.quot
#print axioms Presentation.quot_T
#print axioms Presentation.quot_nu
#print axioms Presentation.quot_pair_mem_posTh
#print axioms Presentation.aligned_iff_rel
#print axioms InterpHom.ker
#print axioms InterpHom.ker_rel
#print axioms InterpHom.ker_proj_le
#print axioms FreerHom.ker
#print axioms FreerHom.ker_rel
#print axioms FreerHom.ker_proj_le
#print axioms negTh_Omega
#print axioms Presentation.crossSet_subset_presentation_Omega
#print axioms Presentation.kerCongruence
#print axioms Presentation.kerCongruence_rel
#print axioms Presentation.pair_mem_posTh_iff_of_subset_Omega
#print axioms Presentation.kerCongruence_rel_nu_iff
#print axioms Presentation.kerCongruence_rel_of_mem_posTh
#print axioms Presentation.crossingCongruence
#print axioms Presentation.thetaR_le_ker
#print axioms Presentation.posTh_subset_spawned_crossSet
#print axioms Presentation.crossHom
#print axioms Presentation.crossHom_nu
#print axioms Presentation.crossHom_unique
#print axioms Presentation.crossHom_ker
#print axioms Presentation.thetaR_le_ker_hR
#print axioms Presentation.kerCongruence_rel_sup_iff
#print axioms Presentation.kerCongruence_aligned
#print axioms Presentation.kerCongruence_quot_posTh
#print axioms Presentation.kerCongruence_quot_atomizes
#print axioms Presentation.principal_le_crossingCongruence
#print axioms Presentation.crossingCongruence_mono
#print axioms Presentation.crossingCongruence_singleton
#print axioms Presentation.crossingCongruence_insert
#print axioms Presentation.crossingCongruence_pair_swap

-- IASAlignment: aligned congruences and full crossing as a quotient (paper §3)
#print axioms SupCongruence.sup'_rel_squeeze
#print axioms Presentation.lem_3_24_ab
#print axioms Presentation.projHom
#print axioms Presentation.projHom_toFun
#print axioms Presentation.projHom_ker
#print axioms Presentation.lem_3_24_bc
#print axioms Presentation.lem_3_24_ca
#print axioms Presentation.lem_3_24_freer
#print axioms Presentation.lem_3_24_posTh
#print axioms Presentation.lem_3_24_finitary
#print axioms Presentation.quot_ker_posTh
#print axioms Presentation.quot_ker_interpIso
#print axioms Presentation.ker_nu_aligned
#print axioms Presentation.quot_ker_nu_interpIso
#print axioms Presentation.lem_3_25_2
#print axioms Presentation.lem_3_25
#print axioms Presentation.quot_models_of_thetaR_le
#print axioms Presentation.thm_3_26_min
#print axioms Presentation.thm_3_26
#print axioms Presentation.thm_3_26_hR
#print axioms Presentation.thm_3_26_iff
#print axioms Presentation.thm_3_26_iff_hR
#print axioms Presentation.thm_3_26_1_aligned
#print axioms Presentation.thm_3_26_1
#print axioms Presentation.aligned_join_principal
#print axioms Presentation.thm_3_26_2_aligned
#print axioms Presentation.thm_3_26_2
#print axioms Presentation.thm_3_26_2_hR
#print axioms Presentation.thm_3_26_2_atomizes
#print axioms Presentation.pairDuples
#print axioms Presentation.fgCongruence
#print axioms Presentation.pairDuples_isDupleOf
#print axioms Presentation.pairDuples_finite
#print axioms Presentation.crossingCongruence_pairDuples
#print axioms Presentation.thm_3_26_2_fg
#print axioms Presentation.thm_3_26_3_aligned
#print axioms Presentation.thm_3_26_3_crossSet
#print axioms Presentation.thm_3_26_3
#print axioms Presentation.crossingCongruence_rel_iff_exists_finite
#print axioms Presentation.cor_3_27_mpr
#print axioms Presentation.cor_3_27_mp
#print axioms Presentation.cor_3_27

-- IASExampleChain: the ascending chain `c₀ < c₁ < ⋯ < c_∞` with all its terms (paper §2 and §3)
#print axioms IASExamples.Chain.Const
#print axioms IASExamples.Chain.q
#print axioms IASExamples.Chain.sm
#print axioms IASExamples.Chain.γ
#print axioms IASExamples.Chain.γ_sm
#print axioms IASExamples.Chain.γ_q
#print axioms IASExamples.Chain.nuM
#print axioms IASExamples.Chain.nuM_const
#print axioms IASExamples.Chain.nuM_isLUB
#print axioms IASExamples.Chain.nuM_surjective
#print axioms IASExamples.Chain.PM
#print axioms IASExamples.Chain.PM_constM
#print axioms IASExamples.Chain.nuM_mk
#print axioms IASExamples.Chain.γ_sm_le_q
#print axioms IASExamples.Chain.γ_sm_le_sm
#print axioms IASExamples.Chain.γN
#print axioms IASExamples.Chain.γN_q
#print axioms IASExamples.Chain.γN_sm
#print axioms IASExamples.Chain.nuN
#print axioms IASExamples.Chain.nuN_const
#print axioms IASExamples.Chain.nuN_isLUB
#print axioms IASExamples.Chain.nuN_surjective
#print axioms IASExamples.Chain.PN
#print axioms IASExamples.Chain.PN_constM
#print axioms IASExamples.Chain.t₀
#print axioms IASExamples.Chain.nuM_t0
#print axioms IASExamples.Chain.nuN_t0
#print axioms IASExamples.Chain.qt0_posTh_M
#print axioms IASExamples.Chain.qt0_not_posTh_N
#print axioms IASExamples.Chain.qt0_pos_M_neg_N
#print axioms IASExamples.Chain.π
#print axioms IASExamples.Chain.π_top
#print axioms IASExamples.Chain.π_ne_top
#print axioms IASExamples.Chain.π_gamma
#print axioms IASExamples.Chain.π_map_sup
#print axioms IASExamples.Chain.π_constM
#print axioms IASExamples.Chain.π_surjective
#print axioms IASExamples.Chain.π_not_interpPreserving
#print axioms IASExamples.Chain.π_surjective_hom_not_interpPreserving
#print axioms IASExamples.Chain.R
#print axioms IASExamples.Chain.mem_R
#print axioms IASExamples.Chain.R_isDupleOf
#print axioms IASExamples.Chain.nuM_mk_sm
#print axioms IASExamples.Chain.collapse
#print axioms IASExamples.Chain.collapse_rel
#print axioms IASExamples.Chain.collapse_rel_iff
#print axioms IASExamples.Chain.collapse_rel_of_ne_top
#print axioms IASExamples.Chain.thetaR_rel_zero
#print axioms IASExamples.Chain.thetaR_rel_coe
#print axioms IASExamples.Chain.crossingCongruence_eq_collapse
#print axioms IASExamples.Chain.crossingCongruence_rel_iff_π
#print axioms IASExamples.Chain.thetaR_rel_const_zero
#print axioms IASExamples.Chain.not_thetaR_rel_t0_zero
#print axioms IASExamples.Chain.not_aligned
#print axioms IASExamples.Chain.upTo
#print axioms IASExamples.Chain.exists_crossingCongruence_le_upTo
#print axioms IASExamples.Chain.cor_3_27_condition_fails
#print axioms IASExamples.Chain.class_zero_no_max
#print axioms IASExamples.Chain.not_thetaR_rel_zero_top
#print axioms IASExamples.Chain.rel_all_of_aligned
#print axioms IASExamples.Chain.ker_hR_rel_all
#print axioms IASExamples.Chain.crossing_subsingleton
#print axioms IASExamples.Chain.thetaR_ne_ker
#print axioms IASExamples.Chain.thetaR_lt_ker

-- IASPinningTerms: unions of atoms and the pinning term (paper §4)
#print axioms Atom.loSet_mono_Uc
#print axioms mem_diff_singleton_of_ne
#print axioms ne_of_mem_diff_singleton
#print axioms mem_of_mem_diff_singleton
#print axioms Reducible
#print axioms IsJoinOfAtoms
#print axioms nonempty_of_Uc_eq_biUnion
#print axioms Reducible.mono
#print axioms Reducible.exists_component
#print axioms Reducible.isJoinOf
#print axioms isJoinOf_self_of_mem
#print axioms reducible_iff_sJoin
#print axioms Reducible.mem_Omega
#print axioms prop_4_1_theory
#print axioms FullPinMem
#print axioms discriminates_pinning
#print axioms fullPinMem_of_isComplete
#print axioms fullPinMem_of_finite_of_nonempty
#print axioms not_fullPinMem_zero
#print axioms exists_other_discriminator
#print axioms removable_iff_reducible_of_fullPinMem
#print axioms thm_4_3_theory
#print axioms prop_4_5_theory
#print axioms RemovabilityCriterion
#print axioms RemovabilityCriterion.exists_discriminator
#print axioms posTh_diff_insert_iff_criterion
#print axioms spawns_diff_of_criterion
#print axioms exists_term_subset_compl_of_nonempty

-- IASRedundancy: redundant, weakly redundant, non-redundant and non-weakly-redundant atoms (paper
--   §4)
#print axioms Atom.not_loSet_iff_subset_compl
#print axioms Atom.Uc_subset_of_not_loSet_compl
#print axioms RedundantM
#print axioms WRDiscrM
#print axioms NonRedundantM
#print axioms NonWRDiscrM
#print axioms RSetM
#print axioms WRDSetM
#print axioms NRSetM
#print axioms NWRDSetM
#print axioms mem_RSetM
#print axioms mem_WRDSetM
#print axioms mem_NRSetM
#print axioms mem_NWRDSetM
#print axioms redundantM_congr_posTh
#print axioms nonRedundantM_congr_posTh
#print axioms lem_4_8_redundant
#print axioms mem_Omega_of_wrDiscrM
#print axioms nonWRDiscrM_iff_exists_unique_discriminator
#print axioms nwrdSetM_subset_of_posTh_eq
#print axioms wrDiscrM_of_redundantM
#print axioms redundantM_of_wrDiscrM_of_fullPinMem
#print axioms nwrdSetM_subset_nrSetM
#print axioms nonRedundantM_iff_nonWRDiscrM_of_isComplete
#print axioms zero_mem_of_spawns_of_nonRedundantM
#print axioms prop_4_18_1
#print axioms RdcSet
#print axioms IrrSet
#print axioms mem_RdcSet
#print axioms mem_IrrSet
#print axioms irrSet_subset
#print axioms rdcSet_mono
#print axioms rSetM_eq
#print axioms nrSetM_eq
#print axioms WRDiscr
#print axioms WRDSet
#print axioms mem_WRDSet
#print axioms wrDiscr_iff_const_duples
#print axioms wrDiscrM_iff
#print axioms zero_wrDiscr
#print axioms wrDiscr_iff_criterion
#print axioms wrDiscr_of_reducible
#print axioms Atom.compl_nonempty_of_ne_zero
#print axioms IsJoinOfAtoms.exists_component
#print axioms atomizes_of_forall_isJoinOf
#print axioms WeaklyRedundant
#print axioms WRSet
#print axioms mem_WRSet
#print axioms WeaklyRedundantM
#print axioms NonWeaklyRedundantM
#print axioms WRSetM
#print axioms NWRSetM
#print axioms mem_WRSetM
#print axioms mem_NWRSetM
#print axioms weaklyRedundant_iff
#print axioms WeaklyRedundant.wrDiscr
#print axioms weaklyRedundantM_iff
#print axioms WeaklyRedundantM.wrDiscrM
#print axioms weaklyRedundant_iff_wrDiscr_of_ne_zero
#print axioms weaklyRedundantM_iff_wrDiscrM_of_ne_zero
#print axioms nonWeaklyRedundantM_iff_nonWRDiscrM_of_ne_zero
#print axioms lem_4_8_weaklyRedundant
#print axioms lem_4_8_theory
#print axioms prop_4_9_theory
#print axioms prop_4_11_1_theory
#print axioms prop_4_18_2

-- IASRemovability: atoms that can be removed from an atomization, and the sets of Def 4.7 for a
--   presented semilattice (paper §4)
#print axioms Atomizes.of_subset_of_subset_Omega
#print axioms Presentation.zero_mem_Omega
#print axioms Presentation.Removable
#print axioms Presentation.RemSet
#print axioms Presentation.mem_RemSet
#print axioms Presentation.RM
#print axioms Presentation.NRM
#print axioms Presentation.RemM
#print axioms Presentation.NRemM
#print axioms Presentation.WRDM
#print axioms Presentation.NWRDM
#print axioms Presentation.mem_NRemM
#print axioms Presentation.mem_NWRDM
#print axioms Presentation.rM_eq
#print axioms Presentation.nrM_eq
#print axioms Presentation.removable_iff_of_atomizes
#print axioms zero_reducible_iff_cover
#print axioms Presentation.zero_removable_iff_reducible
#print axioms Presentation.zero_nonRedundant_iff_exists_const
#print axioms Presentation.zero_mem_NRM_iff_exists_least
#print axioms Presentation.prop_4_1_general
#print axioms Presentation.prop_4_1
#print axioms Presentation.rdcSet_subset_rM
#print axioms Presentation.rM_subset_remM
#print axioms Presentation.nremM_subset_nrM
#print axioms Presentation.nremM_subset_of_atomizes
#print axioms Presentation.nremM_eq_sInter_atomizations
#print axioms Presentation.IsLeastAtomization
#print axioms Presentation.isLeastAtomization_nrem
#print axioms Presentation.IsLeastAtomization.eq_nrem
#print axioms Presentation.exists_isLeastAtomization_iff
#print axioms Presentation.mem_Omega_of_wrDiscr
#print axioms Presentation.lem_4_8_redundant
#print axioms Presentation.prop_4_18_1
#print axioms Presentation.nwrdM_subset_nrM
#print axioms Presentation.removable_iff_wrDiscr
#print axioms zero_weaklyRedundant_iff_reducible
#print axioms Presentation.WRM
#print axioms Presentation.NWRM
#print axioms Presentation.mem_WRM
#print axioms Presentation.mem_NWRM
#print axioms Presentation.wrM_eq
#print axioms Presentation.nwrM_eq
#print axioms Presentation.mem_NWRM_iff_mem_NWRDM
#print axioms Presentation.zero_mem_WRM_iff_mem_RM
#print axioms Presentation.spawns_diff_singleton_iff
#print axioms Presentation.thm_4_6
#print axioms Presentation.removable_iff_weaklyRedundant
#print axioms Presentation.wrM_eq_remM
#print axioms Presentation.nwrM_eq_nremM
#print axioms Presentation.lem_4_8_weaklyRedundant
#print axioms Presentation.lem_4_8
#print axioms Presentation.prop_4_9
#print axioms Presentation.cor_4_10
#print axioms Presentation.cor_4_10_subset
#print axioms Presentation.cor_4_10_least
#print axioms Presentation.IsLeastAtomization.eq_nwrM
#print axioms Presentation.prop_4_11_1
#print axioms Presentation.prop_4_18_2

-- IASPinned: terms pinning an atom, and semilattices whose atoms are pinned (paper §4)
#print axioms Presentation.Pins
#print axioms Presentation.Pinned
#print axioms Presentation.not_pins_zero
#print axioms Presentation.fullPin_pins
#print axioms Presentation.AscendingChainCondition
#print axioms Presentation.acc_iff_no_chain
#print axioms Presentation.fullPin_pins_of_isComplete
#print axioms Presentation.pinned_of_isComplete
#print axioms Presentation.pins_isLUB
#print axioms Presentation.nu_eq_of_pins
#print axioms Presentation.pinAtom
#print axioms Presentation.pinAtom_Uc
#print axioms Presentation.pinAtom_mem_Omega
#print axioms Presentation.pins_pinAtom
#print axioms Presentation.reducible_of_pins_of_wrDiscr
#print axioms Presentation.removable_iff_reducible_of_pins
#print axioms Presentation.remSet_eq_rdcSet_of_pinned
#print axioms Presentation.rdcSet_eq_rM_of_pinned
#print axioms Presentation.thm_4_3
#print axioms Presentation.prop_4_5
#print axioms Presentation.prop_4_11_2
#print axioms Presentation.rM_eq_wrM_of_pinned
#print axioms Presentation.nrM_eq_nwrM_of_pinned
#print axioms Presentation.nrM_subset_of_atomizes
#print axioms Presentation.rM_eq_wrM_of_isComplete
#print axioms Presentation.nrM_eq_nwrM_of_isComplete
#print axioms Presentation.nrM_subset_of_atomizes_of_isComplete
#print axioms Presentation.exists_isLeastAtomization_iff_of_isComplete

-- IASChainCondition: semilattices with no infinite ascending chain of terms (paper §4)
#print axioms Presentation.wellFounded_gt_of_acc
#print axioms Presentation.exists_maximal_of_acc
#print axioms Presentation.exists_finite_join_of_acc
#print axioms Presentation.complete_and_finitelyGenerated_of_acc
#print axioms Presentation.exists_finite_pins_of_acc
#print axioms Presentation.pinned_of_acc
#print axioms Presentation.const_term_mem_posTh_iff
#print axioms Presentation.readings_Omega_eq_of_acc
#print axioms Presentation.readings_atomizes_iff_of_acc
#print axioms Presentation.readings_agree_of_acc

-- IASBirkhoffFrink: closed sets of constants (paper §4, Remark 4.32)
#print axioms Presentation.IsClosedC
#print axioms Presentation.rem_4_32_compatible_iff_closed

-- IASAtomCardinality: finite atoms, and atomization by non-redundant atoms (paper §4)
#print axioms exists_nonRedundantM_component_bounded
#print axioms exists_nonRedundantM_component
#print axioms finite_mem_omega_isJoinOf_nonRedundantM
#print axioms nr_atomizes_of_forall_isJoinOf
#print axioms prop_4_15_theory
#print axioms fullCross_finite
#print axioms crossList_finite
#print axioms cor_4_16_theory
#print axioms singletonAtoms
#print axioms atOrder_singletonAtoms_iff
#print axioms spawns_singletonAtoms
#print axioms isFreest_empty_singletonAtoms
#print axioms crossList_spawns
#print axioms cor_4_17_crossList
#print axioms Presentation.isJoinOf_nrM_of_finite
#print axioms Presentation.prop_4_15
#print axioms Presentation.cor_4_16
#print axioms Presentation.cor_4_17
#print axioms Presentation.isLeastAtomization_nwrM_of_isFreest_of_isComplete

-- IASCompletions: completions, carrier-free (paper §4, Prop 4.19 – Cor 4.23)
#print axioms mem_posTh_iff_restrict_all
#print axioms posTh_eq_restrict_all
#print axioms mem_negTh_iff_restrict_all
#print axioms posTh_subset_posTh_all
#print axioms omega_all_subset_omega
#print axioms prop_4_19_2_atoms
#print axioms posTh_eq_of_posTh_all_eq
#print axioms CompletelyEquivalent
#print axioms CompletelyEquivalent.symm
#print axioms mem_of_mem_nonRedundantM_of_completelyEquivalent
#print axioms prop_4_21_theory
#print axioms thm_4_22_isFreest
#print axioms cor_4_23_theory
#print axioms Free.lift
#print axioms Free.constants_lift

-- IASLimitAtoms: chains of atoms, limit atoms and Thm 4.31 (paper §4)
#print axioms AscendingChain
#print axioms antitone_of_succ_subset
#print axioms subset_total_of_succ_subset
#print axioms exists_min_trace_bounded
#print axioms exists_min_trace
#print axioms chain_inter_finite_nonempty
#print axioms exists_trace_empty_of_chain
#print axioms limit_mem_Omega_of_chain
#print axioms limit_mem_Omega_and_wrDiscrM_of_ascendingChain
#print axioms redundantM_has_narrower
#print axioms redundantM_notUnionNR_const
#print axioms exists_redundantM_notUnionNR_narrower
#print axioms prop_4_25_theory
#print axioms prop_4_26_theory
#print axioms chain_Uc_of_isChain
#print axioms prop_4_29_discriminates
#print axioms prop_4_29_mem_Omega
#print axioms prop_4_29_wrDiscr
#print axioms prop_4_29_weaklyRedundant
#print axioms prop_4_29_theory
#print axioms prop_4_29_ascending
#print axioms LimitAtom
#print axioms LimitAtom.weaklyRedundantM
#print axioms nextAtom
#print axioms nextAtom_of_not_nonempty
#print axioms nextAtom_succ
#print axioms nextAtom_limit
#print axioms atomChain
#print axioms atomChain_eq
#print axioms atomChain_inv
#print axioms thm_4_31_theory
#print axioms isJoinOf_nrSetM_of_mem_Omega_of_finitary
#print axioms Presentation.prop_4_29_clauses
#print axioms Presentation.prop_4_29
#print axioms Presentation.thm_4_31
#print axioms Presentation.prop_4_33_atomizes
#print axioms Presentation.prop_4_25
#print axioms Presentation.prop_4_26
#print axioms Presentation.cor_4_27
#print axioms Presentation.cor_4_28

-- IASClassification: pinned, coinfinite and cofinite atoms (paper §4)
#print axioms exists_discriminates_of_not_atOrder
#print axioms finite_biUnion_list
#print axioms wrDiscrM_or_pinnedWeak_of_nonempty
#print axioms wrDiscrM_or_exists_term_of_coinfinite
#print axioms redundantM_of_wrDiscrM_of_cofinite
#print axioms cor_4_38_theory
#print axioms Presentation.mem_NWRDM_iff_pinned
#print axioms Presentation.pins_fullPin_of_cofinite
#print axioms Presentation.prop_4_12
#print axioms Presentation.nrM_diff_nwrM
#print axioms prop_4_34_theory
#print axioms prop_4_35_theory
#print axioms Presentation.prop_4_34
#print axioms Presentation.prop_4_37_1
#print axioms Presentation.prop_4_37_2
#print axioms Presentation.cor_4_38
#print axioms Presentation.prop_4_35

-- IASFreestCompletion: completions and the freest completion (paper §4, Prop 4.19, Prop 4.21, Thm
--   4.22, Cor 4.23, Prop 4.33)
#print axioms TermSet.eq_of_isComplete
#print axioms InterpHom.le_iff_of_injective
#print axioms Presentation.posTh_agree_of_isCompletion
#print axioms Presentation.nu_le_iff_of_agree
#print axioms Presentation.completionMap
#print axioms Presentation.completionMap_nu
#print axioms Presentation.completionHomOfAgree
#print axioms Presentation.completionHomOfAgree_injective
#print axioms Presentation.prop_4_19_1
#print axioms Presentation.prop_4_19_2
#print axioms Presentation.omega_subset_of_hasCompletion
#print axioms Presentation.IsFreestCompletion
#print axioms Presentation.thm_4_22_Omega_atomizes
#print axioms Presentation.posTh_agree_spawned_Omega
#print axioms Presentation.thm_4_22_hasCompletion
#print axioms Presentation.thm_4_22_freer
#print axioms Presentation.thm_4_22
#print axioms Presentation.IsFreestCompletion.posTh_eq
#print axioms Presentation.IsFreestCompletion.freerOrAsFree
#print axioms Presentation.IsFreestCompletion.interpIso
#print axioms Presentation.IsFreestCompletion.atomizes_Omega
#print axioms Presentation.omega_congr_posTh
#print axioms Presentation.cor_4_23_spawned
#print axioms Presentation.cor_4_23
#print axioms Presentation.IsFreestCompletion.nrM_eq
#print axioms Presentation.posTh_agree_spawned
#print axioms Presentation.hasCompletion_spawned
#print axioms Presentation.prop_4_21
#print axioms Presentation.prop_4_33

-- IASExampleEveryRedundant: Example 4.13 (paper §4)
#print axioms IASExamples.resAtom
#print axioms IASExamples.resAtom_Uc
#print axioms IASExamples.A13
#print axioms IASExamples.resAtom_mem_A13
#print axioms IASExamples.res_split
#print axioms IASExamples.ex_4_13_atomizes_freest
#print axioms IASExamples.zero_mem_A13
#print axioms IASExamples.ex_4_13_atomizes
#print axioms IASExamples.ex_4_13_Omega_univ
#print axioms IASExamples.ex_4_13_redundant
#print axioms IASExamples.ex_4_13_weaklyRedundant
#print axioms IASExamples.ex_4_13_NWR_empty
#print axioms IASExamples.ex_4_13_no_least_atomization
#print axioms IASExamples.ex_4_13_single_irredundant
#print axioms IASExamples.ex_4_13_nr_atomizes
#print axioms IASExamples.reducible_of_mem_A13
#print axioms IASExamples.Uc_infinite_of_mem_A13
#print axioms IASExamples.eta13
#print axioms IASExamples.eta13_Uc
#print axioms IASExamples.ex_4_13_eta_rM
#print axioms IASExamples.ex_4_13_eta_not_reducible_A
#print axioms IASExamples.ex_4_13_prop_4_5_fails
#print axioms IASExamples.Mc13
#print axioms IASExamples.ex_4_13_atomizes_Mc
#print axioms IASExamples.ex_4_13_duple_pos_Mc
#print axioms IASExamples.ex_4_13_Mc_ne_freest
#print axioms IASExamples.ex_4_13_redundant_Mc
#print axioms IASExamples.ex_4_13_NWR_Mc_empty
#print axioms IASExamples.ex_4_13_NR_Mc_empty
#print axioms IASExamples.ex_4_13_every_compatible_redundant_Mc
#print axioms IASExamples.chain13
#print axioms IASExamples.chain13_Uc
#print axioms IASExamples.chain13_ascending
#print axioms IASExamples.chain13_iInter
#print axioms IASExamples.ex_4_13_single_weaklyRedundant

-- IASExamplesCompletionChain: Example 4.24 and the descending chain of Example 4.36 (paper §4)
#print axioms IASExamples.single_not_reducible
#print axioms IASExamples.phiA0_24
#print axioms IASExamples.phiA0_24_Uc
#print axioms IASExamples.phiA1_24
#print axioms IASExamples.phiA1_24_Uc
#print axioms IASExamples.A24
#print axioms IASExamples.ex_4_24_Omega_B_univ
#print axioms IASExamples.ex_4_24_single_nonRedundant
#print axioms IASExamples.single_wrDiscrM_fin
#print axioms IASExamples.ex_4_24_single_weaklyRedundant
#print axioms IASExamples.ex_4_24_B_nonRedundant_weaklyRedundant
#print axioms IASExamples.ex_4_24_phi0_notMem_A
#print axioms IASExamples.ex_4_24_phi0_not_isJoinOf_A
#print axioms IASExamples.ex_4_24_isJoinOf_B
#print axioms IASExamples.ex_4_24_completelyEquivalent
#print axioms IASExamples.r24
#print axioms IASExamples.ex_4_24_r_not_fg
#print axioms IASExamples.ex_4_24_A_posTh
#print axioms IASExamples.ex_4_24_A_spawns
#print axioms IASExamples.ex_4_24_A_atomizes_S
#print axioms IASExamples.MA24
#print axioms IASExamples.ex_4_24_A_atomizes_MA
#print axioms IASExamples.ex_4_24_r_pos_MA
#print axioms IASExamples.ex_4_24_MA_not_freest
#print axioms IASExamples.ex_4_24_B_atomizes_freest
#print axioms IASExamples.ex_4_24_freest_eq_Ftilde
#print axioms IASExamples.φ36
#print axioms IASExamples.φ36_Uc
#print axioms IASExamples.A36
#print axioms IASExamples.chain36_loSet_single
#print axioms IASExamples.chain36_atOrder_single
#print axioms IASExamples.chain36_mem_posTh_single
#print axioms IASExamples.ex_4_36_Omega_eq
#print axioms IASExamples.ex_4_36_zero_redundant
#print axioms IASExamples.phi36_nonWRDiscrM
#print axioms IASExamples.ex_4_36_coinfinite
#print axioms IASExamples.ex_4_36_nonWeaklyRedundant
#print axioms IASExamples.ex_4_36_pin
#print axioms IASExamples.ex_4_36_fullPin_not_term
#print axioms IASExamples.ex_4_36_pins

-- IASExampleInfiniteChain: the ascending chain `c₀ < c₁ < ⋯ < c_∞` and its atoms (paper §2 and §4,
--   Example 4.4)
#print axioms IASExamples.InfiniteChain.nuFin
#print axioms IASExamples.InfiniteChain.nuFin_const
#print axioms IASExamples.InfiniteChain.nuFin_isLUB
#print axioms IASExamples.InfiniteChain.nuFin_surjective
#print axioms IASExamples.InfiniteChain.PF
#print axioms IASExamples.InfiniteChain.PF_constM
#print axioms IASExamples.InfiniteChain.nuFin_mk
#print axioms IASExamples.InfiniteChain.phiInf
#print axioms IASExamples.InfiniteChain.Kc
#print axioms IASExamples.InfiniteChain.q_mem_Kc
#print axioms IASExamples.InfiniteChain.sm_mem_Kc_iff
#print axioms IASExamples.InfiniteChain.sm_mem_Kc_self
#print axioms IASExamples.InfiniteChain.phiC
#print axioms IASExamples.InfiniteChain.phiC_Uc
#print axioms IASExamples.InfiniteChain.A4
#print axioms IASExamples.InfiniteChain.coe_succ_le_iff
#print axioms IASExamples.InfiniteChain.phiC_zero
#print axioms IASExamples.InfiniteChain.phiC_succ_eq_pinAtom_PF
#print axioms IASExamples.InfiniteChain.phiC_succ_eq_pinAtom_PM
#print axioms IASExamples.InfiniteChain.isLUB_sm_PF
#print axioms IASExamples.InfiniteChain.phiInf_lower
#print axioms IASExamples.InfiniteChain.upset_classify
#print axioms IASExamples.InfiniteChain.mem_Uc_of_compatible_PF
#print axioms IASExamples.InfiniteChain.Omega_PF_subset
#print axioms IASExamples.InfiniteChain.phiInf_mem_Omega_PF
#print axioms IASExamples.InfiniteChain.phiC_mem_Omega_PF
#print axioms IASExamples.InfiniteChain.Omega_PF
#print axioms IASExamples.InfiniteChain.not_reducible_of_mem_Omega_PF
#print axioms IASExamples.InfiniteChain.NR_PF_eq_Omega
#print axioms IASExamples.InfiniteChain.A4_subset_Omega_PF
#print axioms IASExamples.InfiniteChain.A4_atomizes_PF
#print axioms IASExamples.InfiniteChain.insert_phiInf_atomizes_PF
#print axioms IASExamples.InfiniteChain.phiInf_not_mem_A4
#print axioms IASExamples.InfiniteChain.phiInf_not_reducible_A4
#print axioms IASExamples.InfiniteChain.phiInf_mem_WRM
#print axioms IASExamples.InfiniteChain.phiInf_mem_NRM
#print axioms IASExamples.InfiniteChain.phiC_succ_unique_discriminator
#print axioms IASExamples.InfiniteChain.phiC_succ_mem_NWRM
#print axioms IASExamples.InfiniteChain.phiC_zero_mem_NWRM
#print axioms IASExamples.InfiniteChain.A4_eq_NWRM
#print axioms IASExamples.InfiniteChain.A4_least
#print axioms IASExamples.InfiniteChain.NR_PF_not_subset_A4
#print axioms IASExamples.InfiniteChain.topDuple
#print axioms IASExamples.InfiniteChain.top_duple_pos_PM
#print axioms IASExamples.InfiniteChain.phiInf_not_mem_Omega_PM
#print axioms IASExamples.InfiniteChain.mem_Uc_of_compatible_PM
#print axioms IASExamples.InfiniteChain.A4_subset_Omega_PM
#print axioms IASExamples.InfiniteChain.Omega_PM_eq
#print axioms IASExamples.InfiniteChain.A4_atomizes_PM
#print axioms IASExamples.InfiniteChain.insert_phiInf_different
#print axioms IASExamples.InfiniteChain.not_atomizes_PM_insert_phiInf

-- IASMathlibCompletelyIrreducible: general lattice theory, on Mathlib only: nothing from this
--   library is imported, and the file follows Mathlib's conventions
#print axioms sInfIrred
#print axioms sInfIrred.ne_top
#print axioms sInfIrred.infIrred
#print axioms sInfIrred_iff_lt_sInf_Ioi
#print axioms IsCompactElement.exists_sInfIrred_of_not_le
#print axioms sInf_sInfIrred_ge_eq
#print axioms exists_sInfIrred_decomposition

-- IASMathlibFinitaryClosure: general lattice theory, on Mathlib only: nothing from this library is
--   imported, and the file follows Mathlib's conventions
#print axioms ClosureOperator.IsFinitary
#print axioms ClosureOperator.directedOn_coe_image
#print axioms ClosureOperator.IsFinitary.isClosed_sSup_coe_image
#print axioms ClosureOperator.IsFinitary.isCompactElement_toCloseds
#print axioms ClosureOperator.instCompleteLatticeCloseds
#print axioms ClosureOperator.coe_sInf_closeds
#print axioms ClosureOperator.IsFinitary.coe_sSup_closeds
#print axioms ClosureOperator.sSup_toCloseds_compact_le_eq
#print axioms ClosureOperator.IsFinitary.isCompactlyGenerated_closeds
#print axioms ClosureOperator.isFinitary_of_forall_finite
#print axioms Set.isCompactElement_singleton
#print axioms Set.isCompactlyGenerated

-- IASBirkhoffFrinkAtoms: atoms and closed sets of constants (paper §4, Remark 4.32)
#print axioms rem_4_32_discriminates_iff
#print axioms rem_4_32_join
#print axioms Atom.compl_Uc_eq_sInter_of_Uc_eq_biUnion
#print axioms Presentation.isClosedC_univ
#print axioms Presentation.isClosedC_sInter
#print axioms Presentation.exists_atom_of_isClosedC
#print axioms Presentation.isClosedC_ne_univ_iff
#print axioms Presentation.rem_4_32_existsUnique
#print axioms Presentation.IsCMIClosedC
#print axioms Presentation.rem_4_32_nr_iff
#print axioms Presentation.rem_4_32_prop_4_29

-- IASBirkhoffFrinkLattice: Thm 4.31 from the theorem of Birkhoff and Frink (paper §4, Remark 4.32)
#print axioms Presentation.closureC
#print axioms Presentation.closureC_isClosed_iff
#print axioms Presentation.closureC_isFinitary
#print axioms Presentation.closureC_isCompactlyGenerated
#print axioms Presentation.coe_sInf_closureC
#print axioms Presentation.sInfIrred_closeds_iff
#print axioms Presentation.rem_4_32_birkhoffFrink
#print axioms Presentation.rem_4_32_thm_4_31_birkhoffFrink

/-! ## Part 2: the sweep over every constant of the library -/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut used : List Name := []
  let mut bad : List (Name × List Name) := []
  for n in env.constants.fold (fun acc n _ => n :: acc) ([] : List Name) do
    if let some idx := env.getModuleIdxFor? n then
      if (mods[idx.toNat]!).getRoot == `InfiniteAtomizedSemilattices then
        count := count + 1
        let axs ← collectAxioms n
        for a in axs do
          if !used.contains a then used := a :: used
        let extra := axs.toList.filter fun a => !allowed.contains a
        if !extra.isEmpty then bad := (n, extra) :: bad
  let usedSorted := (used.map toString).mergeSort
  if bad.isEmpty then
    IO.println s!"Sweep: {count} constants of the library; axioms used: {usedSorted}. OK"
  else
    throwError "Sweep FAILED: {bad}"
