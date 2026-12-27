/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASFreedom.lean — relative freedom, discriminants and theories (paper §3).

Formalizes Def 3.5 (`definition:freer_or_as_free`: freer or as free, through surjective
interpretation-preserving homomorphisms), Prop 3.6 (`proposition:characterization_of_freedom`),
Def 3.7 (the discriminant), Def 3.8 (the theories; no new definition, see below), Prop 3.9
(`M + N`), and the prose after Def 3.5 (`F_{C;T}(∅)` is freer or as free as any `M` with
terms `T`).

Design choices:
* `FreerHom` extends `InterpHom` (Def 2.8, IASInterpHom) with surjectivity. Like `InterpHom`,
  it requires `f (ν_M t) = ν_N t` on every set of constants that is a term of both sets of
  terms, so it can be stated without `T = T′`; that it preserves the constants is derived.
* An equality of sets of terms is a hypothesis `hT : P.T = Q.T`, used through
  `Free.transport`, which keeps the set of constants of a term unchanged.

Choice: `FreerHom.ofSubsetFun`, the construction in the proof of Prop 3.6, chooses for each
element of `M` a term representing it (`Exists.choose`): the paper's "map `f : M → N` sending
the element of `M` represented by a term `t ∈ T` to the element of `N` represented by the
same term".
-/
module

public import InfiniteAtomizedSemilattices.IASAxiomLemmas
public import InfiniteAtomizedSemilattices.IASInterpHom

/-!
# IASLean §3 — relative freedom, discriminants, theories (Defs 3.5 – 3.8, Props 3.6, 3.9)

* `Free.transport` — a term along `hT : T = T′`.
* `FreerHom P Q` — **Def 3.5**: a surjective, interpretation-preserving homomorphism
  (`extends InterpHom`, Def 2.8). `map_const`: it preserves the constants (prose after
  Def 2.8). `FreerOrAsFree P Q := Nonempty (FreerHom P Q)`.
* `FreerHom.nu`, `freerOrAsFree_Pfree` — `ν_{M;T}` is a surjective homomorphism from
  `F_{C;T}(∅)` onto `M` (prose after Def 2.6), so `F_{C;T}(∅)` is freer or as free as any
  semilattice over `C` with terms `T` (prose after Def 3.5).
* `FreerHom.ext_of_map_nu` (two such homomorphisms coincide), `FreerHom.id`, `FreerHom.comp`,
  `FreerHom.ofPosThSubset` (the construction in the proof of Prop 3.6), `iso_of_posTh_eq`,
  `interpIso_of_posTh_eq` (equal positive theories give an interpretation-preserving
  isomorphism), `FreerHom.eq_iff_pair_mem_posTh`.
* `prop_3_6` — **Prop 3.6**; `freerOrAsFree_iff_posTh_subset`, the form with positive
  theories.
* `dis`, `disSet` — **Def 3.7**, with `mem_dis`, `mem_dis_iff_discriminates`,
  `dis_eq_empty_iff`, `dis_eq_empty_iff_mem_posTh` (prose after Def 3.7) and
  `Atomizes.dis_nu` (for a presented semilattice).
* **Def 3.8** needs no new definition: `Th₀⁺(M)` and `Th₀⁻(M)` are `P.posTh`, `P.negTh`
  (IASPresentation) and `posTh T A`, `negTh T A` (IASTheories).
* `prop_3_9_1`, `prop_3_9_2` — **Prop 3.9**: the theories of `M + N`, the semilattice
  atomized by `A ∪ B` (prose before Prop 3.9).
-/

@[expose] public section

universe u v w x

variable {C : Type u} {M : Type v} [SemilatticeSup M] {N : Type w} [SemilatticeSup N]

/-!
## Terms along an equality of sets of terms
-/

namespace Free

variable {T T' T'' : TermSet C}

/-- A term along an equality of sets of terms; its set of constants is unchanged. -/
def transport (hT : T = T') (t : Free T) : Free T' :=
  ⟨t.1, hT ▸ t.2⟩

@[simp] theorem constants_transport (hT : T = T') (t : Free T) :
    (t.transport hT).constants = t.constants := rfl

/-- `transport` on a term given by its set of constants. -/
theorem transport_mk (hT : T = T') (X : Set C) (h1 : T.mem X) (h2 : T'.mem X) :
    Free.transport hT ⟨X, h1⟩ = ⟨X, h2⟩ :=
  Subtype.ext rfl

theorem transport_sup (hT : T = T') (t s : Free T) :
    (t ⊔ s).transport hT = t.transport hT ⊔ s.transport hT :=
  Subtype.ext rfl

theorem transport_const (hT : T = T') (c : C) :
    (const T c).transport hT = const T' c :=
  Subtype.ext rfl

/-- Transporting back and forth gives the term again. -/
theorem transport_transport (hT : T = T') (hT' : T' = T) (t : Free T) :
    (t.transport hT).transport hT' = t :=
  Subtype.ext rfl

end Free

/-!
## Def 3.5 — freer or as free
-/

/-- **Def 3.5** · `\label{definition:freer_or_as_free}`: a witness that `M` is freer or as free
as `N`: "a surjective, interpretation-preserving homomorphism `f : M → N`, Definition 2.8",
that is, an `InterpHom` (IASInterpHom) that is surjective.

* The inherited `map_nu` is `f (ν_M t) = ν_N t` on every set of constants that is a term of
  both sets of terms, so the structure can be stated without `hT : P.T = Q.T`; under `hT` it
  is the condition of Def 2.8 (`map_nu_transport`).
* That `f` preserves the constants is derived (`map_const`; prose after Def 2.8: "taking
  `t = {c}` gives `f(c) = c`"). For infinite terms interpretation-preserving is a stronger
  condition (the chain after Def 2.8, `IASExamples.Chain.π_not_interpPreserving`).
* `surjective` is a field, as in Def 3.5; under `hT` it follows from `f ∘ ν_M = ν_N`. -/
structure FreerHom (P : Presentation C M) (Q : Presentation C N)
    extends InterpHom P Q where
  /-- `f` is surjective -/
  surjective : Function.Surjective toFun

/-- **Def 3.5** · `\label{definition:freer_or_as_free}`: `M` is *freer or as free* as `N`. -/
def FreerOrAsFree (P : Presentation C M) (Q : Presentation C N) : Prop :=
  Nonempty (FreerHom P Q)

namespace FreerHom

variable {P : Presentation C M} {Q : Presentation C N}

/-- The condition of Def 2.8 under `hT : P.T = Q.T`: `f (ν_M t) = ν_N t` for every
`t ∈ T`. -/
theorem map_nu_transport (f : FreerHom P Q) (hT : P.T = Q.T) (t : Free P.T) :
    f.toFun (P.nu t) = Q.nu (t.transport hT) :=
  f.map_nu t.1 t.2 (hT ▸ t.2)

/-- Prose after Def 2.8: "taking `t = {c}` gives `f(c) = c` for every `c ∈ C`". -/
theorem map_const (f : FreerHom P Q) (c : C) :
    f.toFun (P.constM c) = Q.constM c :=
  f.map_nu {c} (P.T.singleton_mem c) (Q.T.singleton_mem c)

/-- A homomorphism of semilattices preserves the order. -/
theorem mono (f : FreerHom P Q) {x y : M} (h : x ≤ y) :
    f.toFun x ≤ f.toFun y := by
  rw [le_iff_join_eq_right] at h ⊢
  rw [← f.map_sup, h]

/-- The identity: `M` is freer or as free as `M`. -/
def id (P : Presentation C M) : FreerHom P P where
  toFun := fun x => x
  map_sup _ _ := rfl
  map_nu _ _ _ := congrArg P.nu (Subtype.ext rfl)
  surjective := Function.surjective_id

/-- Composition of surjective interpretation-preserving homomorphisms. `hT` makes a term
of `P.T` a term of `Q.T`, through which the composite is read. -/
def comp {O : Type x} [SemilatticeSup O] {R : Presentation C O}
    (g : FreerHom Q R) (f : FreerHom P Q) (hT : P.T = Q.T) : FreerHom P R where
  toFun := fun a => g.toFun (f.toFun a)
  map_sup x y := by
    show g.toFun (f.toFun (x ⊔ y)) = g.toFun (f.toFun x) ⊔ g.toFun (f.toFun y)
    rw [f.map_sup, g.map_sup]
  map_nu X h1 h3 := by
    show g.toFun (f.toFun (P.nu ⟨X, h1⟩)) = R.nu ⟨X, h3⟩
    rw [f.map_nu X h1 (hT ▸ h1), g.map_nu X (hT ▸ h1) h3]
  surjective := g.surjective.comp f.surjective

/-- Two surjective interpretation-preserving homomorphisms `M → N` coincide: both send
`ν_M(t)` to `ν_N(t)`, and `ν_M` is surjective. -/
theorem ext_of_map_nu (hT : P.T = Q.T) (f g : FreerHom P Q) :
    f.toFun = g.toFun := by
  funext a
  obtain ⟨t, rfl⟩ := P.nu_surjective a
  rw [f.map_nu_transport hT t, g.map_nu_transport hT t]

/-- Prose after Def 2.6: "there is always a homomorphism `ν_{M;T} : F_{C;T}(∅) → M`,
which is also surjective"; it preserves the interpretation of terms (`Presentation.nuHom`,
IASInterpHom). -/
def nu (P : Presentation C M) : FreerHom (Pfree P.T) P where
  toFun := P.nu
  map_sup := P.nu_sup
  map_nu _ _ _ := congrArg P.nu (Subtype.ext rfl)
  surjective := P.nu_surjective

end FreerHom

/-- Prose after Def 3.5: "the freest finitely generated semilattice `F_C(∅)` is freer or
as free as any other finitely generated semilattice over `C`"; for every `T`: `F_{C;T}(∅)` is
freer or as free as every semilattice over `C` with terms `T`. -/
theorem freerOrAsFree_Pfree (P : Presentation C M) : FreerOrAsFree (Pfree P.T) P :=
  ⟨FreerHom.nu P⟩

/-!
## The homomorphism of the proof of Prop 3.6
-/

/-- Proof of Prop 3.6: if `Th₀⁺(M) ⊆ Th₀⁺(N)`, then `ν_M(t) ≤ ν_M(s)` implies
`ν_N(t) ≤ ν_N(s)`; in particular "`M ⊨ (t = s)` implies `N ⊨ (t = s)`". -/
theorem nu_transport_le_of_posTh_subset {P : Presentation C M}
    {Q : Presentation C N} (hT : P.T = Q.T) (hsub : P.posTh ⊆ Q.posTh)
    {t s : Free P.T} (h : P.nu t ≤ P.nu s) :
    Q.nu (t.transport hT) ≤ Q.nu (s.transport hT) := by
  have hp : ((t : Set C), (s : Set C)) ∈ P.posTh := (P.pair_mem_posTh t s).mpr h
  obtain ⟨h1, h2, hle⟩ := hsub hp
  have e1 : (⟨((t : Set C), (s : Set C)).1, h1⟩ : Free Q.T) = t.transport hT :=
    Subtype.ext rfl
  have e2 : (⟨((t : Set C), (s : Set C)).2, h2⟩ : Free Q.T) = s.transport hT :=
    Subtype.ext rfl
  rw [e1, e2] at hle
  exact hle

theorem nu_transport_eq_of_posTh_subset {P : Presentation C M}
    {Q : Presentation C N} (hT : P.T = Q.T) (hsub : P.posTh ⊆ Q.posTh)
    {t s : Free P.T} (h : P.nu t = P.nu s) :
    Q.nu (t.transport hT) = Q.nu (s.transport hT) :=
  le_antisymm (nu_transport_le_of_posTh_subset hT hsub h.le)
    (nu_transport_le_of_posTh_subset hT hsub h.ge)

namespace FreerHom

variable {P : Presentation C M} {Q : Presentation C N}

/-- Proof of Prop 3.6: "the map `f : M → N` sending the element of `M` represented by a
term `t ∈ T` to the element of `N` represented by the same term `t`", through a chosen term
for each element (`Exists.choose`, the only choice in this file). -/
noncomputable def ofSubsetFun (hT : P.T = Q.T) : M → N :=
  fun x => Q.nu ((P.nu_surjective x).choose.transport hT)

/-- `f(ν_M(t)) = ν_N(t)`: "this map is well defined, since `M ⊨ (t = s)` implies
`N ⊨ (t = s)` by hypothesis". -/
theorem ofSubsetFun_nu (hT : P.T = Q.T) (hsub : P.posTh ⊆ Q.posTh)
    (t : Free P.T) :
    ofSubsetFun (Q := Q) hT (P.nu t) = Q.nu (t.transport hT) :=
  nu_transport_eq_of_posTh_subset hT hsub
    (P.nu_surjective (P.nu t)).choose_spec

/-- Proof of Prop 3.6, right to left: if `Th₀⁺(M) ⊆ Th₀⁺(N)`, the map
`f(ν_M(t)) = ν_N(t)` is a surjective, interpretation-preserving homomorphism `M → N`. -/
noncomputable def ofPosThSubset (hT : P.T = Q.T) (hsub : P.posTh ⊆ Q.posTh) :
    FreerHom P Q where
  toFun := ofSubsetFun hT
  map_sup x y := by
    obtain ⟨t, rfl⟩ := P.nu_surjective x
    obtain ⟨s, rfl⟩ := P.nu_surjective y
    rw [← P.nu_sup, ofSubsetFun_nu hT hsub, ofSubsetFun_nu hT hsub,
      ofSubsetFun_nu hT hsub, Free.transport_sup, Q.nu_sup]
  map_nu X h1 h2 :=
    (ofSubsetFun_nu hT hsub ⟨X, h1⟩).trans
      (congrArg Q.nu (Free.transport_mk hT X h1 h2))
  surjective := by
    intro y
    obtain ⟨s, rfl⟩ := Q.nu_surjective y
    refine ⟨P.nu (s.transport hT.symm), ?_⟩
    rw [ofSubsetFun_nu hT hsub]
    exact congrArg Q.nu (Free.transport_transport hT.symm hT s)

@[simp] theorem ofPosThSubset_toFun (hT : P.T = Q.T)
    (hsub : P.posTh ⊆ Q.posTh) :
    (ofPosThSubset hT hsub).toFun = ofSubsetFun hT := rfl

end FreerHom

/-!
## Prop 3.6
-/

/-- Prop 3.6 with positive theories (in its proof: "this is equivalent to
`M ⊨ r⁺ ⇒ N ⊨ r⁺`"): `M` is freer or as free as `N` if and only if `Th₀⁺(M) ⊆ Th₀⁺(N)`. -/
theorem freerOrAsFree_iff_posTh_subset {P : Presentation C M}
    {Q : Presentation C N} (hT : P.T = Q.T) :
    FreerOrAsFree P Q ↔ P.posTh ⊆ Q.posTh := by
  constructor
  · rintro ⟨f⟩ r hr
    obtain ⟨h1, h2, hle⟩ := hr
    refine ⟨hT ▸ h1, hT ▸ h2, ?_⟩
    rw [← f.map_nu r.1 h1 (hT ▸ h1), ← f.map_nu r.2 h2 (hT ▸ h2)]
    exact f.mono hle
  · intro hsub
    exact ⟨FreerHom.ofPosThSubset hT hsub⟩

/-- **Prop 3.6** · `\label{proposition:characterization_of_freedom}`: "Let `M` and `N`
be two semilattices over `C` with equal sets of terms `T`. Then, `M` is freer or as free as
`N` if and only if for every duple `r` of `M`, `N ⊨ r⁻ ⇒ M ⊨ r⁻`." -/
theorem prop_3_6 {P : Presentation C M} {Q : Presentation C N}
    (hT : P.T = Q.T) :
    FreerOrAsFree P Q ↔
      ∀ r : Duple C, IsDupleOf P.T r → r ∈ Q.negTh → r ∈ P.negTh := by
  rw [freerOrAsFree_iff_posTh_subset hT]
  constructor
  · intro hsub r hr hneg
    exact ⟨hr, fun hp => hneg.2 (hsub hp)⟩
  · intro hcon r hr
    have hd : IsDupleOf P.T r := P.isDupleOf_of_mem_posTh hr
    by_contra hq
    have hneg : r ∈ Q.negTh := ⟨⟨hT ▸ hd.1, hT ▸ hd.2⟩, hq⟩
    exact (hcon r hd hneg).2 hr

/-!
## Equal theories: kernels and isomorphisms
-/

namespace FreerHom

variable {P : Presentation C M} {Q : Presentation C N}

/-- The kernel of a surjective interpretation-preserving homomorphism is determined by
the positive theory of its codomain: `f (ν_M t) = f (ν_M s)` if and only if `(t, s)` and
`(s, t)` are positive in `N`. Used for `ker h_R` (Thm 3.26). -/
theorem eq_iff_pair_mem_posTh (f : FreerHom P Q) (hT : P.T = Q.T)
    (t s : Free P.T) :
    f.toFun (P.nu t) = f.toFun (P.nu s) ↔
      ((t : Set C), (s : Set C)) ∈ Q.posTh ∧
        ((s : Set C), (t : Set C)) ∈ Q.posTh := by
  rw [f.map_nu_transport hT t, f.map_nu_transport hT s, le_antisymm_iff]
  constructor
  · rintro ⟨hle, hge⟩
    exact ⟨(Q.pair_mem_posTh (t.transport hT) (s.transport hT)).mpr hle,
      (Q.pair_mem_posTh (s.transport hT) (t.transport hT)).mpr hge⟩
  · rintro ⟨hts, hst⟩
    exact ⟨(Q.pair_mem_posTh (t.transport hT) (s.transport hT)).mp hts,
      (Q.pair_mem_posTh (s.transport hT) (t.transport hT)).mp hst⟩

end FreerHom

/-- Two semilattices over `C` with the same terms and the same positive theory are
isomorphic by an interpretation-preserving isomorphism: the two homomorphisms of Prop 3.6 are
mutually inverse. This is the "unique up to an interpretation-preserving isomorphism" of
Prop 2.21 and Cor 3.21. -/
theorem iso_of_posTh_eq {P : Presentation C M} {Q : Presentation C N}
    (hT : P.T = Q.T) (hpos : P.posTh = Q.posTh) :
    ∃ (f : FreerHom P Q) (g : FreerHom Q P),
      (∀ x, g.toFun (f.toFun x) = x) ∧ ∀ y, f.toFun (g.toFun y) = y := by
  refine ⟨FreerHom.ofPosThSubset hT hpos.subset,
    FreerHom.ofPosThSubset hT.symm hpos.symm.subset, ?_, ?_⟩
  · intro x
    obtain ⟨t, rfl⟩ := P.nu_surjective x
    rw [FreerHom.ofPosThSubset_toFun, FreerHom.ofPosThSubset_toFun,
      FreerHom.ofSubsetFun_nu hT hpos.subset,
      FreerHom.ofSubsetFun_nu hT.symm hpos.symm.subset]
    exact congrArg P.nu (Free.transport_transport hT hT.symm t)
  · intro y
    obtain ⟨s, rfl⟩ := Q.nu_surjective y
    rw [FreerHom.ofPosThSubset_toFun, FreerHom.ofPosThSubset_toFun,
      FreerHom.ofSubsetFun_nu hT.symm hpos.symm.subset,
      FreerHom.ofSubsetFun_nu hT hpos.subset]
    exact congrArg Q.nu (Free.transport_transport hT.symm hT s)

/-- `iso_of_posTh_eq` as `Presentation.InterpIso` (IASInterpHom). -/
theorem interpIso_of_posTh_eq {P : Presentation C M} {Q : Presentation C N}
    (hT : P.T = Q.T) (hpos : P.posTh = Q.posTh) : Presentation.InterpIso P Q := by
  obtain ⟨f, g, h1, h2⟩ := iso_of_posTh_eq hT hpos
  exact ⟨f.toInterpHom, g.toInterpHom, h1, h2⟩

/-- If `M` is freer or as free as `N` and `N` as `M`, over the same terms, they are
isomorphic by an interpretation-preserving isomorphism (for the uniqueness in Cor 3.21 (1)). -/
theorem interpIso_of_freerOrAsFree_both {P : Presentation C M}
    {Q : Presentation C N} (hT : P.T = Q.T) (hPQ : FreerOrAsFree P Q)
    (hQP : FreerOrAsFree Q P) : Presentation.InterpIso P Q :=
  interpIso_of_posTh_eq hT
    (Set.Subset.antisymm ((freerOrAsFree_iff_posTh_subset hT).mp hPQ)
      ((freerOrAsFree_iff_posTh_subset hT.symm).mp hQP))

/-!
## Def 3.7 — discriminants
-/

/-- **Def 3.7**: the *discriminant* of the duple `r` in the semilattice of the set of atoms
`A`: `dis_M(r) = L^a_M(r_L) ∖ L^a_M(r_R)`, the atoms of `A` discriminating `r`. For a
presented semilattice: `Atomizes.dis_nu`. -/
def dis (A : Set (Atom C)) (r : Duple C) : Set (Atom C) :=
  La A r.1 \ La A r.2

theorem mem_dis {A : Set (Atom C)} {r : Duple C} {φ : Atom C} :
    φ ∈ dis A r ↔ φ ∈ A ∧ φ.loSet r.1 ∧ ¬ φ.loSet r.2 := by
  constructor
  · rintro ⟨⟨hA, h1⟩, h2⟩
    exact ⟨hA, h1, fun hc => h2 ⟨hA, hc⟩⟩
  · rintro ⟨hA, h1, h2⟩
    exact ⟨⟨hA, h1⟩, fun hc => h2 hc.2⟩

theorem dis_subset (A : Set (Atom C)) (r : Duple C) : dis A r ⊆ A :=
  fun _ h => h.1.1

/-- `φ ∈ dis_M(r)` if and only if `φ` is an atom of `A` discriminating `r`. -/
theorem mem_dis_iff_discriminates {A : Set (Atom C)} {r : Duple C}
    {φ : Atom C} :
    φ ∈ dis A r ↔ φ ∈ A ∧ Discriminates φ r := by
  rw [mem_dis]
  exact ⟨fun ⟨hA, h1, h2⟩ => ⟨hA, h1, h2⟩, fun ⟨hA, h1, h2⟩ => ⟨hA, h1, h2⟩⟩

/-- **Def 3.7**: the discriminant of a set of duples, `dis_M(R) = ∪_{r∈R} dis_M(r)`. -/
def disSet (A : Set (Atom C)) (R : Set (Duple C)) : Set (Atom C) :=
  ⋃ r ∈ R, dis A r

theorem mem_disSet {A : Set (Atom C)} {R : Set (Duple C)} {φ : Atom C} :
    φ ∈ disSet A R ↔ ∃ r ∈ R, φ ∈ dis A r := by
  constructor
  · intro h
    obtain ⟨r, hrR, hm⟩ := Set.mem_iUnion₂.mp h
    exact ⟨r, hrR, hm⟩
  · rintro ⟨r, hrR, hm⟩
    exact Set.mem_iUnion₂.mpr ⟨r, hrR, hm⟩

theorem disSet_subset (A : Set (Atom C)) (R : Set (Duple C)) :
    disSet A R ⊆ A := by
  intro φ h
  obtain ⟨r, _, hm⟩ := mem_disSet.mp h
  exact dis_subset A r hm

/-- Prose after Def 3.7: "as a consequence of (AS3), `M ⊨ r⁺` if and only if
`dis_M(r) = ∅`", for the order induced by `A`. -/
theorem dis_eq_empty_iff {A : Set (Atom C)} {r : Duple C} :
    dis A r = ∅ ↔ atOrder A r.1 r.2 := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h φ hA hlo
    by_contra hn
    exact h φ (mem_dis.mpr ⟨hA, hlo, hn⟩)
  · intro h φ hm
    obtain ⟨hA, h1, h2⟩ := mem_dis.mp hm
    exact h2 (h φ hA h1)

/-- Prose after Def 3.7, for a duple of `M`: `dis_M(r) = ∅` if and only if
`r ∈ Th₀⁺(M)`. -/
theorem dis_eq_empty_iff_mem_posTh {T : TermSet C} {A : Set (Atom C)}
    {r : Duple C} (hr : IsDupleOf T r) :
    dis A r = ∅ ↔ r ∈ posTh T A := by
  rw [dis_eq_empty_iff]
  exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩

/-- Def 3.7 for a presented semilattice: `dis_M(t, s) = L^a_M(ν_M(t)) ∖ L^a_M(ν_M(s))`,
with the lower atomic segments `Presentation.La` (IASAxiomLemmas). -/
theorem Atomizes.dis_nu {P : Presentation C M} {A : Set (Atom C)}
    (h : Atomizes P A) (t s : Free P.T) :
    dis A (t.constants, s.constants) = P.La A (P.nu t) \ P.La A (P.nu s) := by
  ext φ
  constructor
  · intro hm
    obtain ⟨hA, h1, h2⟩ := mem_dis.mp hm
    exact ⟨⟨hA, (h.lo_nu hA t).mpr h1⟩, fun hc => h2 ((h.lo_nu hA s).mp hc.2)⟩
  · rintro ⟨⟨hA, h1⟩, h2⟩
    exact mem_dis.mpr
      ⟨hA, (h.lo_nu hA t).mp h1, fun hc => h2 ⟨hA, (h.lo_nu hA s).mpr hc⟩⟩

/-! ## Prop 3.9 — the theories of `M + N` -/

/-- **Prop 3.9**, positive theories: `Th₀⁺(M + N) = Th₀⁺(M) ∩ Th₀⁺(N)`, where `M + N` is
the semilattice "over the same terms and atomized by `A ∪ B`, the semilattice spawned by
`A ∪ B`, Proposition 2.21" (prose before Prop 3.9; `spawned T (A ∪ B)`, IASSpawned).
Carrier-free: `posTh_union_atoms` (IASTheories). -/
theorem prop_3_9_1 (T : TermSet C) (A B : Set (Atom C)) :
    posTh T (A ∪ B) = posTh T A ∩ posTh T B := by
  rw [posTh_union_atoms]

/-- **Prop 3.9**, negative theories: `Th₀⁻(M + N) = Th₀⁻(M) ∪ Th₀⁻(N)`. -/
theorem prop_3_9_2 (T : TermSet C) (A B : Set (Atom C)) :
    negTh T (A ∪ B) = negTh T A ∪ negTh T B := by
  rw [negTh_union_atoms]
