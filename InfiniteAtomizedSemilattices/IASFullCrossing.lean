/-
Copyright (c) 2026 Algebraic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Ricciardo
-/
/-
IASFullCrossing.lean — the full crossing of one duple, and of a finite list of duples
(paper §3).

Formalizes Def 3.10 (`definition:full_crossing`), Prop 3.11 (`proposition:logical_cosequences`),
Def 3.12 (`definition:freest_over_duples`), Thm 3.13 (`theorem:full_crossing_freest`),
Cor 3.14 (`corollary:cardinal_atomization_crossing`), Cor 3.15 (`corollary:commutativity`) and
Def 3.16 (`definition:full_crossing_finite`), and the prose after Def 3.10 and after Thm 3.13.

Design choices:
* Full crossing is an operation on a set of atoms `A`, over a fixed set of terms `T`
  (carrier-free): the semilattice is the one of `A`, and its theory is `posTh T A`. Elements
  are sets of constants, so the paper's `s_R ⊙ r_L` is the union `s.2 ∪ r.1`; Prop 3.11 and
  Thm 3.13 are stated in these terms.
* `H ▽ B` for sets of atoms is `joinSet H B`, the image of `⊔` on `H × B`.
* "The freest semilattice that models `R⁺`" (Def 3.12) is the predicate `IsFreest T R A`:
  `R ⊆ posTh T A`, and `posTh T A` is contained in the positive theory of every other model
  of `R⁺` (Prop 3.6).
* Thm 3.13 is a statement about theories; that the crossing satisfies (AS6) is the separate
  `fullCross_spawns`. Cor 3.14 bounds the cardinality of `fullCross A r` itself. Cardinal
  arithmetic is used in this file only, for Cor 3.14.
-/
module

public import InfiniteAtomizedSemilattices.IASFreedom
public import InfiniteAtomizedSemilattices.IASAtomJoin
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# IASLean §3 — full crossing (Defs 3.10, 3.12, 3.16, Prop 3.11, Thm 3.13, Cors 3.14, 3.15)

* `joinSet H B` (`H ▽ B`) with `mem_joinSet`.
* `fullCross A r` — **Def 3.10**: `(A ∖ dis A r) ∪ joinSet (dis A r) (La A r.2)`; from the
  prose after Def 3.10: `fullCross_subset_Omega`, `fullCross_spawns` ((AS6)),
  `posTh_subset_fullCross`, `mem_posTh_fullCross` (`□_r M ⊨ r⁺`).
* `prop_3_11` — **Prop 3.11**.
* `IsFreest T R A` — **Def 3.12**; `IsFreest.posTh_eq`, `IsFreest.union_posTh_trans`.
* `thm_3_13` — **Thm 3.13**: `fullCross A r` is the freest model of `Th₀⁺(M) ∪ r⁺`.
* `cor_3_14` — **Cor 3.14**: `|fullCross A r| ≤ |A|` for an infinite `A`.
* `crossList` — **Def 3.16**; `crossList_isFreest`; `cor_3_15` — **Cor 3.15**.
-/

@[expose] public section

universe u v

variable {C : Type u}

/-! ## Def 3.10 — the join set and the full crossing -/

/-- **Def 3.10**: `H ▽ B = {φ ▽ ψ : (φ ∈ H) ∧ (ψ ∈ B)}`. -/
def joinSet (H B : Set (Atom C)) : Set (Atom C) :=
  Set.image2 (· ⊔ ·) H B

theorem mem_joinSet {H B : Set (Atom C)} {χ : Atom C} :
    χ ∈ joinSet H B ↔ ∃ φ ∈ H, ∃ ψ ∈ B, φ ⊔ ψ = χ := by
  constructor
  · rintro ⟨φ, hφ, ψ, hψ, rfl⟩
    exact ⟨φ, hφ, ψ, hψ, rfl⟩
  · rintro ⟨φ, hφ, ψ, hψ, rfl⟩
    exact ⟨φ, hφ, ψ, hψ, rfl⟩

/-- **Def 3.10** · `\label{definition:full_crossing}`: the *full crossing* `□_r M` of the
duple `r` in the semilattice atomized by `A`: "the model with the same terms as `M` and
atomized by `(A ∖ H) ∪ (H ▽ B)`, where `H = dis_M(r)`, `B = L^a_M(r_R)`". Carrier-free; the
set of terms enters only in the theorems. -/
def fullCross (A : Set (Atom C)) (r : Duple C) : Set (Atom C) :=
  (A \ dis A r) ∪ joinSet (dis A r) (La A r.2)

/-!
## Prose after Def 3.10
-/

/-- The atoms of `□_r M` are compatible with `M` (proof of Thm 3.13: "`H ▽ B ⊆ Ω(M)`", by
Cor 3.4). -/
theorem fullCross_subset_Omega (T : TermSet C) (A : Set (Atom C))
    (r : Duple C) : fullCross A r ⊆ Omega T A := by
  rintro χ (hsurv | hjoin)
  · exact subset_Omega T A hsurv.1
  · obtain ⟨φ, hφ, ψ, hψ, rfl⟩ := mem_joinSet.mp hjoin
    exact mem_Omega.mpr
      (cor_3_4_pair (mem_Omega.mp (subset_Omega T A (dis_subset A r hφ)))
        (mem_Omega.mp (subset_Omega T A hψ.1)))

/-- Prose after Def 3.10: `(A ∖ H) ∪ (H ▽ B)` satisfies (AS6) "because `A` also does": an
element has an atom `φ ∈ A` lower than it; "if this atom is removed, an atom of the form
`φ ▽ ψ` is in `□_r M`, with `ψ ∈ L^a_M(r_R) ≠ ∅`", and `φ ▽ ψ` is lower than the element by
Prop 3.3 (2). -/
theorem fullCross_spawns {T : TermSet C} {A : Set (Atom C)} {r : Duple C}
    (hsp : Spawns T A) (hr2 : T.mem r.2) : Spawns T (fullCross A r) := by
  intro X hX
  obtain ⟨φ, hφA, hfire⟩ := hsp X hX
  by_cases hd : φ ∈ dis A r
  · obtain ⟨ψ, hψ⟩ := (spawns_iff_La_nonempty T A).mp hsp r.2 hr2
    refine ⟨φ ⊔ ψ, Or.inr (mem_joinSet.mpr ⟨φ, hd, ψ, hψ, rfl⟩), ?_⟩
    exact (Atom.loSet_join φ ψ X).mpr (Or.inl hfire)
  · exact ⟨φ, Or.inl ⟨hφA, hd⟩, hfire⟩

/-- Proof of Thm 3.13: "`□_r M ⊨ Th₀⁺(M)`". -/
theorem posTh_subset_fullCross (T : TermSet C) (A : Set (Atom C))
    (r : Duple C) : posTh T A ⊆ posTh T (fullCross A r) := by
  have h := posTh_anti (fullCross_subset_Omega T A r) T
  rwa [posTh_Omega] at h

/-- Prose after Def 3.10: "none of the atoms in `H ▽ B` discriminate `r`. Since every
atom in `dis_M(r)` has been removed, `□_r M ⊨ r⁺`". -/
theorem mem_posTh_fullCross {T : TermSet C} {A : Set (Atom C)} {r : Duple C}
    (hr : IsDupleOf T r) : r ∈ posTh T (fullCross A r) := by
  refine ⟨hr, fun χ hχ hL => ?_⟩
  rcases hχ with hsurv | hjoin
  · by_contra hR
    exact hsurv.2 (mem_dis.mpr ⟨hsurv.1, hL, hR⟩)
  · obtain ⟨φ, _, ψ, hψ, rfl⟩ := mem_joinSet.mp hjoin
    exact (Atom.loSet_join φ ψ r.2).mpr (Or.inr hψ.2)

/-! ## Prop 3.11 — logical consequences of full crossing -/

/-- **Prop 3.11** · `\label{proposition:logical_cosequences}`, carrier-free: "If
`M ⊨ s⁻` and `□_r M ⊨ s⁺`, then `M ⊨ ((s_L ≤ s_R ⊙ r_L) ∧ (r_R ≤ s_R))`": `(s.1, s.2 ∪ r.1)`
and `(r.2, s.2)` are in `posTh T A`.

As in the paper: `dis_M(s) ⊆ dis_M(r)`, so every atom discriminating `s` is lower than `r_L`;
and for `φ ∈ dis_M(s)` and `ψ ∈ B = L^a_M(r_R)`, the atom `φ ▽ ψ` is in `□_r M` and lower than
`s_L`, hence lower than `s_R`, so `ψ < s_R` by Prop 3.3 (4). -/
theorem prop_3_11 {T : TermSet C} {A : Set (Atom C)} {r s : Duple C}
    (hr : IsDupleOf T r) (hs : IsDupleOf T s) (hneg : s ∈ negTh T A)
    (hpos : s ∈ posTh T (fullCross A r)) :
    (s.1, s.2 ∪ r.1) ∈ posTh T A ∧ (r.2, s.2) ∈ posTh T A := by
  -- (i) dis A s ⊆ dis A r
  have hdis : dis A s ⊆ dis A r := by
    intro φ hφ
    by_contra hnr
    -- φ survives the crossing and still discriminates s → contradicts hpos
    have hsurv : φ ∈ fullCross A r := Or.inl ⟨(dis_subset A s) hφ, hnr⟩
    obtain ⟨_, h1, h2⟩ := mem_dis.mp hφ
    exact h2 (hpos.2 φ hsurv h1)
  refine ⟨⟨⟨hs.1, T.union_mem hs.2 hr.1⟩, ?_⟩, ⟨hr.2, hs.2⟩, ?_⟩
  · -- first conclusion: atOrder A s.1 (s.2 ∪ r.1)
    intro φ hφA hfire1
    by_cases hR : φ.loSet s.2
    · exact (Atom.loSet_union φ s.2 r.1).mpr (Or.inl hR)
    · -- φ discriminates s, so φ ∈ dis A s ⊆ dis A r, so φ fires r.1
      have hφs : φ ∈ dis A s := mem_dis.mpr ⟨hφA, hfire1, hR⟩
      obtain ⟨_, hr1, _⟩ := mem_dis.mp (hdis hφs)
      exact (Atom.loSet_union φ s.2 r.1).mpr (Or.inr hr1)
  · -- second conclusion: atOrder A r.2 s.2
    -- pick a discriminator φ of s (nonempty since s ∈ negTh)
    have hSne : (dis A s).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro hE
      exact hneg.2 (dis_eq_empty_iff.mp hE)
    obtain ⟨φ, hφdisS⟩ := hSne
    obtain ⟨hφA, hφ1, hφ2⟩ := mem_dis.mp hφdisS
    have hφdisR : φ ∈ dis A r := hdis hφdisS
    intro ψ hψA hψr2
    -- φ ▽ ψ ∈ fullCross, fires s.1, hence fires s.2
    have hψLa : ψ ∈ La A r.2 := ⟨hψA, hψr2⟩
    have hmem : φ ⊔ ψ ∈ fullCross A r :=
      Or.inr (mem_joinSet.mpr ⟨φ, hφdisR, ψ, hψLa, rfl⟩)
    have hfire1 : (φ ⊔ ψ).loSet s.1 :=
      (Atom.loSet_join φ ψ s.1).mpr (Or.inl hφ1)
    have hfire2 : (φ ⊔ ψ).loSet s.2 := hpos.2 (φ ⊔ ψ) hmem hfire1
    rcases (Atom.loSet_join φ ψ s.2).mp hfire2 with hbad | hgood
    · exact absurd hbad hφ2
    · exact hgood

/-! ## Def 3.12 — freest over a set of duples -/

/-- **Def 3.12** · `\label{definition:freest_over_duples}`, as a predicate on an
atomization: `A` atomizes `F_{C;T}(R)`, "the freest semilattice over `C` with terms `T` that
models `R⁺`":
* `R ⊆ posTh T A`;
* for every `B` with `R ⊆ posTh T B`, `posTh T A ⊆ posTh T B` (by Prop 3.6, the semilattice
  of `A` is freer or as free as the one of `B`).
It is stated through positive theories, so it does not depend on the atomization. Existence
and uniqueness are Cor 3.21 (1) (IASCrossingSets). -/
structure IsFreest (T : TermSet C) (R : Set (Duple C)) (A : Set (Atom C)) :
    Prop where
  models : R ⊆ posTh T A
  freest : ∀ ⦃B : Set (Atom C)⦄, R ⊆ posTh T B → posTh T A ⊆ posTh T B

/-- Two freest models of the same `R` have the same positive theory. -/
theorem IsFreest.posTh_eq {T : TermSet C} {R : Set (Duple C)}
    {A B : Set (Atom C)} (hA : IsFreest T R A) (hB : IsFreest T R B) :
    posTh T A = posTh T B :=
  Set.Subset.antisymm (hA.freest hB.models) (hB.freest hA.models)

/-- The step of the proof of Cor 3.15: "a semilattice with terms `T` models
`Th₀⁺(F_{C;T}(X))` if and only if it models `X`", so if `A` is freest for `X` and `A′` is
freest for `Y ∪ Th₀⁺(A)`, then `A′` is freest for `Y ∪ X`. -/
theorem IsFreest.union_posTh_trans {T : TermSet C} {X Y : Set (Duple C)}
    {A A' : Set (Atom C)} (hA : IsFreest T X A)
    (hA' : IsFreest T (Y ∪ posTh T A) A') :
    IsFreest T (Y ∪ X) A' := by
  refine ⟨?_, ?_⟩
  · -- Y ∪ X ⊆ posTh T A'
    rintro d (hY | hX)
    · exact hA'.models (Or.inl hY)
    · exact hA'.models (Or.inr (hA.models hX))
  · -- freeness
    intro B hB
    -- from Y ∪ X ⊆ posTh T B: Y ⊆ posTh T B and X ⊆ posTh T B
    have hYB : Y ⊆ posTh T B := fun d hd => hB (Or.inl hd)
    have hXB : X ⊆ posTh T B := fun d hd => hB (Or.inr hd)
    -- A freest for X ⟹ posTh T A ⊆ posTh T B, so Y ∪ posTh T A ⊆ posTh T B
    have hPA : posTh T A ⊆ posTh T B := hA.freest hXB
    exact hA'.freest (fun d hd => hd.elim (fun h => hYB h) (fun h => hPA h))

/-!
## Thm 3.13 — full crossing gives the freest model
-/

/-- **Thm 3.13** · `\label{theorem:full_crossing_freest}`: "the full crossing of `r` in
`M` is the freest model of `Th₀⁺(M) ∪ r⁺` with terms `T`":
`IsFreest T (insert r (posTh T A)) (fullCross A r)`.

As in the paper: `□_r M ⊨ r⁺` and `□_r M ⊨ Th₀⁺(M)`; and for `N ⊨ Th₀⁺(M) ∪ r⁺` and a duple
`s` negative in `M` and positive in `□_r M`, Prop 3.11 gives, in `N`,
`s_L ≤ s_R ⊙ r_L ≤ s_R ⊙ r_R = s_R`. "No assumption is made on the duple `r`". -/
theorem thm_3_13 {T : TermSet C} {A : Set (Atom C)} {r : Duple C}
    (hr : IsDupleOf T r) :
    IsFreest T (insert r (posTh T A)) (fullCross A r) := by
  refine ⟨?_, ?_⟩
  · -- insert r (posTh T A) ⊆ posTh T (fullCross A r)
    rw [Set.insert_subset_iff]
    exact ⟨mem_posTh_fullCross hr, posTh_subset_fullCross T A r⟩
  · -- freeness
    intro B hB s hs
    -- r ∈ posTh T B and posTh T A ⊆ posTh T B, from hB
    have hrB : r ∈ posTh T B := hB (Set.mem_insert r _)
    have hAB : posTh T A ⊆ posTh T B :=
      fun d hd => hB (Set.mem_insert_of_mem r hd)
    -- s is a duple of T (it is positive in the crossing)
    have hsD : IsDupleOf T s := hs.1
    -- case split via the partition
    by_cases hsA : atOrder A s.1 s.2
    · exact hAB ⟨hsD, hsA⟩
    · -- s ∈ negTh T A; apply Prop 3.11
      have hsneg : s ∈ negTh T A := ⟨hsD, hsA⟩
      obtain ⟨hc1, hc2⟩ := prop_3_11 hr hsD hsneg hs
      -- hc1 : (s.1, s.2 ∪ r.1) ∈ posTh T A ⊆ posTh T B
      -- hc2 : (r.2, s.2)      ∈ posTh T A ⊆ posTh T B
      have hc1B : atOrder B s.1 (s.2 ∪ r.1) := (hAB hc1).2
      have hc2B : atOrder B r.2 s.2 := (hAB hc2).2
      -- chain in posTh T B (atOrder level):
      -- s.1 ≤ s.2 ∪ r.1 ≤ s.2 ∪ r.2 ≤ s.2
      -- step 2: s.2 ∪ r.1 ≤ s.2 ∪ r.2, from r.1 ≤ r.2 in B (r ∈ posTh T B)
      have hr12B : atOrder B r.1 r.2 := hrB.2
      have step2 : atOrder B (s.2 ∪ r.1) (s.2 ∪ r.2) := by
        rw [atOrder_union_left_iff]
        exact ⟨atOrder_union_left B s.2 r.2,
          atOrder_trans hr12B (atOrder_union_right B s.2 r.2)⟩
      -- step 3: s.2 ∪ r.2 ≤ s.2, from r.2 ≤ s.2 in B
      have step3 : atOrder B (s.2 ∪ r.2) s.2 := by
        rw [atOrder_union_left_iff]
        exact ⟨atOrder_refl B s.2, hc2B⟩
      -- assemble
      have : atOrder B s.1 s.2 :=
        atOrder_trans hc1B (atOrder_trans step2 step3)
      exact ⟨hsD, this⟩

/-! ## Prose after Thm 3.13 -/

/-- Prose after Thm 3.13: "if `M ⊨ r⁺`, then `H = ∅` and `□_r M = M`". -/
theorem fullCross_of_mem_posTh {T : TermSet C} {A : Set (Atom C)} {r : Duple C}
    (hpos : r ∈ posTh T A) : fullCross A r = A := by
  have hH : dis A r = ∅ := dis_eq_empty_iff.mpr hpos.2
  unfold fullCross joinSet
  rw [hH, Set.sdiff_empty, Set.image2_empty_left, Set.union_empty]

/-!
## Cor 3.14 — the cardinality of the atomization of the crossing
-/

/-- **Cor 3.14** · `\label{corollary:cardinal_atomization_crossing}`: if `|A| = κ` is
infinite, "`F_{C;T}(Th₀⁺(M) ∪ {r})` admits an atomization of cardinality at most `κ`". By
Thm 3.13 it is `□_r M`, atomized by `fullCross A r`, and `|H ▽ B| ≤ |H||B| ≤ κ·κ = κ`,
`|A ∖ dis_M(r)| + |H ▽ B| ≤ κ + κ = κ`. -/
theorem cor_3_14 {A : Set (Atom C)} (r : Duple C)
    (hκ : Cardinal.aleph0 ≤ Cardinal.mk A) :
    Cardinal.mk (fullCross A r) ≤ Cardinal.mk A := by
  have hself : Cardinal.mk A * Cardinal.mk A = Cardinal.mk A :=
    Cardinal.mul_eq_self hκ
  -- join set: at most #H · #B ≤ #A · #A = #A
  have hjoin : Cardinal.mk (joinSet (dis A r) (La A r.2)) ≤ Cardinal.mk A := by
    have h1 : Cardinal.mk (joinSet (dis A r) (La A r.2))
        ≤ Cardinal.mk (dis A r) * Cardinal.mk (La A r.2) :=
      Cardinal.mk_image2_le
    have hH : Cardinal.mk (dis A r) ≤ Cardinal.mk A :=
      Cardinal.mk_le_mk_of_subset (dis_subset A r)
    have hB : Cardinal.mk (La A r.2) ≤ Cardinal.mk A :=
      Cardinal.mk_le_mk_of_subset (La_subset A r.2)
    calc Cardinal.mk (joinSet (dis A r) (La A r.2))
        ≤ Cardinal.mk (dis A r) * Cardinal.mk (La A r.2) := h1
      _ ≤ Cardinal.mk A * Cardinal.mk A := mul_le_mul' hH hB
      _ = Cardinal.mk A := hself
  -- survivors: at most #A
  have hsurv : Cardinal.mk ((A \ dis A r : Set (Atom C))) ≤ Cardinal.mk A :=
    Cardinal.mk_le_mk_of_subset Set.sdiff_subset
  -- union bound + add_eq_self
  calc Cardinal.mk (fullCross A r)
      ≤ Cardinal.mk ((A \ dis A r : Set (Atom C)))
          + Cardinal.mk (joinSet (dis A r) (La A r.2)) := Cardinal.mk_union_le _ _
    _ ≤ Cardinal.mk A + Cardinal.mk A := add_le_add hsurv hjoin
    _ = Cardinal.mk A := Cardinal.add_eq_self hκ

/-!
## Def 3.16 and Cor 3.15 — crossing a finite list of duples
-/

/-- **Def 3.16** · `\label{definition:full_crossing_finite}`:
`□_R M = □_{r_n} … □_{r_2} □_{r_1} M` for a finite list `R = [r₁, …, r_n]` of duples. -/
def crossList (A : Set (Atom C)) (R : List (Duple C)) : Set (Atom C) :=
  R.foldl fullCross A

@[simp] theorem crossList_nil (A : Set (Atom C)) : crossList A [] = A := rfl

@[simp] theorem crossList_cons (A : Set (Atom C)) (r : Duple C)
    (R : List (Duple C)) :
    crossList A (r :: R) = crossList (fullCross A r) R := rfl

/-- Proof of Cor 3.15: `□_{r_n} … □_{r_1} M = F_{C;T}(Th₀⁺(M) ∪ R)`, by induction on the
list (`thm_3_13`, `IsFreest.union_posTh_trans`). -/
theorem crossList_isFreest {T : TermSet C} {A : Set (Atom C)}
    {R : List (Duple C)} (hR : ∀ r ∈ R, IsDupleOf T r) :
    IsFreest T ({d | d ∈ R} ∪ posTh T A) (crossList A R) := by
  induction R generalizing A with
  | nil =>
    -- {d | d ∈ []} = ∅, so the theory is posTh T A, freest by A itself
    refine ⟨?_, ?_⟩
    · intro d hd
      rcases hd with hmem | hPA
      · exact absurd hmem (by simp)
      · simpa using hPA
    · intro B hB d hd
      exact hB (Or.inr hd)
  | cons r R ih =>
    have hr : IsDupleOf T r := hR r (List.mem_cons.mpr (Or.inl rfl))
    have hRtail : ∀ d ∈ R, IsDupleOf T d := fun d hd =>
      hR d (List.mem_cons.mpr (Or.inr hd))
    -- crossList A (r :: R) = crossList (fullCross A r) R
    rw [crossList_cons]
    -- inner: freest for {d | d ∈ R} ∪ posTh T (fullCross A r)
    have hinner := ih (A := fullCross A r) hRtail
    -- outer step: fullCross A r is freest for insert r (posTh T A)
    have houter : IsFreest T (insert r (posTh T A)) (fullCross A r) :=
      thm_3_13 hr
    -- combine via union_posTh_trans with X = insert r (posTh T A),
    -- Y = {d | d ∈ R}; note posTh T (fullCross A r) appears in hinner's index
    have hcomb :=
      IsFreest.union_posTh_trans houter hinner
    -- rewrite the index {d | d ∈ R} ∪ insert r (posTh T A)
    --   = {d | d ∈ r :: R} ∪ posTh T A
    have hidx : {d : Duple C | d ∈ R} ∪ insert r (posTh T A)
        = {d : Duple C | d ∈ r :: R} ∪ posTh T A := by
      ext d
      constructor
      · rintro (hR' | hins)
        · exact Or.inl (List.mem_cons.mpr (Or.inr hR'))
        · rcases hins with hdr | hPA
          · exact Or.inl (List.mem_cons.mpr (Or.inl hdr))
          · exact Or.inr hPA
      · rintro (hmem | hPA)
        · rcases List.mem_cons.mp hmem with hdr | hR'
          · exact Or.inr (Set.mem_insert_iff.mpr (Or.inl hdr))
          · exact Or.inl hR'
        · exact Or.inr (Set.mem_insert_of_mem r hPA)
    rwa [hidx] at hcomb

/-- **Cor 3.15** · `\label{corollary:commutativity}`: "The full crossing operation over
a finite set of duples is commutative. More concretely, although the resulting atomizations
may be different, the resulting semilattice is independent of the order of crossings": two
lists with the same set of duples give the same positive theory. -/
theorem cor_3_15 {T : TermSet C} {A : Set (Atom C)} {R R' : List (Duple C)}
    (hR : ∀ r ∈ R, IsDupleOf T r) (hR' : ∀ r ∈ R', IsDupleOf T r)
    (hmem : {d : Duple C | d ∈ R} = {d : Duple C | d ∈ R'}) :
    posTh T (crossList A R) = posTh T (crossList A R') := by
  have hF := crossList_isFreest (A := A) hR
  have hF' := crossList_isFreest (A := A) hR'
  rw [hmem] at hF
  exact hF.posTh_eq hF'
