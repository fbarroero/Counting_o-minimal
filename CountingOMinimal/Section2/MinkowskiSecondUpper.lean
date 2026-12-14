/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Portions of this file are adapted from the Tau Ceti library
(https://github.com/TauCetiProject/TauCeti, commit fe8dc1699e1f6211a389ed63ec82ce109065427c,
2026-12-06), released under the Apache License, Version 2.0. The upstream files carry the notice

  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: The Tau Ceti contributors

From `TauCeti/NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean`: `eq_of_mem_smul_image`
(`apply_eq_of_mem_smul_image`), `prod_mul_measure_le_two_pow_mul_covolume`
(`ZLattice.prod_mul_measure_le_two_pow_mul_covolume`) and its real-valued forms
`prod_mul_volumeReal_le_two_pow_mul_covolume` and
`prod_mul_volumeReal_le_two_pow_mul_covolume_lattice`.
These declarations were modified for this repository: they were placed in its namespaces, renamed
where an upstream name is given in parentheses, and edited, to a degree that varies from one
declaration to the next. See NOTICE.

# Minkowski's second theorem, upper bound, in TauCeti's shape

This file states and proves the upper bound of Minkowski's second theorem for an arbitrary convex
symmetric body `K ⊆ Space n = Fin n → ℝ` and an arbitrary full lattice `L`, in the shape in which
TauCeti (`TauCetiProject/TauCeti`, `TauCeti/NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean`,
`ZLattice.prod_mul_measure_le_two_pow_mul_covolume`) states it:

* the data are `ℝ`-linearly independent lattice vectors `a 0, …, a (n-1)` and numbers `g i ≥ 0`
  with the *gap hypothesis* `gauge K v < g j → v ∈ span (a 0, …, a (j-1))`; there is no separate
  slot vector and no monotonicity hypothesis (`g` is replaced by its running maximum inside);
* the conclusion is `(∏ i, g i) • volume K ≤ 2 ^ n • covolume L`, with the volume of `K` itself,
  not of its interior;
* no `Absorbent` and no `Bornology.IsBounded` hypothesis on `K`: absorbency is derived from
  convexity, symmetry and nonempty interior, and boundedness is not needed, because the inequality
  is stated in `ℝ≥0∞`, where it remains true (and non-vacuous) when `volume K = ∞`;
* the two inputs are consumed directly: Davenport's folding argument (`FoldingCore`,
  `CountingOMinimal.Folding.prod_mul_volume_le_one_fin`) and the flag-adapted `ℤ`-basis
  (`AdaptedBasis`, `CountingOMinimal.AdaptedBasis.exists_basis_span_image_eq`).  In particular the
  caller does not have to produce a `ℤ`-basis of `L`: this file builds one from `a`.  The
  determinant bookkeeping of the change of variables is Mathlib's
  `ZLattice.volume_image_eq_volume_div_covolume`.

The real-valued form `prod_mul_volumeReal_le_two_pow_mul_covolume` is derived from the `ℝ≥0∞` form
by `ENNReal.toReal_mono`; it is the form in which §2's targets (`Statement.MinkowskiSharp`,
`lemma_2_2`) consume Minkowski's second theorem.

The intended consumer is the successive-minima corollary: if the `a i` realise the successive
minima of `L` with respect to `K` and satisfy the gap property (the generic `successiveMinGen` of
`Section2/SuccMinGen.lean`, or `Lattice.exists_basis_eucNorm_eq_successiveMin` +
`Lattice.mem_span_image_Iio_of_eucNorm_lt_successiveMin` in the ball case), then
`(∏ i, λ i) • volume K ≤ 2 ^ n • covolume L`.

Compared with `Section2/MinkowskiGeneralBody.lean` (472 lines, deleted in `d1dd7e9` when this file
replaced it), which proved the same numerical statement from the same two inputs, this file drops the hypotheses `Absorbent ℝ K`,
`Bornology.IsBounded K`, `0 < g i`, `Monotone g` and an explicit `ℤ`-basis with its adapted-flag
hypothesis, states the conclusion for `volume K` instead of `volume (interior K)`, and works in
`ℝ≥0∞` so that the unbounded case needs no separate treatment.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section2.FoldingCore
import CountingOMinimal.Section2.AdaptedBasis
import CountingOMinimal.Section2.SuccMinGen

noncomputable section

open MeasureTheory Set Module
open scoped ENNReal Pointwise

namespace CountingOMinimal.MinkowskiSecondUpper

variable {n : ℕ}

/-! ## Two small facts about `ZLattice.covolume` and interiors -/

theorem covolume_nonneg (n : ℕ) (L : Submodule ℤ (Space n)) :
    0 ≤ ZLattice.covolume L :=
  ENNReal.toReal_nonneg

theorem zero_mem_interior {K : Set (Space n)} (hK : Convex ℝ K)
    (hKs : ∀ x ∈ K, -x ∈ K) (hne : (interior K).Nonempty) : (0 : Space n) ∈ interior K := by
  obtain ⟨x, hx⟩ := hne
  have hxK : x ∈ K := interior_subset hx
  -- negation maps `K` to itself, hence also `interior K` to itself
  have hnegK : (Homeomorph.neg (Space n)) '' K = K := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hKs z hz
    · intro hy
      exact ⟨-y, hKs y hy, by simp⟩
  have himg : (Homeomorph.neg (Space n)) '' interior K = interior K := by
    rw [Homeomorph.image_interior, hnegK]
  have hnegx : -x ∈ interior K := by
    rw [← himg]
    exact ⟨x, hx, rfl⟩
  have hcombo := hK.add_smul_sub_mem_interior hxK hnegx
    (show (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 by norm_num)
  have hzero : x + (1 / 2 : ℝ) • (-x - x) = 0 := by module
  rw [hzero] at hcombo
  exact hcombo

/-- A convex symmetric set with a nonempty interior is absorbent. -/
theorem absorbent_of_zero_mem_interior {K : Set (Space n)} (h0 : (0 : Space n) ∈ interior K) :
    Absorbent ℝ K :=
  absorbent_nhds_zero (Filter.mem_of_superset (IsOpen.mem_nhds isOpen_interior h0) interior_subset)

/-! ## From the gauge hypothesis to the coordinate separation -/

/-- **Separation in coordinates.**  Let `L ⊆ E` be a `ℤ`-lattice, `K ⊆ E` convex symmetric and
absorbent, and `φ : E ≃ ℝⁿ` a linear equivalence with `v ∈ L ↔ φ v ∈ ℤⁿ`.  If the `j`-th
coordinate of `φ v` vanishes for every `v ∈ L` with `gauge K v < t`, then two points of
`t • φ '' ((1/2) • interior K)` whose difference is an integer vector have the same `j`-th
coordinate. -/
theorem eq_of_mem_smul_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {K : Set E} (hK : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K)
    (hKabs : Absorbent ℝ K) {n : ℕ} (φ : E ≃ₗ[ℝ] (Fin n → ℝ))
    (hmemL : ∀ v, v ∈ L ↔ ∀ i, φ v i ∈ Set.range ((↑) : ℤ → ℝ)) (j : Fin n) {t : ℝ}
    (ht : 0 < t) (hgap : ∀ v ∈ L, gauge K v < t → φ v j = 0) {x y : Fin n → ℝ}
    (hx : x ∈ t • (φ '' ((1 / 2 : ℝ) • interior K)))
    (hy : y ∈ t • (φ '' ((1 / 2 : ℝ) • interior K)))
    (hxy : ∀ i, ∃ k : ℤ, x i - y i = (k : ℝ)) :
    x j = y j := by
  obtain ⟨z, hzS, hzx⟩ := hx
  obtain ⟨c, hc, hcz⟩ := hzS
  obtain ⟨u, hu, hcu⟩ := hc
  obtain ⟨z', hzS', hzy⟩ := hy
  obtain ⟨c', hc', hcz'⟩ := hzS'
  obtain ⟨u', hu', hcu'⟩ := hc'
  have hx' : x = t • φ ((1 / 2 : ℝ) • u) := by rw [← hzx, ← hcz, ← hcu]
  have hy' : y = t • φ ((1 / 2 : ℝ) • u') := by rw [← hzy, ← hcz', ← hcu']
  have hcoord : ∀ i, φ ((t / 2 : ℝ) • (u - u')) i = x i - y i := by
    intro i
    have hxi : x i = t * (φ ((1 / 2 : ℝ) • u) i) := by rw [hx']; rfl
    have hyi : y i = t * (φ ((1 / 2 : ℝ) • u') i) := by rw [hy']; rfl
    rw [hxi, hyi]
    simp only [map_smul, map_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hgu : gauge K u < 1 := interior_subset_gauge_lt_one K hu
  have hgu' : gauge K u' < 1 := interior_subset_gauge_lt_one K hu'
  have htri : gauge K (u - u') ≤ gauge K u + gauge K u' := by
    have h1 := gauge_add_le hK hKabs u (-u')
    rw [gauge_neg hKs u'] at h1
    simpa [sub_eq_add_neg] using h1
  have hwL : (t / 2 : ℝ) • (u - u') ∈ L := by
    rw [hmemL]
    intro i
    obtain ⟨k, hk⟩ := hxy i
    exact ⟨k, by rw [hcoord i, hk]⟩
  have hwgauge : gauge K ((t / 2 : ℝ) • (u - u')) < t := by
    rw [gauge_smul_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2)]
    have hsm : (t / 2) • gauge K (u - u') = t / 2 * gauge K (u - u') := rfl
    rw [hsm]
    nlinarith
  have hzero := hgap _ hwL hwgauge
  rw [hcoord j] at hzero
  exact sub_eq_zero.mp hzero

/-- **Gauges are carried along linear equivalences.** -/
theorem gauge_image_linearEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Type*} [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (s : Set E) (x : E) :
    gauge (e '' s) (e x) = gauge s x := by
  have hpre : e '' s = e.symm ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro hy
      exact ⟨e.symm y, hy, by simp⟩
  rw [gauge_def', gauge_def', hpre]
  congr 1
  ext r
  simp only [Set.mem_sep_iff]
  rw [Set.mem_preimage, map_smul, LinearEquiv.symm_apply_apply]

/-! ## The theorem in the coordinates of an adapted basis -/

/-- **Minkowski's second theorem, upper bound, with the interior of the body, in `ℝ≥0∞`.**

If `e` is an `ℝ`-basis of `Space n` consisting of lattice vectors, `g` is positive and monotone and
every lattice vector with `gauge K v < g j` lies in the span of `e 0, …, e (j-1)`, then
`(∏ i, g i) • volume (interior K) ≤ 2 ^ n • covolume L`.

The proof builds the `ℤ`-basis adapted to the flag of `e` (`AdaptedBasis`), moves to the
coordinates in which `L = ℤⁿ` and the flag is the coordinate flag, and applies Davenport's folding
inequality to `(1/2) • interior K` (`FoldingCore`); the change of variables is
`ZLattice.volume_image_eq_volume_div_covolume`. -/
theorem prod_mul_measure_interior_le (n : ℕ) (L : Submodule ℤ (Space n))
    [DiscreteTopology L] [IsZLattice ℝ L] {K : Set (Space n)} (hK : Convex ℝ K)
    (hKs : ∀ x ∈ K, -x ∈ K) (hKabs : Absorbent ℝ K) {e : Basis (Fin n) ℝ (Space n)}
    (heL : ∀ i, e i ∈ L) {g : Fin n → ℝ} (hg0 : ∀ i, 0 < g i) (hgm : Monotone g)
    (hgap : ∀ j, ∀ v ∈ L, gauge K v < g j → v ∈ Submodule.span ℝ (e '' Set.Iio j)) :
    ENNReal.ofReal (∏ i, g i) * volume (interior K) ≤
      2 ^ n * ENNReal.ofReal (ZLattice.covolume L) := by
  classical
  -- the `ℤ`-basis adapted to the flag of `e`
  obtain ⟨b, hb⟩ := CountingOMinimal.AdaptedBasis.exists_basis_span_image_eq (L := L) e heL
  have hadapt : ∀ k : Fin n,
      Submodule.span ℝ ((b.ofZLatticeBasis ℝ L) '' Set.Iio k) =
        Submodule.span ℝ (e '' Set.Iio k) := by
    intro k
    have h := hb k.val k.isLt.le
    simp only [Basis.ofZLatticeBasis_apply]
    convert h using 2
    · ext j
      exact Iff.rfl
    · ext j
      exact Iff.rfl
  -- `L` is the preimage of `ℤⁿ` under `φ`
  have hmemL : ∀ v : Space n, v ∈ L ↔
      ∀ i, (b.ofZLatticeBasis ℝ L).equivFun v i ∈ Set.range ((↑) : ℤ → ℝ) := by
    have hmem_span : ∀ v : Space n,
        v ∈ Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ L)) ↔
        ∀ i, (b.ofZLatticeBasis ℝ L).equivFun v i ∈ Set.range ((↑) : ℤ → ℝ) := by
      intro v
      rw [(b.ofZLatticeBasis ℝ L).mem_span_iff_repr_mem ℤ v]
      constructor
      · intro h i
        obtain ⟨k, hk⟩ := h i
        exact ⟨k, by simpa [Basis.equivFun_apply] using hk⟩
      · intro h i
        obtain ⟨k, hk⟩ := h i
        exact ⟨k, by simpa [Basis.equivFun_apply] using hk⟩
    intro v
    rw [← hmem_span v, Basis.ofZLatticeBasis_span ℝ L b]
  -- the coordinate form of the gap hypothesis
  have hgapcoord : ∀ (j : Fin n) (v : Space n), v ∈ L →
      gauge K v < g j → (b.ofZLatticeBasis ℝ L).equivFun v j = 0 := by
    intro j v hv hlt
    have hmem := hgap j v hv hlt
    rw [← hadapt j] at hmem
    have hzero : ∀ w ∈ Submodule.span ℝ ((b.ofZLatticeBasis ℝ L) '' Set.Iio j),
        (b.ofZLatticeBasis ℝ L).equivFun w j = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨i, hi, rfl⟩ := hx
          have hne : i ≠ j := ne_of_lt hi
          simp only [Basis.equivFun_self, hne, ite_false]
      | zero => simp
      | add x y _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy, add_zero]
      | smul c x _ hx => simp only [map_smul, Pi.smul_apply, hx, smul_zero]
    exact hzero v hmem
  -- the folded set: an open convex set
  have hCopen : IsOpen ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)) :=
    (LinearEquiv.toContinuousLinearEquiv ((b.ofZLatticeBasis ℝ L).equivFun)).toHomeomorph.isOpenMap _
      (isOpen_interior.smul₀ (by norm_num))
  have hCmeas : MeasurableSet ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)) :=
    hCopen.measurableSet
  have hCconv : Convex ℝ ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)) :=
    (hK.interior.smul (1 / 2)).linear_image ((b.ofZLatticeBasis ℝ L).equivFun).toLinearMap
  have hsep : ∀ j : Fin n,
      ∀ x ∈ g j • ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)),
      ∀ y ∈ g j • ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)),
      (∀ i, ∃ k : ℤ, x i - y i = (k : ℝ)) → x j = y j := by
    intro j x hx y hy hxy
    exact eq_of_mem_smul_image hK hKs hKabs _ hmemL j (hg0 j) (hgapcoord j) hx hy hxy
  have hkey := CountingOMinimal.Folding.prod_mul_volume_le_one_fin hCmeas hCconv g hg0 hgm hsep
  -- the change of variables and the scaling
  rw [ZLattice.volume_image_eq_volume_div_covolume L b] at hkey
  have hsmul : volume ((1 / 2 : ℝ) • interior K) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (interior K) := by
    rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Module.finrank_fin_fun]
  rw [hsmul] at hkey
  -- divide the goal by `covolume L` and by `2 ^ n`
  have hcov0 : ENNReal.ofReal (ZLattice.covolume L) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (ZLattice.covolume_pos L)).ne'
  have hcovt : ENNReal.ofReal (ZLattice.covolume L) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.div_le_iff hcov0 hcovt, ← one_mul ((2 : ℝ≥0∞) ^ n),
    ← ENNReal.div_le_iff (by simp) (by simp)]
  convert hkey using 1
  simp [div_eq_mul_inv, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos, mul_comm, mul_left_comm]

/-! ## The theorem without a basis: TauCeti's shape -/

/-- **Minkowski's second theorem, upper bound** (TauCeti's `prod_mul_measure_le_two_pow_mul_covolume`).

Let `L ⊆ Space n` be a full lattice and `K` convex and symmetric about `0`.  Let
`a 0, …, a (n-1)` be `ℝ`-linearly independent vectors of `L` and `g i ≥ 0` numbers such that every
`v ∈ L` with `gauge K v < g j` lies in the span of `a 0, …, a (j-1)`.  Then

`(∏ i, g i) • volume K ≤ 2 ^ n • covolume L`.

If some `g i` vanishes the bound is trivial.  Otherwise, if `interior K` is empty then `volume K =
0` (a convex set has null frontier) and again the bound is trivial; else `0` is an interior point
of `K`, `K` is absorbent, and the theorem in the coordinates of an adapted basis applies.

Independent lattice vectors realising the successive minima of `L` with respect to `K` satisfy the
hypothesis with `g = λ`, which is the classical form `λ₀ ⋯ λₙ₋₁ · vol K ≤ 2ⁿ · covol L`. -/
theorem prod_mul_measure_le_two_pow_mul_covolume (n : ℕ) (L : Submodule ℤ (Space n))
    [DiscreteTopology L] [IsZLattice ℝ L] {K : Set (Space n)} (hK : Convex ℝ K)
    (hKs : ∀ x ∈ K, -x ∈ K) {a : Fin n → Space n} (haL : ∀ i, a i ∈ L)
    (ha : LinearIndependent ℝ a) {g : Fin n → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hgap : ∀ j, ∀ v ∈ L, gauge K v < g j → v ∈ Submodule.span ℝ (a '' Set.Iio j)) :
    ENNReal.ofReal (∏ i, g i) * volume K ≤ 2 ^ n * ENNReal.ofReal (ZLattice.covolume L) := by
  classical
  -- the trivial case of a vanishing slot
  by_cases hgz : ∃ i, g i = 0
  · obtain ⟨i, hi⟩ := hgz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, ENNReal.ofReal_zero, zero_mul]
    exact zero_le
  push Not at hgz
  -- `K` has null frontier, being convex
  have hfront : volume K = volume (interior K) :=
    (measure_interior_of_null_frontier (hK.addHaar_frontier volume)).symm
  rcases Set.eq_empty_or_nonempty (interior K) with hempty | hne
  · rw [hfront, hempty, measure_empty, mul_zero]
    exact zero_le
  -- the main case
  have h0 : (0 : Space n) ∈ interior K := zero_mem_interior hK hKs hne
  have hKabs : Absorbent ℝ K := absorbent_of_zero_mem_interior h0
  -- replace `g` by its running maximum, which is monotone and still satisfies the gap property
  set G : Fin n → ℝ := fun j => (Finset.Iic j).sup' ⟨j, Finset.mem_Iic.2 le_rfl⟩ g with hGdef
  have hgG : ∀ i, g i ≤ G i := fun i => Finset.le_sup' g (Finset.mem_Iic.2 le_rfl)
  have hGmono : Monotone G := fun i j hij => Finset.sup'_mono g (Finset.Iic_subset_Iic.2 hij) _
  have hGgap : ∀ j, ∀ v ∈ L, gauge K v < G j → v ∈ Submodule.span ℝ (a '' Set.Iio j) := by
    intro j v hv hlt
    obtain ⟨i, hi, hGi⟩ := Finset.exists_mem_eq_sup' ⟨j, Finset.mem_Iic.2 le_rfl⟩ g
    exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Finset.mem_Iic.1 hi)))
      (hgap i v hv (hGi ▸ hlt))
  -- the independent family as a basis
  obtain ⟨e, he⟩ : ∃ e : Basis (Fin n) ℝ (Space n), ⇑e = a :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' a ha (by simp), by simp⟩
  have heL : ∀ i, e i ∈ L := fun i => by rw [he]; exact haL i
  have hmap : ∀ j, e '' Set.Iio j = a '' Set.Iio j := fun j => by rw [he]
  have hmain := prod_mul_measure_interior_le n L hK hKs hKabs (e := e) (g := G) heL
    (fun i => lt_of_lt_of_le ((hg0 i).lt_of_ne' (hgz i)) (hgG i)) hGmono (fun j v hv hlt => by
      rw [hmap j]; exact hGgap j v hv hlt)
  -- `∏ g ≤ ∏ G` and `volume K = volume (interior K)`
  rw [hfront]
  exact le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Finset.prod_le_prod₀ (fun i _ => hg0 i) (fun i _ => hgG i))) _) hmain

/-- **Minkowski's second theorem, upper bound, in real numbers**: the form in which §2 uses it. -/
theorem prod_mul_volumeReal_le_two_pow_mul_covolume (n : ℕ) (L : Submodule ℤ (Space n))
    [DiscreteTopology L] [IsZLattice ℝ L] {K : Set (Space n)} (hK : Convex ℝ K)
    (hKs : ∀ x ∈ K, -x ∈ K) {a : Fin n → Space n} (haL : ∀ i, a i ∈ L)
    (ha : LinearIndependent ℝ a) {g : Fin n → ℝ} (hg0 : ∀ i, 0 ≤ g i)
    (hgap : ∀ j, ∀ v ∈ L, gauge K v < g j → v ∈ Submodule.span ℝ (a '' Set.Iio j)) :
    (∏ i, g i) * volume.real K ≤ 2 ^ n * ZLattice.covolume L := by
  have h := prod_mul_measure_le_two_pow_mul_covolume n L hK hKs haL ha hg0 hgap
  have htop : (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (ZLattice.covolume L) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.ofReal_ne_top
  have h2 := ENNReal.toReal_mono htop h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hg0 i),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (covolume_nonneg n L)] at h2

/-- **Minkowski's second theorem, upper bound, for the bundled lattice `Lattice n`** (the form in
which §2 consumes it): the product of the slot values times the volume of `K` is at most
`2 ^ n * Λ.covol`. -/
theorem prod_mul_volumeReal_le_two_pow_mul_covolume_lattice (n : ℕ) (Λ : Lattice n)
    {K : Set (Space n)} (hK : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) {a : Fin n → Space n}
    (haL : ∀ i, a i ∈ Λ.toSubmodule) (ha : LinearIndependent ℝ a) {g : Fin n → ℝ}
    (hg0 : ∀ i, 0 ≤ g i)
    (hgap : ∀ j, ∀ v ∈ Λ.toSubmodule, gauge K v < g j →
      v ∈ Submodule.span ℝ (a '' Set.Iio j)) :
    (∏ i, g i) * volume.real K ≤ 2 ^ n * Λ.covol :=
  prod_mul_volumeReal_le_two_pow_mul_covolume n Λ.toSubmodule hK hKs haL ha hg0 hgap

/-! ## Axiom checks -/

#print axioms CountingOMinimal.MinkowskiSecondUpper.covolume_nonneg
#print axioms CountingOMinimal.MinkowskiSecondUpper.zero_mem_interior
#print axioms CountingOMinimal.MinkowskiSecondUpper.absorbent_of_zero_mem_interior
#print axioms CountingOMinimal.MinkowskiSecondUpper.eq_of_mem_smul_image
#print axioms CountingOMinimal.MinkowskiSecondUpper.gauge_image_linearEquiv
#print axioms CountingOMinimal.MinkowskiSecondUpper.prod_mul_measure_interior_le
#print axioms CountingOMinimal.MinkowskiSecondUpper.prod_mul_measure_le_two_pow_mul_covolume
#print axioms CountingOMinimal.MinkowskiSecondUpper.prod_mul_volumeReal_le_two_pow_mul_covolume
#print axioms CountingOMinimal.MinkowskiSecondUpper.prod_mul_volumeReal_le_two_pow_mul_covolume_lattice

end CountingOMinimal.MinkowskiSecondUpper
