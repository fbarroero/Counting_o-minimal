/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Portions of this file are adapted from the Tau Ceti library
(https://github.com/TauCetiProject/TauCeti, commit fe8dc1699e1f6211a389ed63ec82ce109065427c,
2026-12-06), released under the Apache License, Version 2.0. The upstream files carry the notice

  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: The Tau Ceti contributors

From `TauCeti/NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean`: `foldPi`, `foldPi_mono`,
`intSaturation`, `measurableSet_intSaturation`, `intSaturation_preimage_add`,
`preimage_vadd_intSaturation`, `foldPi_eq_intSaturation_inter`, `volume_foldPi_preimage_add`,
`volume_foldPi_le_smul`, `fold`, `fold_zero`, `volume_fold_le_one`, `measurableSet_fold`,
`preimage_add_inter_subset_fold_succ`, `eq_of_add_smul_single_mem_fold`, `volume_fold_le_fold_succ`,
`shrinkLast`, `shrinkLast_apply`, `det_shrinkLast`, `fold_preimage_shrinkLast`, `convex_fiber`,
`ofReal_pow_mul_volume_fold_le_volume_fold_smul`, `prod_mul_pow_mul_volume_le_volume_fold` and
`prod_mul_volume_le_one`, together with its variants `prod_mul_volume_le_one_fin` and
`prod_mul_volumeReal_le_one`. From `TauCeti/MeasureTheory/Measure/IntegerSlabs.lean`:
`measure_eq_tsum_inter_preimage_Ico`.
These declarations were modified for this repository: they were placed in its namespaces, renamed
where an upstream name is given in parentheses, and edited, to a degree that varies from one
declaration to the next. See NOTICE.
-/
import Mathlib

/-!
# The folding core of Minkowski's second theorem over `ℤⁿ ⊆ ℝⁿ`

Davenport's folding argument, which is how the *sharp* constant `2ⁿ` of Minkowski's second theorem
is proved without any Brunn–Minkowski-type machinery:

* fold a set `Y ⊆ ℝⁿ` modulo `ℤⁿ` into the unit cube and bound the volume of the fold by `1`
  (`volume_fold_le_one`);
* *unfolding* (`volume_fold_le_fold_succ`): if two points of `g j • C` whose difference is an
  integer vector agree in their `j`-th coordinate, then folding that coordinate does not decrease
  the volume of the fold;
* *dilation* (`ofReal_pow_mul_volume_fold_le_volume_fold_smul`): dilating a convex set by `ρ ≥ 1`
  multiplies the folded volume by at least `ρ ^ (n - m)`.

Chaining them gives `(∏ i < n, g i) · vol C ≤ 1` whenever the `g i` are positive, monotone, and
separate the lattice points of `g i • C` from each other in the `i`-th coordinate
(`prod_mul_volume_le_one`, `prod_mul_volume_le_one_fin`).  This is the coordinate form of
Minkowski's second theorem; the passage to a general lattice goes through an adapted `ℤ`-basis.

Ported from TauCeti's `NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean` (Apache 2.0, Lean
`v4.37.0-rc1`): the argument and much of the code are theirs, as the header above records, adapted
to this repository's setting (`Space n = Fin n → ℝ` with Lebesgue measure).
-/

open MeasureTheory Module Set Submodule
open scoped Pointwise ENNReal

namespace CountingOMinimal.Folding

/-! ### Folding modulo integer vectors -/

section FoldPi

variable {ι : Type*} [Fintype ι]

/-- The fold of `W ⊆ ℝ^ι` modulo `ℤ^ι` into the unit cube: the points of `[0, 1)^ι` some integer
translate of which lies in `W`. -/
def foldPi (W : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | (∀ i, y i ∈ Ico (0 : ℝ) 1) ∧ ∃ k : ι → ℤ, (y + fun i ↦ (k i : ℝ)) ∈ W}

theorem foldPi_mono {W W' : Set (ι → ℝ)} (h : W ⊆ W') : foldPi W ⊆ foldPi W' :=
  fun _ ⟨hy, k, hk⟩ ↦ ⟨hy, k, h hk⟩

/-- The saturation of `W ⊆ ℝ^ι` under translations by `ℤ^ι`. -/
def intSaturation (W : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | ∃ k : ι → ℤ, (y + fun i ↦ (k i : ℝ)) ∈ W}

theorem measurableSet_intSaturation {W : Set (ι → ℝ)} (hW : MeasurableSet W) :
    MeasurableSet (intSaturation W) := by
  have h : intSaturation W = ⋃ k : ι → ℤ, (· + fun i ↦ (k i : ℝ)) ⁻¹' W := by
    ext y
    simp [intSaturation]
  rw [h]
  exact MeasurableSet.iUnion fun k ↦ measurable_add_const _ hW

theorem intSaturation_preimage_add (W : Set (ι → ℝ)) (c : ι → ℝ) :
    intSaturation ((· + c) ⁻¹' W) = (· + c) ⁻¹' intSaturation W := by
  ext y
  simp only [intSaturation, mem_ofPred_eq, mem_preimage]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by convert hk using 1; abel⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by convert hk using 1; abel⟩

/-- A translate of a set `F` by `c` contains `x + c` exactly when `x` is in `F`. -/
theorem add_mem_vadd_iff (F : Set (ι → ℝ)) (c x : ι → ℝ) :
    x + c ∈ c +ᵥ F ↔ x ∈ F := by
  constructor
  · intro hx
    obtain ⟨f, hf, hcf⟩ := hx
    simp only [vadd_eq_add] at hcf
    rw [add_comm c f] at hcf
    exact add_right_cancel hcf ▸ hf
  · rintro hx
    exact ⟨x, hx, by simp [vadd_eq_add, add_comm]⟩

/-- The saturation of a set under `ℤ^ι` is invariant under `ℤ^ι`. -/
theorem preimage_vadd_intSaturation (W : Set (ι → ℝ))
    (g : (span ℤ (range (Pi.basisFun ℝ ι))).toAddSubgroup) :
    (fun x ↦ (g : ι → ℝ) + x) ⁻¹' intSaturation W = intSaturation W := by
  obtain ⟨g, hg⟩ := g
  choose z hz using fun i ↦ by
    simpa using ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ g).1 hg i
  ext x
  simp only [mem_preimage, intSaturation, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + z, ?_⟩
    have e : (g + x + fun i ↦ (k i : ℝ)) = x + fun i ↦ (((k + z) i : ℤ) : ℝ) := by
      ext i
      simp only [Pi.add_apply, Pi.add_apply, Pi.sub_apply]
      push_cast
      rw [hz i]
      ring
    rw [← e]
    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k - z, ?_⟩
    have e : (x + fun i ↦ (k i : ℝ)) = g + x + fun i ↦ (((k - z) i : ℤ) : ℝ) := by
      ext i
      simp only [Pi.add_apply, Pi.add_apply, Pi.sub_apply]
      push_cast
      rw [hz i]
      ring
    rw [← e]
    exact hk

/-- The fold of `W` is its saturation cut by the fundamental domain `[0, 1)^ι` of `ℤ^ι`. -/
theorem foldPi_eq_intSaturation_inter (W : Set (ι → ℝ)) :
    foldPi W = intSaturation W ∩ ZSpan.fundamentalDomain (Pi.basisFun ℝ ι) := by
  ext x
  simp [foldPi, intSaturation, ZSpan.fundamentalDomain_pi_basisFun, and_comm]

/-- The fold of a set has the same volume as the fold of any of its translates: both are cut
from one `ℤ^ι`-invariant set by two fundamental domains of `ℤ^ι`. -/
theorem volume_foldPi_preimage_add {W : Set (ι → ℝ)} (hW : MeasurableSet W) (c : ι → ℝ) :
    volume (foldPi ((· + c) ⁻¹' W)) = volume (foldPi W) := by
  let b := Pi.basisFun ℝ ι
  have hc : Countable (span ℤ (range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (range b)))
  have hF := ZSpan.isAddFundamentalDomain' b volume
  have h : (· + c) ⁻¹' (intSaturation W ∩ (c +ᵥ ZSpan.fundamentalDomain b)) =
      (· + c) ⁻¹' intSaturation W ∩ ZSpan.fundamentalDomain b := by
    ext x
    simp only [mem_preimage, mem_inter_iff]
    rw [add_mem_vadd_iff]
  rw [foldPi_eq_intSaturation_inter, foldPi_eq_intSaturation_inter, intSaturation_preimage_add,
    ← h, measure_preimage_add_right volume c,
    (hF.vadd_of_comm c).measure_set_eq hF (measurableSet_intSaturation hW)
      (preimage_vadd_intSaturation W)]

/-- Dilating a convex set by `ρ ≥ 1` does not decrease the volume of its fold, since the dilate
contains a translate of the set. -/
theorem volume_foldPi_le_smul {W : Set (ι → ℝ)} (hW : MeasurableSet W)
    (hWc : Convex ℝ W) {ρ : ℝ} (hρ : 1 ≤ ρ) : volume (foldPi W) ≤ volume (foldPi (ρ • W)) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp [foldPi]
  have hρ0 : 0 < ρ := by linarith
  rw [← volume_foldPi_preimage_add hW (-((ρ - 1) • w))]
  refine measure_mono (foldPi_mono fun y hy ↦ ?_)
  show y ∈ ρ • W
  rw [mem_smul_set_iff_inv_smul_mem₀ hρ0.ne']
  have hy' : y + -((ρ - 1) • w) ∈ W := hy
  have h1 : ρ⁻¹ • (y + -((ρ - 1) • w)) + (1 - ρ⁻¹) • w ∈ W :=
    hWc hy' hw (inv_nonneg.2 hρ0.le) (sub_nonneg.2 (inv_le_one_of_one_le₀ hρ))
      (add_sub_cancel _ _)
  convert h1 using 1
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  field_simp
  ring

end FoldPi

/-! ### Integer slabs -/

/-- The measure of `T` is the sum of the measures of its slices `m ≤ f x < m + 1`, for `m ∈ ℤ`. -/
theorem measure_eq_tsum_inter_preimage_Ico {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) {T : Set α} (hT : NullMeasurableSet T μ) :
    μ T = ∑' m : ℤ, μ (T ∩ f ⁻¹' Ico (m : ℝ) (m + 1)) := by
  rw [← measure_iUnion₀, ← inter_iUnion, ← preimage_iUnion, iUnion_Ico_intCast ℝ, preimage_univ,
    inter_univ]
  · exact fun m m' h ↦
      ((pairwise_disjoint_Ico_intCast ℝ h).preimage f).aedisjoint.mono inter_subset_right
        inter_subset_right
  · exact fun m ↦ hT.inter ((hf measurableSet_Ico).nullMeasurableSet)

/-- The `J`-th standard basis vector of `ℝⁿ`. -/
def stdVec (n : ℕ) (J : Fin n) : Fin n → ℝ := Pi.single J (1 : ℝ)

@[simp] theorem stdVec_same (n : ℕ) (J : Fin n) : stdVec n J J = 1 := by simp [stdVec]

@[simp] theorem stdVec_of_ne (n : ℕ) (J : Fin n) {i : Fin n} (hi : i ≠ J) :
    stdVec n J i = 0 := by simp [stdVec, hi]

/-! ### The `m`-fold in coordinates -/

section Fold

variable {n : ℕ}

/-- The fold of `Y ⊆ ℝⁿ` modulo the integer vectors supported on the first `m` coordinates, into
the slab where those coordinates lie in `[0, 1)`. -/
def fold (m : ℕ) (Y : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, (i : ℕ) < m → x i ∈ Ico (0 : ℝ) 1) ∧
    ∃ k : Fin n → ℤ, (∀ i : Fin n, m ≤ (i : ℕ) → k i = 0) ∧ (x + fun i ↦ (k i : ℝ)) ∈ Y}

theorem fold_zero (Y : Set (Fin n → ℝ)) : fold 0 Y = Y := by
  ext x
  refine ⟨fun ⟨_, k, hk, hx⟩ ↦ ?_, fun hx ↦ ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), 0,
    fun _ _ ↦ rfl, by convert hx; ext; simp⟩⟩
  have h : (fun i ↦ (k i : ℝ)) = 0 := funext fun i ↦ by simp [hk i (Nat.zero_le _)]
  simpa [h] using hx

theorem volume_fold_le_one (Y : Set (Fin n → ℝ)) : volume (fold n Y) ≤ 1 :=
  calc volume (fold n Y) ≤ volume (Set.pi univ fun _ : Fin n ↦ Ico (0 : ℝ) 1) :=
        measure_mono fun _ hx i _ ↦ hx.1 i i.isLt
    _ = 1 := by simp [Real.volume_pi_Ico]

theorem measurableSet_fold (m : ℕ) {Y : Set (Fin n → ℝ)} (hY : MeasurableSet Y) :
    MeasurableSet (fold m Y) := by
  have h : fold m Y = (⋂ i : Fin n, ⋂ (_ : (i : ℕ) < m), (fun x ↦ x i) ⁻¹' Ico (0 : ℝ) 1) ∩
      ⋃ k ∈ {k : Fin n → ℤ | ∀ i : Fin n, m ≤ (i : ℕ) → k i = 0},
        (· + fun i ↦ (k i : ℝ)) ⁻¹' Y := by
    ext x
    simp [fold]
  rw [h]
  exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurable_pi_apply i measurableSet_Ico).inter
    (MeasurableSet.biUnion (to_countable _) fun k _ ↦ measurable_add_const _ hY)

/-- The translates of the `j`-fold of `X` by integer multiples of the `j`-th coordinate vector,
cut to the slab `0 ≤ x j < 1`, lie in the `(j + 1)`-fold of `X`. -/
theorem preimage_add_inter_subset_fold_succ (X : Set (Fin n → ℝ)) {j : ℕ} (hj : j < n)
    (m : ℤ) : (· + (m : ℝ) • stdVec n ⟨j, hj⟩) ⁻¹' fold j X ∩
      {x | x ⟨j, hj⟩ ∈ Ico (0 : ℝ) 1} ⊆ fold (j + 1) X := by
  rintro x ⟨hx, hxJ⟩
  obtain ⟨hlt, k, hk, hxk⟩ := hx
  set J : Fin n := ⟨j, hj⟩
  refine ⟨fun i hi ↦ ?_, k + m • Pi.single J (1 : ℤ), fun i hi ↦ ?_, ?_⟩
  · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi' | hi'
    · have hiJ : i ≠ J := fun h ↦ by simp [h, J] at hi'
      simpa [hiJ] using hlt i hi'
    · simpa [show i = J from Fin.ext hi'] using hxJ
  · have hiJ : i ≠ J := fun h ↦ by simp [h, J] at hi
    simp [hk i (by omega), hiJ]
  · convert hxk using 1
    ext i
    by_cases hi : i = J
    · simp [hi]
      ring
    · simp [hi]

/-- Under the hypothesis of `volume_fold_le_fold_succ`, at most one translate of a point by an
integer multiple of the `j`-th coordinate vector lies in the `j`-fold of `X`. -/
theorem eq_of_add_smul_single_mem_fold {X : Set (Fin n → ℝ)} {j : ℕ} (hj : j < n)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, (∀ i, ∃ k : ℤ, x i - y i = k) → x ⟨j, hj⟩ = y ⟨j, hj⟩)
    {x : Fin n → ℝ} {m m' : ℤ} (hm : x + (m : ℝ) • stdVec n ⟨j, hj⟩ ∈ fold j X)
    (hm' : x + (m' : ℝ) • stdVec n ⟨j, hj⟩ ∈ fold j X) : m = m' := by
  obtain ⟨-, k, hk, hx⟩ := hm
  obtain ⟨-, k', hk', hx'⟩ := hm'
  have hkJ : k (⟨j, hj⟩ : Fin n) = 0 := hk ⟨j, hj⟩ le_rfl
  have hkJ' : k' (⟨j, hj⟩ : Fin n) = 0 := hk' ⟨j, hj⟩ le_rfl
  have h : (x + (m : ℝ) • stdVec n ⟨j, hj⟩ + fun i ↦ (k i : ℝ)) ⟨j, hj⟩ =
      (x + (m' : ℝ) • stdVec n ⟨j, hj⟩ + fun i ↦ (k' i : ℝ)) ⟨j, hj⟩ := by
    refine hsep (x + (m : ℝ) • stdVec n ⟨j, hj⟩ + fun i ↦ (k i : ℝ)) hx
      (x + (m' : ℝ) • stdVec n ⟨j, hj⟩ + fun i ↦ (k' i : ℝ)) hx' fun i ↦ ?_
    refine ⟨(m - m') * (if i = ⟨j, hj⟩ then (1 : ℤ) else 0) + k i - k' i, ?_⟩
    by_cases hi : i = ⟨j, hj⟩
    · rw [hi]
      simp [hkJ, hkJ']
    · simp [hi]
  have h1 : (x + (m : ℝ) • stdVec n ⟨j, hj⟩ + fun i ↦ (k i : ℝ)) ⟨j, hj⟩ =
      x ⟨j, hj⟩ + (m : ℝ) := by simp [hkJ]
  have h2 : (x + (m' : ℝ) • stdVec n ⟨j, hj⟩ + fun i ↦ (k' i : ℝ)) ⟨j, hj⟩ =
      x ⟨j, hj⟩ + (m' : ℝ) := by simp [hkJ']
  rw [h1, h2] at h
  exact_mod_cast (by linarith : (m : ℝ) = m')

/-- **Unfolding.** If two points of `X` whose difference is an integer vector have the same
`j`-th coordinate, then folding the `j`-th coordinate as well does not decrease the volume of the
`j`-fold of `X`. -/
theorem volume_fold_le_fold_succ {X : Set (Fin n → ℝ)} (hX : MeasurableSet X) {j : ℕ}
    (hj : j < n)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, (∀ i, ∃ k : ℤ, x i - y i = k) → x ⟨j, hj⟩ = y ⟨j, hj⟩) :
    volume (fold j X) ≤ volume (fold (j + 1) X) := by
  set J : Fin n := ⟨j, hj⟩
  set e : Fin n → ℝ := stdVec n J
  set T := fold j X
  have hT : MeasurableSet T := measurableSet_fold j hX
  let B : ℤ → Set (Fin n → ℝ) := fun m ↦ (· + (m : ℝ) • e) ⁻¹' T ∩ {x | x J ∈ Ico 0 1}
  calc volume T = ∑' m : ℤ, volume (T ∩ {x | x J ∈ Ico (m : ℝ) (m + 1)}) :=
        measure_eq_tsum_inter_preimage_Ico (measurable_pi_apply J) hT.nullMeasurableSet
    _ = ∑' m : ℤ, volume (B m) := by
        congr 1
        ext m
        rw [← measure_preimage_add_right volume ((m : ℝ) • e)]
        congr 1
        ext x
        simp [B, e, J, add_comm (m : ℝ)]
    _ = volume (⋃ m, B m) := by
        refine (measure_iUnion (fun m m' hmm' ↦ Set.disjoint_left.2 fun x hx hx' ↦ hmm' ?_)
          fun m ↦ (measurable_add_const _ hT).inter (measurable_pi_apply J measurableSet_Ico)).symm
        exact eq_of_add_smul_single_mem_fold hj hsep hx.1 hx'.1
    _ ≤ volume (fold (j + 1) X) :=
        measure_mono (iUnion_subset fun m ↦ preimage_add_inter_subset_fold_succ X hj m)

/-! ### Splitting a product into two blocks, and Fubini for it -/

section Fibration

variable {ι : Type*} [Fintype ι]

/-- Splitting `ℝ^ι` into the coordinates satisfying `p` and those that do not. -/
noncomputable abbrev splitEquiv (p : ι → Prop) [DecidablePred p] :
    (ι → ℝ) ≃ᵐ ((i : {x // p x}) → ℝ) × ((i : {x // ¬p x}) → ℝ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p

theorem splitEquiv_apply_symm {p : ι → Prop} [DecidablePred p] (y : (i : {x // p x}) → ℝ)
    (z : (i : {x // ¬p x}) → ℝ) :
    (splitEquiv p) ((splitEquiv p).symm (y, z)) = (y, z) := by
  simp only [splitEquiv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
    MeasurableEquiv.piEquivPiSubtypeProd_apply]
  ext i
  · simp only []
    rw [dite_eq_left i.property]
  · simp only []
    rw [dite_eq_right i.property]

theorem splitEquiv_symm_apply_apply {p : ι → Prop} [DecidablePred p] (u : ι → ℝ) :
    (splitEquiv p).symm ((splitEquiv p) u) = u := by
  simp only [splitEquiv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
    MeasurableEquiv.piEquivPiSubtypeProd_apply]
  ext i
  by_cases h : p i <;> simp [h]

theorem mem_image_splitEquiv_iff {p : ι → Prop} [DecidablePred p] {S : Set (ι → ℝ)}
    (w : ((i : {x // p x}) → ℝ) × ((i : {x // ¬p x}) → ℝ)) :
    w ∈ (splitEquiv p) '' S ↔ (splitEquiv p).symm w ∈ S := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    show (splitEquiv p).symm ((splitEquiv p) u) ∈ S
    rwa [splitEquiv_symm_apply_apply]
  · intro hw
    exact ⟨(splitEquiv p).symm w, hw, splitEquiv_apply_symm w.1 w.2⟩

theorem image_splitEquiv_eq (p : ι → Prop) [DecidablePred p] (S : Set (ι → ℝ)) :
    (splitEquiv p) '' S = (splitEquiv p).symm ⁻¹' S := by
  ext x
  rw [mem_image_splitEquiv_iff]
  rfl

/-- **Fubini for the splitting of `ℝ^ι`.** The volume of a measurable set is the integral over
the second block of the volumes of its fibres over the first block. -/
theorem volume_eq_lintegral_fiber {p : ι → Prop} [DecidablePred p] {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ z : ((i : {x // ¬p x}) → ℝ),
      volume {y : ((i : {x // p x}) → ℝ) | (splitEquiv p).symm (y, z) ∈ S} := by
  have hmp : MeasurePreserving (splitEquiv p) volume volume :=
    volume_preserving_piEquivPiSubtypeProd _ p
  have hmeas : MeasurableSet ((splitEquiv p) '' S) := by
    rw [image_splitEquiv_eq]
    exact (splitEquiv p).symm.measurable hS
  have h1 : volume ((splitEquiv p) '' S) = volume S := by
    rw [← hmp.symm.map_eq, Measure.map_apply (splitEquiv p).symm.measurable hS,
      image_splitEquiv_eq]
  rw [← h1, Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  refine lintegral_congr fun z => ?_
  congr 1
  ext y
  simp only [mem_ofPred_eq, mem_preimage]
  rw [mem_image_splitEquiv_iff]

end Fibration

/-! ### The `m`-fold in coordinates, continued -/

section FoldTwo

variable {n : ℕ}

/-- The splitting of `ℝⁿ` into its first `m` coordinates and the remaining ones. -/
noncomputable abbrev split (n m : ℕ) :
    (Fin n → ℝ) ≃ᵐ ((i : {i : Fin n // (i : ℕ) < m}) → ℝ) ×
      ((i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) :=
  splitEquiv (fun i : Fin n => (i : ℕ) < m)

theorem split_symm_apply (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) (i : Fin n) :
    (split n m).symm (y, z) i = if h : (i : ℕ) < m then y ⟨i, h⟩ else z ⟨i, h⟩ := by
  simp only [split, splitEquiv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]

/-- Reassembling a point of `ℝⁿ` from its first `m` coordinates and the remaining ones. -/
noncomputable def glue (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) : Fin n → ℝ :=
  fun (i : Fin n) => if h : (i : ℕ) < m then y ⟨i, h⟩ else z ⟨i, h⟩

/-- Shifting the first block of the coordinates by an integer vector. -/
noncomputable def shift (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (k : (i : {i : Fin n // (i : ℕ) < m}) → ℤ) :
    (i : {i : Fin n // (i : ℕ) < m}) → ℝ :=
  fun (i : {i : Fin n // (i : ℕ) < m}) => y i + (k i : ℝ)

/-- Shifting the first block of the coordinates by the restriction of a lattice point. -/
noncomputable def shift' (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (k : Fin n → ℤ) : (i : {i : Fin n // (i : ℕ) < m}) → ℝ :=
  fun (i : {i : Fin n // (i : ℕ) < m}) => y i + (k i.val : ℝ)

/-- The extension of an integer vector on the first block by zero, as a real vector. -/
noncomputable def extendInt (m : ℕ) (k : (i : {i : Fin n // (i : ℕ) < m}) → ℤ) :
    Fin n → ℝ :=
  fun (i : Fin n) => ((if h : (i : ℕ) < m then k ⟨i, h⟩ else 0 : ℤ) : ℝ)

/-- The extension of an integer vector on the first block by zero. -/
noncomputable def extendToInt (m : ℕ) (k : (i : {i : Fin n // (i : ℕ) < m}) → ℤ) :
    Fin n → ℤ :=
  fun (i : Fin n) => if h : (i : ℕ) < m then k ⟨i, h⟩ else 0

/-- A lattice vector on `ℝⁿ`, as a real vector. -/
noncomputable def toRealVec (k : Fin n → ℤ) : Fin n → ℝ := fun (i : Fin n) => (k i : ℝ)

/-- **Fubini for the splitting of `ℝⁿ`**, in terms of the glueing map. -/
theorem volume_eq_lintegral_fiber_glue {m : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    volume S = ∫⁻ z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ, volume {y | glue m y z ∈ S} :=
  volume_eq_lintegral_fiber (p := fun i : Fin n => (i : ℕ) < m) hS

/-! #### Basic equations -/




theorem toRealVec_eq (k : Fin n → ℤ) : toRealVec k = fun i => (k i : ℝ) := rfl


@[simp] theorem shift_apply (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (k : (i : {i : Fin n // (i : ℕ) < m}) → ℤ) (i : {i : Fin n // (i : ℕ) < m}) :
    shift m y k i = y i + (k i : ℝ) := rfl

@[simp] theorem shift'_apply (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (k : Fin n → ℤ) (i : {i : Fin n // (i : ℕ) < m}) :
    shift' m y k i = y i + (k i.val : ℝ) := rfl

@[simp] theorem toRealVec_apply (k : Fin n → ℤ) (i : Fin n) : toRealVec k i = (k i : ℝ) := rfl

@[simp] theorem extendToInt_of_lt (m : ℕ) (k : (i : {i : Fin n // (i : ℕ) < m}) → ℤ)
    {i : Fin n} (h : (i : ℕ) < m) : extendToInt m k i = k ⟨i, h⟩ := by
  simp only [extendToInt]
  rw [dite_eq_left h]

@[simp] theorem extendToInt_of_not_lt (m : ℕ) (k : (i : {i : Fin n // (i : ℕ) < m}) → ℤ)
    {i : Fin n} (h : ¬ (i : ℕ) < m) : extendToInt m k i = 0 := by
  simp only [extendToInt]
  rw [dite_eq_right h]

@[simp] theorem extendInt_of_lt (m : ℕ) (k : (i : {i : Fin n // (i : ℕ) < m}) → ℤ)
    {i : Fin n} (h : (i : ℕ) < m) : extendInt m k i = (k ⟨i, h⟩ : ℝ) := by
  simp only [extendInt]
  rw [dite_eq_left h]

@[simp] theorem extendInt_of_not_lt (m : ℕ) (k : (i : {i : Fin n // (i : ℕ) < m}) → ℤ)
    {i : Fin n} (h : ¬ (i : ℕ) < m) : extendInt m k i = 0 := by
  simp only [extendInt]
  rw [dite_eq_right h]
  simp

theorem shift'_extendToInt (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (k : (i : {i : Fin n // (i : ℕ) < m}) → ℤ) :
    shift' m y (extendToInt m k) = shift m y k := by
  funext i
  rw [shift'_apply, shift_apply, extendToInt_of_lt m k i.property]

theorem glue_of_lt (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) {i : Fin n} (h : (i : ℕ) < m) :
    glue m y z i = y ⟨i, h⟩ := by
  simp only [glue]
  rw [dite_eq_left h]

theorem glue_of_not_lt (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) {i : Fin n} (h : ¬ (i : ℕ) < m) :
    glue m y z i = z ⟨i, h⟩ := by
  simp only [glue]
  rw [dite_eq_right h]

theorem split_symm_eq_glue (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) :
    (split n m).symm (y, z) = glue m y z := by
  funext i
  rw [split_symm_apply]
  rfl

/-- Adding an integer vector supported on the first `m` coordinates commutes with the glueing. -/
theorem glue_add (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ)
    (k : (i : {i : Fin n // (i : ℕ) < m}) → ℤ) :
    glue m (shift m y k) z = glue m y z + extendInt m k := by
  funext i
  by_cases h : (i : ℕ) < m
  · rw [glue_of_lt m (shift m y k) z h, Pi.add_apply, glue_of_lt m y z h, shift_apply,
      extendInt_of_lt m k h]
  · rw [glue_of_not_lt m (shift m y k) z h, Pi.add_apply, glue_of_not_lt m y z h,
      extendInt_of_not_lt m k h]
    simp

/-- Conversely: a lattice point supported on the first `m` coordinates is absorbed by the glueing
of the first block. -/
theorem glue_add_int (m : ℕ) (y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ)
    (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) (k : Fin n → ℤ)
    (hk : ∀ i : Fin n, m ≤ (i : ℕ) → k i = 0) :
    glue m y z + toRealVec k = glue m (shift' m y k) z := by
  funext i
  by_cases h : (i : ℕ) < m
  · rw [Pi.add_apply, toRealVec_apply, glue_of_lt m (shift' m y k) z h, glue_of_lt m y z h,
      shift'_apply]
  · rw [Pi.add_apply, toRealVec_apply, glue_of_not_lt m (shift' m y k) z h, glue_of_not_lt m y z h,
      hk i (not_lt.1 h)]
    simp

/-- The fibre of the `m`-fold of `Y` over the last `n - m` coordinates is the full fold of the
fibre of `Y`. -/
theorem fiber_fold (m : ℕ) (Y : Set (Fin n → ℝ))
    (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) :
    {y | glue m y z ∈ fold m Y} = foldPi {y | glue m y z ∈ Y} := by
  ext y
  simp only [fold, foldPi, mem_ofPred_eq]
  constructor
  · rintro ⟨hI, k, hk, hY⟩
    have hY' : glue m y z + toRealVec k ∈ Y := hY
    refine ⟨fun i => ?_, (fun i => k i.val), ?_⟩
    · have h := hI i.val i.property
      rwa [glue_of_lt m y z i.property] at h
    · change glue m (shift m y (fun i => k i.val)) z ∈ Y
      rw [glue_add m y z (fun i => k i.val)]
      convert hY' using 1
      ext i
      by_cases h : (i : ℕ) < m
      · rw [Pi.add_apply, Pi.add_apply, extendInt_of_lt m (fun i => k i.val) h, toRealVec_apply]
      · rw [Pi.add_apply, Pi.add_apply, extendInt_of_not_lt m (fun i => k i.val) h,
          toRealVec_apply, hk i (not_lt.1 h)]
        simp
  · rintro ⟨hI, k, hY⟩
    refine ⟨fun i hi => ?_, extendToInt m k, ?_, ?_⟩
    · have h := hI ⟨i, hi⟩
      rw [glue_of_lt m y z hi]
      exact h
    · intro i hi
      exact extendToInt_of_not_lt m k (not_lt.2 hi)
    · have hsupp : ∀ i : Fin n, m ≤ (i : ℕ) → extendToInt m k i = 0 :=
        fun i hi => extendToInt_of_not_lt m k (not_lt.2 hi)
      change glue m y z + toRealVec (extendToInt m k) ∈ Y
      rw [show glue m y z + toRealVec (extendToInt m k) = glue m (shift m y k) z from by
        rw [glue_add_int m y z (extendToInt m k) hsupp, shift'_extendToInt]]
      exact hY

/-- The linear map dividing the coordinates from the `m`-th on by `ρ`. -/
noncomputable def shrinkLast (n : ℕ) (m : ℕ) (ρ : ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' (Matrix.diagonal fun i : Fin n => if (i : ℕ) < m then (1 : ℝ) else ρ⁻¹)

theorem shrinkLast_apply (m : ℕ) (ρ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    shrinkLast n m ρ x i = if (i : ℕ) < m then x i else ρ⁻¹ * x i := by
  by_cases h : (i : ℕ) < m
  · simp [shrinkLast, Matrix.mulVec_diagonal, h]
  · simp [shrinkLast, Matrix.mulVec_diagonal, h]

/-- The complement of the first `m` coordinates of `Fin n` has `n - m` elements. -/
theorem card_filter_not_lt (m : ℕ) :
    (Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < m)).card = n - m := by
  have h : Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < m) =
      Finset.univ.image (fun k : Fin (n - m) => (⟨m + k.val, by have := k.isLt; omega⟩ : Fin n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val - m, by have := i.isLt; omega⟩, by ext; simp; omega⟩
    · rintro ⟨k, -, rfl⟩
      simp only [Fin.val_mk]
      omega
  rw [h, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    simp only [Fin.mk.injEq] at hab
    ext
    omega

theorem det_shrinkLast (m : ℕ) (ρ : ℝ) :
    LinearMap.det (shrinkLast n m ρ) = ρ⁻¹ ^ (n - m) := by
  rw [shrinkLast, LinearMap.det_toLin', Matrix.det_diagonal]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul]
  rw [Finset.prod_const, card_filter_not_lt]

theorem shrinkLast_apply_of_lt (m : ℕ) (ρ : ℝ) (x : Fin n → ℝ) {i : Fin n}
    (h : (i : ℕ) < m) : shrinkLast n m ρ x i = x i := by
  rw [shrinkLast_apply, if_pos h]

theorem shrinkLast_apply_of_not_lt (m : ℕ) (ρ : ℝ) (x : Fin n → ℝ) {i : Fin n}
    (h : ¬ (i : ℕ) < m) : shrinkLast n m ρ x i = ρ⁻¹ * x i := by
  rw [shrinkLast_apply, if_neg h]

theorem shrinkLast_add_int (m : ℕ) (ρ : ℝ) (x : Fin n → ℝ) (k : Fin n → ℤ)
    (hk : ∀ i : Fin n, m ≤ (i : ℕ) → k i = 0) :
    shrinkLast n m ρ (x + fun i => (k i : ℝ)) = shrinkLast n m ρ x + fun i => (k i : ℝ) := by
  funext i
  by_cases h : (i : ℕ) < m
  · rw [Pi.add_apply, shrinkLast_apply_of_lt m ρ (x + fun i => (k i : ℝ)) h, Pi.add_apply,
      shrinkLast_apply_of_lt m ρ x h]
  · rw [Pi.add_apply, shrinkLast_apply_of_not_lt m ρ (x + fun i => (k i : ℝ)) h, Pi.add_apply,
      shrinkLast_apply_of_not_lt m ρ x h, hk i (not_lt.1 h)]
    ring

/-- Shrinking the last `n - m` coordinates commutes with folding the first `m`. -/
theorem fold_preimage_shrinkLast (m : ℕ) (ρ : ℝ) (X : Set (Fin n → ℝ)) :
    fold m (shrinkLast n m ρ ⁻¹' X) = shrinkLast n m ρ ⁻¹' fold m X := by
  ext x
  simp only [fold, mem_ofPred_eq, mem_preimage]
  refine and_congr (forall_congr' fun i => imp_congr_right fun hi => ?_)
    (exists_congr fun k => and_congr_right fun hk => ?_)
  · rw [shrinkLast_apply_of_lt m ρ x hi]
  · rw [shrinkLast_add_int m ρ x k hk]

/-- The fibre of `ρ • X` over the last `n - m` coordinates is `ρ` times the fibre of
`shrinkLast n m ρ ⁻¹' X`. -/
theorem fiber_smul (m : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0) (X : Set (Fin n → ℝ))
    (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) :
    {y | glue m y z ∈ ρ • X} = ρ • {y | glue m y z ∈ shrinkLast n m ρ ⁻¹' X} := by
  have hglue : ∀ y : (i : {i : Fin n // (i : ℕ) < m}) → ℝ,
      shrinkLast n m ρ (glue m (ρ⁻¹ • y) z) = ρ⁻¹ • glue m y z := by
    intro y
    funext i
    by_cases h : (i : ℕ) < m
    · rw [shrinkLast_apply_of_lt m ρ _ h, glue_of_lt m (ρ⁻¹ • y) z h, Pi.smul_apply, Pi.smul_apply,
        glue_of_lt m y z h]
    · rw [shrinkLast_apply_of_not_lt m ρ _ h, glue_of_not_lt m (ρ⁻¹ • y) z h, Pi.smul_apply,
        glue_of_not_lt m y z h]
      simp [smul_eq_mul]
  ext y
  have h1 : (y ∈ {y | glue m y z ∈ ρ • X}) ↔ (ρ⁻¹ • glue m y z ∈ X) := by
    rw [mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ hρ]
  have h2 : (y ∈ ρ • {y | glue m y z ∈ shrinkLast n m ρ ⁻¹' X}) ↔
      (shrinkLast n m ρ (glue m (ρ⁻¹ • y) z) ∈ X) := by
    rw [mem_smul_set_iff_inv_smul_mem₀ hρ, mem_ofPred_eq, mem_preimage]
  rw [h1, h2, hglue]

/-- The glueing of the first block is affine in the first block, for coefficients summing to one. -/
theorem glue_combo (m : ℕ) (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) {a b : ℝ}
    (hab : a + b = 1) (y₁ y₂ : (i : {i : Fin n // (i : ℕ) < m}) → ℝ) :
    glue m (a • y₁ + b • y₂) z = a • glue m y₁ z + b • glue m y₂ z := by
  funext i
  by_cases h : (i : ℕ) < m
  · simp only [glue_of_lt m _ _ h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [glue_of_not_lt m _ _ h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show a * z ⟨i, h⟩ + b * z ⟨i, h⟩ = (a + b) * z ⟨i, h⟩ by ring, hab, one_mul]

/-- The fibre of a convex set over the last `n - m` coordinates is convex. -/
theorem convex_fiber {S : Set (Fin n → ℝ)} (hS : Convex ℝ S) (m : ℕ)
    (z : (i : {i : Fin n // ¬(i : ℕ) < m}) → ℝ) :
    Convex ℝ {y | glue m y z ∈ S} := by
  intro y hy y' hy' a b ha hb hab
  have h1 : glue m y z ∈ S := hy
  have h2 : glue m y' z ∈ S := hy'
  show glue m (a • y + b • y') z ∈ S
  rw [glue_combo m z hab y y']
  exact hS h1 h2 ha hb hab

/-- **Dilation.** Dilating a convex set by `ρ ≥ 1` multiplies the volume of its `m`-fold by at
least `ρ ^ (n - m)`. -/
theorem ofReal_pow_mul_volume_fold_le_volume_fold_smul {X : Set (Fin n → ℝ)}
    (hX : MeasurableSet X) (hXc : Convex ℝ X) (m : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ENNReal.ofReal (ρ ^ (n - m)) * volume (fold m X) ≤ volume (fold m (ρ • X)) := by
  have hρ0 : 0 < ρ := by linarith
  set X' := shrinkLast n m ρ ⁻¹' X with hX'def
  have hX' : MeasurableSet X' := (shrinkLast n m ρ).continuous_of_finiteDimensional.measurable hX
  have hvol : volume (fold m X') = ENNReal.ofReal (ρ ^ (n - m)) * volume (fold m X) := by
    rw [hX'def, fold_preimage_shrinkLast, Measure.addHaar_preimage_linearMap volume
      (by simp [det_shrinkLast, hρ0.ne']), det_shrinkLast, inv_pow, inv_inv,
      abs_of_pos (by positivity)]
  rw [← hvol]
  have hsplit := fun S : Set (Fin n → ℝ) => volume_eq_lintegral_fiber_glue (m := m) (S := S)
  rw [hsplit (fold m X') (measurableSet_fold m hX'),
    hsplit (fold m (ρ • X)) (measurableSet_fold m (hX.const_smul₀ ρ))]
  refine lintegral_mono fun z => ?_
  rw [fiber_fold, fiber_fold, fiber_smul m hρ0.ne']
  have hmeasfib : MeasurableSet {y | glue m y z ∈ X'} := by
    have h1 : {y | glue m y z ∈ X'} = {y | (split n m).symm (y, z) ∈ X'} := by
      ext y
      simp only [mem_ofPred_eq]
      rw [split_symm_eq_glue]
    rw [h1]
    exact (split n m).symm.measurable.comp measurable_prodMk_right hX'
  exact volume_foldPi_le_smul hmeasfib (convex_fiber (hXc.linear_preimage (shrinkLast n m ρ)) m z) hρ

/-! ### The chain of unfoldings and dilations -/

section Chain

/-- The chain of unfoldings and dilations: if `0 < t` and `g i ≤ t` for `i < m`, then the
`m`-fold of `t • C` has volume at least `(∏ i < m, g i) * t ^ (n - m) * vol C`. -/
theorem prod_mul_pow_mul_volume_le_volume_fold {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC : MeasurableSet C) (hCc : Convex ℝ C) (g : ℕ → ℝ) (hg0 : ∀ i < n, 0 < g i)
    (hg : ∀ i j, i ≤ j → j < n → g i ≤ g j)
    (hsep : ∀ j (hj : j < n), ∀ x ∈ g j • C, ∀ y ∈ g j • C,
      (∀ i, ∃ k : ℤ, x i - y i = k) → x ⟨j, hj⟩ = y ⟨j, hj⟩)
    {m : ℕ} (hm : m ≤ n) {t : ℝ} (ht : 0 < t) (hgt : ∀ i < m, g i ≤ t) :
    ENNReal.ofReal ((∏ i ∈ Finset.range m, g i) * t ^ (n - m)) * volume C ≤
      volume (fold m (t • C)) := by
  induction m generalizing t with
  | zero =>
    rw [fold_zero, Measure.addHaar_smul_of_nonneg volume ht.le, finrank_fin_fun]
    simp
  | succ m ih =>
    have hm' : m < n := hm
    have hs : 0 < g m := hg0 m hm'
    have h1 := ofReal_pow_mul_volume_fold_le_volume_fold_smul (X := g m • C)
      (hC.const_smul₀ (g m)) (hCc.smul (g m)) (m + 1)
      ((one_le_div hs).2 (hgt m (Nat.lt_succ_self m)))
    rw [smul_smul, div_mul_cancel₀ t hs.ne'] at h1
    have h2 := volume_fold_le_fold_succ (hC.const_smul₀ (g m)) hm' (hsep m hm')
    have h3 := ih hm'.le hs (fun i hi => hg i m hi.le hm')
    calc ENNReal.ofReal ((∏ i ∈ Finset.range (m + 1), g i) * t ^ (n - (m + 1))) * volume C
        = ENNReal.ofReal ((t / g m) ^ (n - (m + 1))) *
            (ENNReal.ofReal ((∏ i ∈ Finset.range m, g i) * g m ^ (n - m)) * volume C) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hpow : n - m = n - (m + 1) + 1 := by omega
          rw [Finset.prod_range_succ, div_pow, hpow, pow_succ]
          field_simp
      _ ≤ _ := (mul_le_mul_right (h3.trans h2) _).trans h1

/-- **Minkowski's second theorem for `ℤⁿ ⊆ ℝⁿ`**, in the form produced by the coordinates: if two
points of `g j • C` whose difference is an integer vector always have the same `j`-th coordinate,
then `g 0 ⋯ g (n - 1) · vol C ≤ 1`. -/
theorem prod_mul_volume_le_one {n : ℕ} {C : Set (Fin n → ℝ)} (hC : MeasurableSet C)
    (hCc : Convex ℝ C) (g : ℕ → ℝ) (hg0 : ∀ i < n, 0 < g i)
    (hg : ∀ i j, i ≤ j → j < n → g i ≤ g j)
    (hsep : ∀ j (hj : j < n), ∀ x ∈ g j • C, ∀ y ∈ g j • C,
      (∀ i, ∃ k : ℤ, x i - y i = k) → x ⟨j, hj⟩ = y ⟨j, hj⟩) :
    ENNReal.ofReal (∏ i ∈ Finset.range n, g i) * volume C ≤ 1 := by
  have ht : 0 < ∑ i ∈ Finset.range n, g i + 1 := by
    have h := Finset.sum_nonneg fun i (hi : i ∈ Finset.range n) => (hg0 i (by simpa using hi)).le
    linarith
  have hgt : ∀ i < n, g i ≤ ∑ i ∈ Finset.range n, g i + 1 := by
    intro i hi
    have h := Finset.single_le_sum
      (f := g) (fun j (hj : j ∈ Finset.range n) => (hg0 j (by simpa using hj)).le)
      (Finset.mem_range.2 hi)
    linarith
  have h := prod_mul_pow_mul_volume_le_volume_fold hC hCc g hg0 hg hsep le_rfl ht hgt
  have h' : ENNReal.ofReal (∏ i ∈ Finset.range n, g i) * volume C ≤
      volume (fold n ((∑ i ∈ Finset.range n, g i + 1) • C)) := by
    simpa using h
  exact h'.trans (volume_fold_le_one _)

/-- **Minkowski's second theorem for `ℤⁿ ⊆ ℝⁿ`**, with the data indexed by `Fin n`: for a
measurable convex `C`, positive reals `g` that are monotone, and such that two points of `g j • C`
whose difference is an integer vector agree in the `j`-th coordinate,
`(∏ j, g j) · vol C ≤ 1`. -/
theorem prod_mul_volume_le_one_fin {n : ℕ} {C : Set (Fin n → ℝ)} (hC : MeasurableSet C)
    (hCc : Convex ℝ C) (g : Fin n → ℝ) (hg0 : ∀ i, 0 < g i) (hg : Monotone g)
    (hsep : ∀ j, ∀ x ∈ g j • C, ∀ y ∈ g j • C,
      (∀ i, ∃ k : ℤ, x i - y i = k) → x j = y j) :
    ENNReal.ofReal (∏ i, g i) * volume C ≤ 1 := by
  let g' : ℕ → ℝ := fun i => if h : i < n then g ⟨i, h⟩ else 0
  have hprod : ∏ i ∈ Finset.range n, g' i = ∏ i, g i := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => by simp [g', i.isLt]
  rw [← hprod]
  refine prod_mul_volume_le_one hC hCc g' (fun i hi => ?_) (fun i j hij hj => ?_)
    fun j hj x hx y hy hxy => ?_
  · show 0 < (if h : i < n then g ⟨i, h⟩ else 0)
    rw [dif_pos hi]
    exact hg0 ⟨i, hi⟩
  · show (if h : i < n then g ⟨i, h⟩ else 0) ≤ (if h : j < n then g ⟨j, h⟩ else 0)
    rw [dif_pos (lt_of_le_of_lt hij hj), dif_pos hj]
    exact hg (Fin.mk_le_mk.2 hij)
  · have h1 : g' j = g ⟨j, hj⟩ := by
      show (if h : j < n then g ⟨j, h⟩ else 0) = g ⟨j, hj⟩
      rw [dif_pos hj]
    rw [h1] at hx hy
    exact hsep ⟨j, hj⟩ x hx y hy hxy

/-- **Minkowski's second theorem for `ℤⁿ ⊆ ℝⁿ`**, real-valued form. -/
theorem prod_mul_volumeReal_le_one {n : ℕ} {C : Set (Fin n → ℝ)} (hC : MeasurableSet C)
    (hCc : Convex ℝ C) (g : ℕ → ℝ) (hg0 : ∀ i < n, 0 < g i)
    (hg : ∀ i j, i ≤ j → j < n → g i ≤ g j)
    (hsep : ∀ j (hj : j < n), ∀ x ∈ g j • C, ∀ y ∈ g j • C,
      (∀ i, ∃ k : ℤ, x i - y i = k) → x ⟨j, hj⟩ = y ⟨j, hj⟩) :
    (∏ i ∈ Finset.range n, g i) * volume.real C ≤ 1 := by
  have h := ENNReal.toReal_mono (by simp) (prod_mul_volume_le_one hC hCc g hg0 hg hsep)
  rwa [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun i hi => (hg0 i (Finset.mem_range.1 hi)).le),
    ← measureReal_def] at h

end Chain


end FoldTwo

end Fold

end CountingOMinimal.Folding


/-! ### Axiom check -/

#print axioms CountingOMinimal.Folding.measurableSet_intSaturation
#print axioms CountingOMinimal.Folding.intSaturation_preimage_add
#print axioms CountingOMinimal.Folding.add_mem_vadd_iff
#print axioms CountingOMinimal.Folding.preimage_vadd_intSaturation
#print axioms CountingOMinimal.Folding.foldPi_eq_intSaturation_inter
#print axioms CountingOMinimal.Folding.measure_eq_tsum_inter_preimage_Ico
#print axioms CountingOMinimal.Folding.shrinkLast_apply
#print axioms CountingOMinimal.Folding.card_filter_not_lt
#print axioms CountingOMinimal.Folding.glue_combo
#print axioms CountingOMinimal.Folding.split_symm_eq_glue

#print axioms CountingOMinimal.Folding.volume_foldPi_preimage_add
#print axioms CountingOMinimal.Folding.volume_foldPi_le_smul
#print axioms CountingOMinimal.Folding.volume_eq_lintegral_fiber
#print axioms CountingOMinimal.Folding.measurableSet_fold
#print axioms CountingOMinimal.Folding.preimage_add_inter_subset_fold_succ
#print axioms CountingOMinimal.Folding.eq_of_add_smul_single_mem_fold
#print axioms CountingOMinimal.Folding.volume_fold_le_fold_succ
#print axioms CountingOMinimal.Folding.fiber_fold
#print axioms CountingOMinimal.Folding.det_shrinkLast
#print axioms CountingOMinimal.Folding.fold_preimage_shrinkLast
#print axioms CountingOMinimal.Folding.fiber_smul
#print axioms CountingOMinimal.Folding.convex_fiber
#print axioms CountingOMinimal.Folding.ofReal_pow_mul_volume_fold_le_volume_fold_smul
#print axioms CountingOMinimal.Folding.prod_mul_pow_mul_volume_le_volume_fold
#print axioms CountingOMinimal.Folding.prod_mul_volume_le_one
#print axioms CountingOMinimal.Folding.prod_mul_volume_le_one_fin
#print axioms CountingOMinimal.Folding.prod_mul_volumeReal_le_one
