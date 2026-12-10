/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5, measurement layer: Hausdorff-nullity and union plumbing for Definition 5.5

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
IMRN 2014, §5 (p. 4948).

`IsHJRctifiable A j` (Definition 5.5, `Basic.lean`) asks for countably many `j`-rectifiable
sets covering `A` up to `H^j`-null sets, and for `H^j A ≠ ⊤`.  This file proves the
measure-theoretic facts that every proof of Proposition 5.6 uses; none of them depends on
o-minimality, on cells or on Pila--Wilkie:

* `H_apply` — `H n j` evaluated on an arbitrary (not assumed measurable) set is the Euclidean
  Hausdorff measure of its image in `EuclideanSpace ℝ (Fin n)`;
* `IsJRectifiable.measure_ne_top` — a Lipschitz image of a bounded set has finite
  `j`-dimensional Hausdorff measure, so the `H^j A ≠ ⊤` clause of Definition 5.5 is free as
  soon as `A` is a *single* Lipschitz piece;
* `IsJRectifiable.higher_measure_eq_zero`, `IsHJRctifiable.higher_measure_eq_zero` — a
  `(H^j,j)`-rectifiable set is `H^k`-null for every `k > j`;
* closure of `IsHJRctifiable` under null sets and under finite and countable unions;
* `H_ne_top_of_isBounded`, `isHJRctifiable_top_of_isBounded` — every bounded `A ⊆ ℝⁿ` is
  `(H^n,n)`-rectifiable, the identity being a Lipschitz parametrization of `A` by itself.

The reduction of Proposition 5.6 to its remaining geometric input is in
`Section5/Reduction.lean`.
-/
import CountingOMinimal.Basic

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Evaluate the transported Euclidean Hausdorff measure on an arbitrary set. -/
theorem H_apply (n j : ℕ) (A : Set (Space n)) :
    H n j A = MeasureTheory.Measure.euclideanHausdorffMeasure j
      (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [H]
  change (Measure.map (MeasurableEquiv.toLp 2 (Space n)).symm
    (MeasureTheory.Measure.euclideanHausdorffMeasure j : Measure (EuclideanSpace ℝ (Fin n)))) A = _
  rw [MeasurableEquiv.map_apply]
  congr 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x, hx, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    simpa using ha

/-- Nullity passes upwards through Hausdorff dimensions. -/
theorem measure_eq_zero_of_lt {n e j : ℕ} {A : Set (Space n)}
    (hA : H n e A = 0) (hej : e < j) : H n j A = 0 := by
  rw [H_apply]
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top hej
    (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) with hzero | htop
  · exact hzero
  · have htop' : H n e A = ⊤ := (H_apply n e A).trans htop
    rw [hA] at htop'
    exact (ENNReal.zero_ne_top htop').elim

/-- A `j`-rectifiable set has finite `j`-dimensional Hausdorff measure: the domain `B` is
bounded, so it has finite `j`-dimensional Hausdorff measure (that is volume in `ℝ^j`), and a
Lipschitz map can only multiply it by the Lipschitz constant to the power `j`. -/
theorem IsJRectifiable.measure_ne_top {n j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A j) : H n j A ≠ ⊤ := by
  obtain ⟨B, L, f, hBbdd, hf, rfl⟩ := hA
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let BE : Set (EuclideanSpace ℝ (Fin j)) := eDom.symm '' B
  let fE : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n) :=
    fun x => eCod.symm (f (eDom x))
  have hmaps : MapsTo eDom BE B := by
    rintro x ⟨b, hb, rfl⟩
    simpa [BE] using hb
  have hfcomp : LipschitzOnWith
      (L * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ] Space j)‖₊) (f ∘ eDom) BE :=
    hf.comp eDom.lipschitzWith.lipschitzOnWith hmaps
  have hfE : LipschitzOnWith
      (‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
        (L * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ] Space j)‖₊)) fE BE :=
    eCod.symm.lipschitzWith.comp_lipschitzOnWith hfcomp
  have hBE : Bornology.IsBounded BE := eDom.symm.lipschitzWith.isBounded_image hBbdd
  have hdom : (μH[(j : ℝ)] : Measure (EuclideanSpace ℝ (Fin j))) BE ≠ ⊤ := by
    simpa using (hBE.measure_lt_top (μ :=
      (μH[Module.finrank ℝ (EuclideanSpace ℝ (Fin j))] :
        Measure (EuclideanSpace ℝ (Fin j))))).ne
  have hle := hfE.hausdorffMeasure_image_le (d := (j : ℝ)) (by positivity)
  have himg : (μH[(j : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (fE '' BE) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ?_ hle
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)) hdom
  rw [H_apply]
  have himage : (WithLp.toLp 2 '' (f '' B) : Set (EuclideanSpace ℝ (Fin n))) = fE '' BE := by
    simp only [BE, fE, image_image]
    congr 1
  rw [himage, MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    smul_apply, ENNReal.smul_def]
  exact ENNReal.mul_ne_top (by simp) himg

/-- A single `j`-rectifiable piece is `(H^j,j)`-rectifiable: the null-set clauses hold with
the piece itself as the only member of the family. -/
theorem IsJRectifiable.isHJRctifiable {n j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A j) : IsHJRctifiable A j := by
  refine ⟨{A}, countable_singleton A, ?_, ?_, ?_, hA.measure_ne_top⟩
  · intro B hB
    rw [mem_singleton_iff] at hB
    rw [hB]
    exact hA
  · simp
  · simp

/-- A `j`-rectifiable set is null in every larger Hausdorff dimension. -/
theorem IsJRectifiable.higher_measure_eq_zero {n e j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A e) (hej : e < j) : H n j A = 0 := by
  obtain ⟨B, L, f, hBbdd, hf, rfl⟩ := hA
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin e => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let BE : Set (EuclideanSpace ℝ (Fin e)) := eDom.symm '' B
  let fE : EuclideanSpace ℝ (Fin e) → EuclideanSpace ℝ (Fin n) :=
    fun x => eCod.symm (f (eDom x))
  have hmaps : MapsTo eDom BE B := by
    rintro x ⟨b, hb, rfl⟩
    simpa [BE] using hb
  have hfcomp : LipschitzOnWith
      (L * ‖(eDom : EuclideanSpace ℝ (Fin e) →L[ℝ] Space e)‖₊) (f ∘ eDom) BE :=
    hf.comp eDom.lipschitzWith.lipschitzOnWith hmaps
  have hfE : LipschitzOnWith
      (‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
        (L * ‖(eDom : EuclideanSpace ℝ (Fin e) →L[ℝ] Space e)‖₊)) fE BE :=
    eCod.symm.lipschitzWith.comp_lipschitzOnWith hfcomp
  have hdim : dimH (fE '' BE) ≤ (e : ℝ≥0∞) := hfE.dimH_image_le.trans (by
    calc
      dimH BE ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin e))) := dimH_mono (subset_univ _)
      _ = (e : ℝ≥0∞) := by simp [Real.dimH_univ_eq_finrank])
  have hej' : (e : ℝ≥0∞) < (j : ℝ≥0) := by exact_mod_cast hej
  have hraw : (μH[(j : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (fE '' BE) = 0 := by
    apply hausdorffMeasure_of_dimH_lt (d := (j : ℝ≥0))
    exact hdim.trans_lt hej'
  have hnorm : MeasureTheory.Measure.euclideanHausdorffMeasure j (fE '' BE) = 0 := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def, smul_apply, hraw]
    simp
  rw [H_apply]
  have himage : (WithLp.toLp 2 '' (f '' B) : Set (EuclideanSpace ℝ (Fin n))) = fE '' BE := by
    simp only [BE, fE, image_image]
    congr 1
  rw [himage, hnorm]

/-- `(H^e,e)`-rectifiability forces nullity in every larger Hausdorff dimension. -/
theorem IsHJRctifiable.higher_measure_eq_zero {n e j : ℕ} {A : Set (Space n)}
    (hA : IsHJRctifiable A e) (hej : e < j) : H n j A = 0 := by
  obtain ⟨T, hTc, hTrect, hAT, _hTA, _hfin⟩ := hA
  have hT : H n j (⋃₀ T) = 0 :=
    (measure_sUnion_null_iff hTc).2 fun C hC => (hTrect C hC).higher_measure_eq_zero hej
  have hdiff : H n j (A \ ⋃₀ T) = 0 := measure_eq_zero_of_lt hAT hej
  apply measure_mono_null ?_ (measure_union_null hdiff hT)
  intro x hx
  by_cases hxT : x ∈ ⋃₀ T
  · exact Or.inr hxT
  · exact Or.inl ⟨hx, hxT⟩

/-- Every bounded subset of `Space n` has finite `n`-dimensional Hausdorff measure: on
`ℝⁿ` the Euclidean Hausdorff measure `H^n` is Lebesgue measure. -/
theorem H_ne_top_of_isBounded {n : ℕ} {A : Set (Space n)}
    (hA : Bornology.IsBounded A) : H n n A ≠ ⊤ := by
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hbE : Bornology.IsBounded
      (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) := by
    change Bornology.IsBounded (eCod.symm '' A)
    exact eCod.symm.lipschitzWith.isBounded_image hA
  have hvol : (MeasureTheory.Measure.euclideanHausdorffMeasure n :
      Measure (EuclideanSpace ℝ (Fin n))) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      (V := EuclideanSpace ℝ (Fin n)))
  rw [H_apply, hvol]
  exact hbE.measure_lt_top.ne

/-- The identity rectifies a bounded set in its own ambient dimension. -/
theorem isJRectifiable_of_isBounded {n : ℕ} {A : Set (Space n)}
    (hA : Bornology.IsBounded A) : IsJRectifiable A n :=
  ⟨A, 1, id, hA, LipschitzWith.id.lipschitzOnWith, image_id A⟩

/-- Top-dimensional rectifiability is unconditional, for every bounded set. -/
theorem isHJRctifiable_top_of_isBounded {n : ℕ} {A : Set (Space n)}
    (hA : Bornology.IsBounded A) : IsHJRctifiable A n :=
  (isJRectifiable_of_isBounded hA).isHJRctifiable

/-- A null set is rectifiable with the empty countable family. -/
theorem isHJRctifiable_of_measure_eq_zero {n j : ℕ} {A : Set (Space n)}
    (hA : H n j A = 0) : IsHJRctifiable A j := by
  refine ⟨∅, Set.countable_empty, ?_, ?_, ?_, ?_⟩
  · intro B hB
    simp at hB
  · simpa using hA
  · simp
  · simp [hA]

/-- The `(H^j,j)`-rectifiable sets are closed under finite unions. -/
theorem IsHJRctifiable.union {n j : ℕ} {A B : Set (Space n)}
    (hA : IsHJRctifiable A j) (hB : IsHJRctifiable B j) : IsHJRctifiable (A ∪ B) j := by
  obtain ⟨T, hTc, hTrect, hAT, hTA, hAfin⟩ := hA
  obtain ⟨U, hUc, hUrect, hBU, hUB, hBfin⟩ := hB
  refine ⟨T ∪ U, hTc.union hUc, ?_, ?_, ?_, ?_⟩
  · intro C hC
    rcases hC with hC | hC
    · exact hTrect C hC
    · exact hUrect C hC
  · rw [sUnion_union]
    apply measure_mono_null ?_ (measure_union_null hAT hBU)
    intro x hx
    rcases hx.1 with hxA | hxB
    · exact Or.inl ⟨hxA, fun hxt => hx.2 (Or.inl hxt)⟩
    · exact Or.inr ⟨hxB, fun hxu => hx.2 (Or.inr hxu)⟩
  · rw [sUnion_union]
    apply measure_mono_null ?_ (measure_union_null hTA hUB)
    intro x hx
    rcases hx.1 with hxT | hxU
    · exact Or.inl ⟨hxT, fun hxA => hx.2 (Or.inl hxA)⟩
    · exact Or.inr ⟨hxU, fun hxB => hx.2 (Or.inr hxB)⟩
  · exact measure_union_ne_top hAfin hBfin

/-- Countable-union closure, with the necessary finiteness hypothesis on the total union. -/
theorem isHJRctifiable_iUnion {n j : ℕ} {ι : Type*} [Countable ι]
    (A : ι → Set (Space n)) (hA : ∀ i, IsHJRctifiable (A i) j)
    (hfin : H n j (⋃ i, A i) ≠ ⊤) : IsHJRctifiable (⋃ i, A i) j := by
  classical
  choose T hTc hTrect hAT hTA _hAfin using hA
  refine ⟨⋃ i, T i, countable_iUnion hTc, ?_, ?_, ?_, hfin⟩
  · intro C hC
    obtain ⟨i, hi⟩ := mem_iUnion.1 hC
    exact hTrect i C hi
  · rw [sUnion_iUnion]
    apply measure_mono_null ?_ (measure_iUnion_null hAT)
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx.1
    refine mem_iUnion.2 ⟨i, ?_⟩
    exact ⟨hxi, fun hxT => hx.2 (subset_iUnion (fun i => ⋃₀ T i) i hxT)⟩
  · rw [sUnion_iUnion]
    apply measure_mono_null ?_ (measure_iUnion_null hTA)
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx.1
    refine mem_iUnion.2 ⟨i, ?_⟩
    exact ⟨hxi, fun hxA => hx.2 (subset_iUnion A i hxA)⟩

/-- Finite `sUnion` version of `IsHJRctifiable.union`. -/
theorem isHJRctifiable_sUnion_finset {n j : ℕ} (D : Finset (Set (Space n)))
    (hD : ∀ A ∈ D, IsHJRctifiable A j) : IsHJRctifiable (⋃₀ (D : Set (Set (Space n)))) j := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      simpa using isHJRctifiable_of_measure_eq_zero (n := n) (j := j)
        (A := (∅ : Set (Space n))) (measure_empty (μ := H n j))
  | @insert A D hAD ih =>
      rw [Finset.coe_insert, sUnion_insert]
      exact (hD A (Finset.mem_insert_self A D)).union
        (ih fun B hB => hD B (Finset.mem_insert_of_mem hB))

/-- A *finite* exact cover by `j`-rectifiable sets gives `(H^j,j)`-rectifiability, including
the finite-measure clause.  Finiteness of the index family is essential here: countably many
finite pieces need not have summable measures. -/
theorem isHJRctifiable_of_finite_exact_cover {n j : ℕ} {A : Set (Space n)}
    {T : Set (Set (Space n))} (hTf : T.Finite)
    (hrect : ∀ B ∈ T, IsJRectifiable B j) (hAT : A = ⋃₀ T) : IsHJRctifiable A j := by
  have hfin : H n j A ≠ ⊤ := by
    rw [hAT, sUnion_eq_biUnion]
    exact measure_biUnion_ne_top hTf fun B hB => IsJRectifiable.measure_ne_top (hrect B hB)
  refine ⟨T, hTf.countable, hrect, ?_, ?_, hfin⟩ <;> rw [hAT] <;> simp

end

end CountingOMinimal
