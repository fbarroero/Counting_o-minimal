/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: `d = 2` from a coordinate Crofton inequality with uniformly bounded component multiplicities

Paper context: §5, Proposition 5.6, and Theorem 5.7 (Federer 3.2.27) in the paper.  This file gives a
second single-input reduction of the whole of `d = 2`, and it is worth more than that: the input is
the *upper half* of Federer's area inequality, which is what Lemma 5.8 needs anyway.

**CORRECTION (swarm `smxfw6llt`).  `CoordinateComponentProjectionBound` as stated below is FALSE:**
`Extras/Counterexamples/Section5/CroftonCounterexample.lean` proves `¬ CoordinateComponentProjectionBound`, using a `ℚ²`-orbit
selector in the unit square — it is `IsJRectifiableModuloNull` at 2 (every *bounded* set is
`IsJRectifiable` in its own dimension, since `IsJRectifiable` asks for no measurability of the domain),
has `H² ≠ 0`, and yet both coordinate-multiplicity integrals vanish.  So the chain below is a sound
implication from a false hypothesis and is **not** a route to anything.  The repaired statements are in
`Extras/Supplements/Section5/MinimalCrofton.lean`: the inequality for bounded **definable** sets (or only for scalar graphs
over two-cells), which does imply Proposition 5.6 at `d = 2`; definability is essential, since it
excludes the null sets that break the unrestricted form.

* `CoordinateComponentProjectionBound`: for every set `A` that is `IsJRectifiableModuloNull` at
  dimension 2 — **FALSE, see the correction above**,
  `H n 2 A ≤ ∑_{I : Fin 2 ↪ Fin n} ∫⁻ y, componentMultiplicity A I y`,
  where `componentMultiplicity A I y` is the number of connected components of the coordinate fibre
  `A ∩ π_I⁻¹ y`;
* `componentMultiplicity_eq_encard_of_finite` — on finite fibres the component count is the ordinary
  cardinality, so for `H²`-a.e. fibre (which is finite for a `2`-rectifiable `A`) the input is
  exactly Federer's multiplicity integral;
* and, **unconditionally for every bounded definable `A`**: the fibre families are definable, the
  component multiplicities are *uniformly bounded* (`exists_componentMultiplicity_bound`, from the
  unconditional cell decomposition — i.e. Corollary 3.13), each integral is finite
  (`lintegral_componentMultiplicity_ne_top`) and so is the sum
  (`coordinateMultiplicitySum_ne_top`).

Consequently `H_ne_top_of_coordinateComponentProjectionBound` gives `H n 2 A ≠ ⊤` for every bounded
definable `A` of dimension `≤ 2`, and the chain
`boundedGraphCellTwoExactMeasureFinite_of_coordinateComponentProjectionBound`,
`boundedCellTwoExactMeasureFinite_of_coordinateComponentProjectionBound`,
`proposition_5_6_dimension_two_of_coordinateComponentProjectionBound` gives **Proposition 5.6 at
`d = 2`**.

Not proved here: the Crofton inequality itself.  Note what a proof would need: the ordinary
area/Crofton formula for rectifiable sets at dimension 2, plus the argument that the exceptional
fibres (where the fibre is infinite) form a null set of parameters — which is why the component
regularisation agrees with the point multiplicity almost everywhere.

Provenance: swarm `smxfd0g23`, member m4; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.TwoDimAssembly
import CountingOMinimal.Section3.CR.Main

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Retain two coordinates of a point. -/
def coordinateProjection {n : ℕ} (I : Fin 2 ↪ Fin n) (x : Space n) : Space 2 :=
  fun k => x (I k)

/-- The fiber of a definable set over a two-coordinate projection. -/
def coordinateSlice {n : ℕ} (A : Set (Space n)) (I : Fin 2 ↪ Fin n)
    (y : Space 2) : Set (Space n) :=
  {x | x ∈ A ∧ coordinateProjection I x = y}

/-- Point multiplicity when the fiber is finite, regularized by the number of
connected components otherwise. -/
def componentMultiplicity {n : ℕ} (A : Set (Space n)) (I : Fin 2 ↪ Fin n)
    (y : Space 2) : ℝ≥0∞ :=
  (ENat.card (ConnectedComponents ↥(coordinateSlice A I y)) : ℝ≥0∞)

/-- On a finite fiber the regularized multiplicity is exactly the ordinary
counting multiplicity. -/
lemma componentMultiplicity_eq_encard_of_finite {n : ℕ} {A : Set (Space n)}
    (I : Fin 2 ↪ Fin n) {y : Space 2} (hy : (coordinateSlice A I y).Finite) :
    componentMultiplicity A I y = (coordinateSlice A I y).encard := by
  unfold componentMultiplicity
  rw [encard_connectedComponents_of_finite hy]

/-- The sole geometric input: the coordinate form of the integral-geometric
(Crofton) upper bound, summed over ordered coordinate pairs. -/
def CoordinateComponentProjectionBound : Prop :=
  ∀ {n : ℕ} (A : Set (Space n)), IsJRectifiableModuloNull A 2 →
    H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y

/-- The definable family whose fibers are `coordinateSlice`s. -/
def coordinateFiberFamily {n : ℕ} (A : Set (Space n)) (I : Fin 2 ↪ Fin n) :
    Set (Space (2 + n)) :=
  {p | snd p ∈ A ∧ coordinateProjection I (snd p) = fst p}

lemma fiber_coordinateFiberFamily {n : ℕ} (A : Set (Space n)) (I : Fin 2 ↪ Fin n)
    (y : Space 2) :
    fiber (coordinateFiberFamily A I) y = coordinateSlice A I y := by
  ext x
  simp [coordinateFiberFamily, coordinateSlice]

lemma definable_snd_mem (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hA : S.Definable n A) : S.Definable (2 + n) {p | snd p ∈ A} := by
  have h₁ := S.definable_snoc n hA
  have h₂ := S.definable_snoc (n + 1) h₁
  have h₃ := S.definable_spaceCast (Nat.add_comm n 2) h₂
  convert h₃ using 1
  ext p
  simp only [Set.mem_setOf_eq]
  apply iff_of_eq (congrArg (fun x : Space n => x ∈ A) ?_)
  funext i
  apply congrArg p
  apply Fin.ext
  simp [Fin.natAdd, Fin.succ, Nat.add_comm]
  omega

lemma definable_coordinateProjection_eq_fst (S : OMinStructure) {n : ℕ}
    (I : Fin 2 ↪ Fin n) :
    S.Definable (2 + n) {p | coordinateProjection I (snd p) = fst p} := by
  let E : Fin 2 → Set (Space (2 + n)) := fun k =>
    {p | p (Fin.natAdd 2 (I k)) = p (Fin.castAdd n k)}
  have hE : S.Definable (2 + n) (⋂ k, E k) := by
    simpa using definable_biInter S (Finset.univ : Finset (Fin 2)) E
      (fun k _ => S.definable_eq (2 + n) (Fin.natAdd 2 (I k)) (Fin.castAdd n k))
  convert hE using 1
  ext p
  simp [E, coordinateProjection, snd, fst, funext_iff]

lemma definable_coordinateFiberFamily (S : OMinStructure) {n : ℕ}
    {A : Set (Space n)} (hA : S.Definable n A) (I : Fin 2 ↪ Fin n) :
    S.Definable (2 + n) (coordinateFiberFamily A I) := by
  have hbase := definable_snd_mem S hA
  have heq := definable_coordinateProjection_eq_fst S I
  exact S.definable_inter hbase heq

/-- Unconditional uniform component bound for every coordinate-projection fiber. -/
lemma exists_componentMultiplicity_bound (S : OMinStructure) {n : ℕ} (hn : 0 < n)
    {A : Set (Space n)} (hA : S.Definable n A) (I : Fin 2 ↪ Fin n) :
    ∃ M : ℕ, ∀ y, componentMultiplicity A I y ≤ M := by
  obtain ⟨M, hM⟩ := corollary_3_13_gen (S := S)
    theorem36Hypothesis_unconditional hn (definable_coordinateFiberFamily S hA I)
  refine ⟨M, fun y => ?_⟩
  have hbound := ENat.toENNReal_mono (hM y).2
  rw [componentMultiplicity, ← fiber_coordinateFiberFamily A I y]
  exact hbound

lemma componentMultiplicity_eq_zero_of_notMem {n : ℕ} {A : Set (Space n)}
    (I : Fin 2 ↪ Fin n) {y : Space 2} (hy : y ∉ coordinateProjection I '' A) :
    componentMultiplicity A I y = 0 := by
  have hempty : coordinateSlice A I y = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact hy ⟨x, hx.1, hx.2⟩
  unfold componentMultiplicity
  apply ENat.toENNReal_eq_zero.2
  rw [hempty, ENat.card_eq_zero_iff_empty, ConnectedComponents.isEmpty_iff_isEmpty]
  infer_instance

lemma lipschitzWith_coordinateProjection {n : ℕ} (I : Fin 2 ↪ Fin n) :
    LipschitzWith 1 (coordinateProjection I) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  simp only [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).2 (fun k => dist_le_pi_dist x z (I k))

lemma lintegral_componentMultiplicity_le (S : OMinStructure) {n : ℕ} (hn : 0 < n)
    {A : Set (Space n)} (hA : S.Definable n A) (I : Fin 2 ↪ Fin n) :
    ∃ M : ℕ, (∫⁻ y, componentMultiplicity A I y) ≤
      M * volume (coordinateProjection I '' A) := by
  obtain ⟨M, hM⟩ := exists_componentMultiplicity_bound S hn hA I
  refine ⟨M, ?_⟩
  calc
    (∫⁻ y, componentMultiplicity A I y) ≤
        ∫⁻ y, (coordinateProjection I '' A).indicator (fun _ => (M : ℝ≥0∞)) y := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ coordinateProjection I '' A
      · simpa [Set.indicator_of_mem hy] using hM y
      · simp [Set.indicator_of_notMem hy, componentMultiplicity_eq_zero_of_notMem I hy]
    _ ≤ M * volume (coordinateProjection I '' A) :=
      lintegral_indicator_const_le _ _

lemma lintegral_componentMultiplicity_ne_top (S : OMinStructure) {n : ℕ} (hn : 0 < n)
    {A : Set (Space n)} (hA : S.Definable n A) (hbdd : IsBounded A)
    (I : Fin 2 ↪ Fin n) : (∫⁻ y, componentMultiplicity A I y) ≠ ⊤ := by
  obtain ⟨M, hle⟩ := lintegral_componentMultiplicity_le S hn hA I
  have himage : IsBounded (coordinateProjection I '' A) :=
    (lipschitzWith_coordinateProjection I).isBounded_image hbdd
  have hvol : volume (coordinateProjection I '' A) ≠ ⊤ := himage.measure_lt_top.ne
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hvol) hle

/-- All projected-area integrals, and their finite sum, are finite for a bounded
definable set. This is the entire o-minimal side of the reduction. -/
lemma coordinateMultiplicitySum_ne_top (S : OMinStructure) {n : ℕ} (hn : 0 < n)
    {A : Set (Space n)} (hA : S.Definable n A) (hbdd : IsBounded A) :
    (∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y) ≠ ⊤ := by
  apply ENNReal.sum_ne_top.2
  intro I _
  exact lintegral_componentMultiplicity_ne_top S hn hA hbdd I

/-- A bounded definable two-rectifiable set has finite `H²`, assuming only the
explicit coordinate integral-geometric inequality. -/
theorem H_ne_top_of_coordinateComponentProjectionBound
    (hcrofton : CoordinateComponentProjectionBound) (S : OMinStructure)
    {n : ℕ} (hn : 0 < n) {A : Set (Space n)} (hA : S.Definable n A)
    (hbdd : IsBounded A) (hrect : IsJRectifiableModuloNull A 2) : H n 2 A ≠ ⊤ := by
  exact ne_top_of_le_ne_top (coordinateMultiplicitySum_ne_top S hn hA hbdd)
    (hcrofton A hrect)

/-- The exact remaining graph-over-a-curved-cell shape follows from the named
coordinate projection inequality alone. -/
theorem boundedGraphCellTwoExactMeasureFinite_of_coordinateComponentProjectionBound
    (hcrofton : CoordinateComponentProjectionBound) (S : OMinStructure) :
    BoundedGraphCellTwoExactMeasureFinite S := by
  intro n X F hX hFc hFd hbdd
  apply H_ne_top_of_coordinateComponentProjectionBound hcrofton S (n := n + 1)
    (by omega) hFd hbdd
  exact isJRectifiableModuloNull_cell_two S (IsCell.graph hX hFc hFd)

/-- The coordinate projection inequality is sufficient for all bounded 2-cells. -/
theorem boundedCellTwoExactMeasureFinite_of_coordinateComponentProjectionBound
    (hcrofton : CoordinateComponentProjectionBound) (S : OMinStructure) :
    BoundedCellTwoExactMeasureFinite S :=
  boundedCellTwoExactMeasureFinite_of_graph S
    (boundedGraphCellTwoExactMeasureFinite_of_coordinateComponentProjectionBound hcrofton S)

/-- Proposition 5.6 at `d = 2` from the single named geometric input. -/
theorem proposition_5_6_dimension_two_of_coordinateComponentProjectionBound
    (hcrofton : CoordinateComponentProjectionBound) (S : OMinStructure)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : IsBounded A) (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_dimension_two_of_cellMeasureFinite S
    (boundedCellTwoExactMeasureFinite_of_coordinateComponentProjectionBound hcrofton S)
    hdef hbdd hdim

#print axioms CoordinateComponentProjectionBound
#print axioms componentMultiplicity_eq_encard_of_finite
#print axioms definable_coordinateFiberFamily
#print axioms exists_componentMultiplicity_bound
#print axioms lintegral_componentMultiplicity_ne_top
#print axioms coordinateMultiplicitySum_ne_top
#print axioms H_ne_top_of_coordinateComponentProjectionBound
#print axioms boundedGraphCellTwoExactMeasureFinite_of_coordinateComponentProjectionBound
#print axioms boundedCellTwoExactMeasureFinite_of_coordinateComponentProjectionBound
#print axioms proposition_5_6_dimension_two_of_coordinateComponentProjectionBound

end

end CountingOMinimal.CroftonFiniteness
