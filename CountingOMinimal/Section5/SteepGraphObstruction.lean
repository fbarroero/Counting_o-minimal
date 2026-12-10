/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: a graph's measure is not bounded by a constant times its base's measure

Paper context: §5, Proposition 5.6, statement (G) of `Section5/GraphBandAssembly.lean` — and a
correction to the coordinator's brief.

It is tempting to hope that `H^d (graph of f over X) ≤ C · H^d X` with a constant independent of `f`.
**That is false**, even with `f` bounded: the steep graph.

* `H_steepBase` — the base has `H 1 1 = ofReal (1/N)`;
* `one_le_H_steepGraph` — the graph over it has `H 2 1 ≥ 1`, via the last-coordinate projection;
* `no_finite_heightOnly_graph_measure_multiplier` — hence there is **no** `C ≠ ⊤` with
  `H 2 1 (steepGraph N) ≤ C · H 1 1 (steepBase N)` for all `N`;
* and the witness is definable in every structure (`definable_steepGraph`, `definable_steepBase`),
  semialgebraic, bounded, of the right dimension — so this is not an artefact of a pathological
  function but a property of legitimately definable geometry.

So any proof of (G) must either be **additive** in the base measure (an oscillation term is
unavoidable), or use the derivative/Jacobian of `f` (as `Section5/GeneralGraphFiniteness.lean` does in
codimension one), or a covering argument that tracks the oscillation — but not a bare multiplicative
comparison with `H^d X`.

Provenance: swarm `smxg3lrvs`, member m2; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section3.DimCell
import CountingOMinimal.Section5.Measure
import CountingOMinimal.Section5.MeasureNormalization

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

/-- The short base interval `[0, 1/N]`, embedded in `Space 1`. -/
def steepBase (N : ℕ) : Set (Space 1) :=
  {x | x 0 ∈ Set.Icc 0 (N : ℝ)⁻¹}

/-- The graph of `x ↦ N*x` over `steepBase N`. -/
def steepGraph (N : ℕ) : Set (Space 2) :=
  {p | init p ∈ steepBase N ∧ lastCoord p = (N : ℝ) * (init p) 0}

/-- The base is a coordinate interval. -/
theorem steepBase_eq_Icc (N : ℕ) :
    steepBase N = Set.Icc (0 : Space 1) (fun _ => (N : ℝ)⁻¹) := by
  ext x
  simp only [steepBase, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun i => by simpa [Fin.eq_zero i] using h0,
      fun i => by simpa [Fin.eq_zero i] using h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0 0, h1 0⟩

/-- Exact one-dimensional measure of the base. -/
theorem H_steepBase (N : ℕ) :
    H 1 1 (steepBase N) = ENNReal.ofReal (N : ℝ)⁻¹ := by
  rw [steepBase_eq_Icc, H_card_eq_volume_proved, Real.volume_Icc_pi]
  simp

private lemma semialgebraic_inter {n : ℕ} {A B : Set (Space n)}
    (hA : IsSemialgebraic n A) (hB : IsSemialgebraic n B) :
    IsSemialgebraic n (A ∩ B) := by
  rw [show A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ by ext; simp]
  exact IsSemialgebraic.compl (IsSemialgebraic.union hA.compl hB.compl)

/-- The short base interval is semialgebraic. -/
theorem isSemialgebraic_steepBase (N : ℕ) : IsSemialgebraic 1 (steepBase N) := by
  have h0 : IsSemialgebraic 1 {x : Space 1 | 0 ≤ x 0} := by
    convert (IsSemialgebraic.compl
      (IsSemialgebraic.lt (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ))) using 1
    ext x
    simp
  have h1 : IsSemialgebraic 1 {x : Space 1 | x 0 ≤ (N : ℝ)⁻¹} := by
    convert (IsSemialgebraic.compl (IsSemialgebraic.lt
      (MvPolynomial.C (N : ℝ)⁻¹ - MvPolynomial.X (0 : Fin 1) :
        MvPolynomial (Fin 1) ℝ))) using 1
    ext x
    simp
  exact semialgebraic_inter h0 h1

/-- The steep graph is semialgebraic for every natural slope. -/
theorem isSemialgebraic_steepGraph (N : ℕ) : IsSemialgebraic 2 (steepGraph N) := by
  have h0 : IsSemialgebraic 2 {p : Space 2 | 0 ≤ (init p) 0} := by
    convert (IsSemialgebraic.compl
      (IsSemialgebraic.lt (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ))) using 1
    ext p
    simp [init]
  have h1 : IsSemialgebraic 2 {p : Space 2 | (init p) 0 ≤ (N : ℝ)⁻¹} := by
    convert (IsSemialgebraic.compl (IsSemialgebraic.lt
      (MvPolynomial.C (N : ℝ)⁻¹ - MvPolynomial.X (0 : Fin 2) :
        MvPolynomial (Fin 2) ℝ))) using 1
    ext p
    simp [init]
  have hEq : IsSemialgebraic 2 {p : Space 2 | lastCoord p = (N : ℝ) * (init p) 0} := by
    convert (IsSemialgebraic.zero
      (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (N : ℝ) * MvPolynomial.X (0 : Fin 2) :
        MvPolynomial (Fin 2) ℝ)) using 1
    ext p
    simp [init, lastCoord, sub_eq_zero]
  convert semialgebraic_inter h0 (semialgebraic_inter h1 hEq) using 1
  ext p
  simp [steepGraph, steepBase, and_assoc]

/-- The bases are definable in every abstract o-minimal structure. -/
theorem definable_steepBase (S : OMinStructure) (N : ℕ) : S.Definable 1 (steepBase N) :=
  S.semialgebraic 1 (isSemialgebraic_steepBase N)

/-- In particular the examples are definable in every abstract o-minimal structure. -/
theorem definable_steepGraph (S : OMinStructure) (N : ℕ) : S.Definable 2 (steepGraph N) :=
  S.semialgebraic 2 (isSemialgebraic_steepGraph N)

/-- Every point of the graph has last coordinate between zero and one. -/
theorem steepGraph_height {N : ℕ} (hN : 0 < N) {p : Space 2}
    (hp : p ∈ steepGraph N) : lastCoord p ∈ Set.Icc 0 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : (init p) 0 ∈ Set.Icc 0 (N : ℝ)⁻¹ := hp.1
  rw [hp.2]
  constructor
  · exact mul_nonneg hNr.le hx.1
  · calc
      (N : ℝ) * (init p) 0 ≤ (N : ℝ) * (N : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hx.2 hNr.le
      _ = 1 := mul_inv_cancel₀ hNr.ne'

/-- The steep graph is bounded. -/
theorem isBounded_steepGraph {N : ℕ} (hN : 0 < N) :
    Bornology.IsBounded (steepGraph N) := by
  apply (Metric.isBounded_Icc (0 : Space 2)
    (fun _ => max (N : ℝ)⁻¹ 1)).subset
  intro p hp
  have hx : (init p) 0 ∈ Set.Icc 0 (N : ℝ)⁻¹ := hp.1
  have hy : lastCoord p ∈ Set.Icc 0 1 := steepGraph_height hN hp
  constructor
  · intro i
    fin_cases i
    · exact hx.1
    · exact hy.1
  · intro i
    fin_cases i
    · exact hx.2.trans (le_max_left _ _)
    · exact hy.2.trans (le_max_right _ _)

/-- The base has the expected geometric dimension one. -/
theorem dim_steepBase (S : OMinStructure) {N : ℕ} (hN : 0 < N) :
    dim S 1 (steepBase N) = (1 : WithBot ℕ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let C : Set (Space 1) := {x | (0 : EReal) < (x 0 : EReal) ∧
    (x 0 : EReal) < (((N : ℝ)⁻¹ : ℝ) : EReal)}
  have hC : IsCell S 1 C 1 := IsCell.interval 0 (((N : ℝ)⁻¹ : ℝ) : EReal) (by
    exact_mod_cast (inv_pos.mpr hNr))
  have hsub : C ⊆ steepBase N := by
    intro x hx
    exact ⟨by exact_mod_cast hx.1.le, by exact_mod_cast hx.2.le⟩
  apply le_antisymm
  · simpa using (dim_le_rank (S := S) 1 (steepBase N))
  · exact le_dim_of_cell hC hsub

/-- The defining linear function is continuous on the base. -/
theorem continuousOn_steepFunction (N : ℕ) :
    ContinuousOn (fun x : Space 1 => (N : ℝ) * x 0) (steepBase N) :=
  (continuous_const.mul (continuous_apply 0)).continuousOn

/-- A one-Lipschitz map does not increase normalized Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_image_le_of_oneLipschitz
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {j : ℕ} {f : X → Y} (hf : LipschitzWith 1 f) (s : Set X) :
    Measure.euclideanHausdorffMeasure j (f '' s) ≤
      Measure.euclideanHausdorffMeasure j s := by
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply,
    Measure.nnreal_smul_coe_apply]
  exact mul_le_mul_of_nonneg_left
    (by simpa using hf.hausdorffMeasure_image_le (d := (j : ℝ)) (by positivity) s)
    zero_le

/-- The last coordinate, viewed as a map from Euclidean `Space 2` to `ℝ`. -/
def steepLastProj : EuclideanSpace ℝ (Fin 2) → ℝ :=
  EuclideanSpace.proj (Fin.last 1)

/-- The last-coordinate projection is one-Lipschitz in the Euclidean metric. -/
theorem lipschitzWith_steepLastProj : LipschitzWith 1 steepLastProj := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, steepLastProj,
    EuclideanSpace.coe_proj, ← ContinuousLinearMap.map_sub,
    WithLp.ofLp_sub, Pi.sub_apply] using
    (PiLp.norm_apply_le (x - y) (Fin.last 1))

/-- The graph has full last-coordinate projection `[0,1]`. -/
theorem steepLastProj_image_graph {N : ℕ} (hN : 0 < N) :
    steepLastProj '' (WithLp.toLp 2 '' steepGraph N) = Set.Icc 0 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  ext y
  constructor
  · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩
    change lastCoord x ∈ Set.Icc 0 1
    exact steepGraph_height hN hx
  · intro hy
    let x : Space 2 := snocPt (fun _ : Fin 1 => (N : ℝ)⁻¹ * y) y
    refine ⟨WithLp.toLp 2 x, ⟨x, ?_, rfl⟩, ?_⟩
    · constructor
      · change (N : ℝ)⁻¹ * y ∈ Set.Icc 0 (N : ℝ)⁻¹
        exact ⟨mul_nonneg (inv_nonneg.mpr hNr.le) hy.1,
          (mul_le_mul_of_nonneg_left hy.2 (inv_nonneg.mpr hNr.le)).trans_eq
            (by rw [mul_one])⟩
      · change y = (N : ℝ) * ((N : ℝ)⁻¹ * y)
        rw [← mul_assoc, mul_inv_cancel₀ hNr.ne', one_mul]
    · change y = y
      rfl

/-- Normalized one-dimensional Hausdorff measure of the unit interval is one. -/
theorem euclideanHausdorffMeasure_unitInterval :
    (Measure.euclideanHausdorffMeasure 1 : Measure ℝ) (Set.Icc 0 1) = 1 := by
  have hvol : (Measure.euclideanHausdorffMeasure 1 : Measure ℝ) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  rw [hvol, Real.volume_Icc]
  norm_num

/-- The graph has at least unit one-dimensional Hausdorff measure. -/
theorem one_le_H_steepGraph {N : ℕ} (hN : 0 < N) :
    1 ≤ H 2 1 (steepGraph N) := by
  rw [H_apply]
  have hle := euclideanHausdorffMeasure_image_le_of_oneLipschitz
    (j := 1) lipschitzWith_steepLastProj (WithLp.toLp 2 '' steepGraph N)
  rw [steepLastProj_image_graph hN, euclideanHausdorffMeasure_unitInterval] at hle
  exact hle

/-- There is no finite height-only multiplier for graph measure. -/
theorem no_finite_heightOnly_graph_measure_multiplier :
    ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N : ℕ, 0 < N →
      H 2 1 (steepGraph N) ≤ C * H 1 1 (steepBase N) := by
  rintro ⟨C, hCtop, hbound⟩
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hCtop
  let K := N + 1
  have hKpos : 0 < K := Nat.succ_pos N
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKbase : (K : ℝ≥0∞) * H 1 1 (steepBase K) = 1 := by
    rw [H_steepBase, ← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_mul hKr.le, mul_inv_cancel₀ hKr.ne']
    norm_num
  have hgraph := hbound K hKpos
  have hKC : (K : ℝ≥0∞) ≤ C := calc
    (K : ℝ≥0∞) = (K : ℝ≥0∞) * 1 := (mul_one _).symm
    _ ≤ (K : ℝ≥0∞) * H 2 1 (steepGraph K) :=
      mul_le_mul_right (one_le_H_steepGraph hKpos) _
    _ ≤ (K : ℝ≥0∞) * (C * H 1 1 (steepBase K)) := mul_le_mul_right hgraph _
    _ = C * ((K : ℝ≥0∞) * H 1 1 (steepBase K)) := by ac_rfl
    _ = C := by rw [hKbase, mul_one]
  have hNK : (N : ℝ≥0∞) < (K : ℝ≥0∞) := by
    exact_mod_cast Nat.lt_succ_self N
  exact (not_le_of_gt (hN.trans hNK)) hKC

end

end CountingOMinimal

#print axioms CountingOMinimal.H_steepBase
#print axioms CountingOMinimal.steepGraph_height
#print axioms CountingOMinimal.steepLastProj_image_graph
#print axioms CountingOMinimal.one_le_H_steepGraph
#print axioms CountingOMinimal.no_finite_heightOnly_graph_measure_multiplier
#print axioms CountingOMinimal.isSemialgebraic_steepGraph
#print axioms CountingOMinimal.definable_steepGraph
#print axioms CountingOMinimal.definable_steepBase
#print axioms CountingOMinimal.isBounded_steepGraph
#print axioms CountingOMinimal.dim_steepBase
#print axioms CountingOMinimal.continuousOn_steepFunction
