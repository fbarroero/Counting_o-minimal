/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: obliquely ruled graphs z = f(a x + b y) are finitely 2-rectifiable

Paper context: §5, Proposition 5.6, through `Ruled.boundedCellTwoFiniteRectification_of_graph`.
Another structured family of the last `d = 2` shape, extending the ruled case from axis-parallel
lines to arbitrary directions, and again with no regularity on `f`:

* `AffineRuled.finiteJRectification_obliqueGraph_of_definable` — for `a² + b² ≠ 0`, definable
  `f` with a bound on the relevant interval, and a bounded transverse parameter set `J`, the graph
  `z = f(a x + b y)` over the affine rectangle is finitely 2-rectifiable, by the explicit invertible
  linear change of coordinates that carries it to a ruled graph;
* `AffineRuled.finiteJRectification_obliqueGraph_bounded` — the same from *boundedness of the
  surface alone* (the empty-`J` case separated, source boundedness recovered through the inverse map
  and a fixed section), with `isHJRctifiable_obliqueGraph_bounded` as the finite-H² corollary;
* `AffineRuled.finiteJRectification_diagonalSqrtGraph` — the unconditional non-axis-parallel example
  `z = √(x + y)` over the strip `0 < x + y < 1`, `-1 < y - x < 1`;
* `AffineRuled.finiteJRectification_image_lipschitz` — finite exact rectification transports through
  globally Lipschitz maps.

Not covered: arbitrary continuous definable `F` and arbitrary two-cells; no decomposition into
obliquely ruled pieces is claimed.

Provenance: swarm `smxelpo2m`, member m5; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.RuledSurfaces

namespace CountingOMinimal
namespace AffineRuled

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

/-- Finite exact rectifications are preserved by global Lipschitz maps. -/
theorem finiteJRectification_image_lipschitz {n k j : ℕ}
    {A : Set (Space n)} {g : Space n → Space k} {M : NNReal}
    (hg : LipschitzWith M g) (hA : Ruled.FiniteJRectification A j) :
    Ruled.FiniteJRectification (g '' A) j := by
  obtain ⟨T, hTf, hT, rfl⟩ := hA
  refine ⟨Set.image (fun B => g '' B) T, hTf.image _, ?_, ?_⟩
  · intro B hB
    obtain ⟨C, hCT, rfl⟩ := hB
    exact MonotoneGraph.IsJRectifiable.image_lipschitz hg (hT C hCT)
  · ext y
    constructor
    · rintro ⟨x, ⟨C, hCT, hxC⟩, rfl⟩
      exact ⟨g '' C, ⟨C, hCT, rfl⟩, ⟨x, hxC, rfl⟩⟩
    · rintro ⟨D, ⟨C, hCT, rfl⟩, ⟨x, hxC, rfl⟩⟩
      exact ⟨x, ⟨C, hCT, hxC⟩, rfl⟩

/-- The linear change of variables sending (u,v,w) to
((a*u-b*v)/(a^2+b^2), (b*u+a*v)/(a^2+b^2), w). -/
def forwardLinear (a b : ℝ) : Space 3 →ₗ[ℝ] Space 3 where
  toFun q := ![(a * q 0 - b * q 1) / (a ^ 2 + b ^ 2),
    (b * q 0 + a * q 1) / (a ^ 2 + b ^ 2), q 2]
  map_add' p q := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    funext i
    fin_cases i <;> simp <;> ring

/-- The inverse linear change of variables, sending (x,y,z) to
(a*x+b*y, -b*x+a*y, z). -/
def backwardLinear (a b : ℝ) : Space 3 →ₗ[ℝ] Space 3 where
  toFun q := ![a * q 0 + b * q 1, -b * q 0 + a * q 1, q 2]
  map_add' p q := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    funext i
    fin_cases i <;> simp <;> ring

/-- The forward change of variables as a continuous linear map. -/
def forwardMap (a b : ℝ) : Space 3 →L[ℝ] Space 3 :=
  LinearMap.toContinuousLinearMap (forwardLinear a b)

/-- The backward change of variables as a continuous linear map. -/
def backwardMap (a b : ℝ) : Space 3 →L[ℝ] Space 3 :=
  LinearMap.toContinuousLinearMap (backwardLinear a b)

lemma lipschitzWith_forwardMap (a b : ℝ) :
    LipschitzWith ‖forwardMap a b‖₊ (forwardMap a b) :=
  (forwardMap a b).lipschitzWith

lemma lipschitzWith_backwardMap (a b : ℝ) :
    LipschitzWith ‖backwardMap a b‖₊ (backwardMap a b) :=
  (backwardMap a b).lipschitzWith

@[simp] lemma forwardMap_apply (a b : ℝ) (q : Space 3) :
    forwardMap a b q = ![(a * q 0 - b * q 1) / (a ^ 2 + b ^ 2),
      (b * q 0 + a * q 1) / (a ^ 2 + b ^ 2), q 2] := rfl

@[simp] lemma backwardMap_apply (a b : ℝ) (q : Space 3) :
    backwardMap a b q = ![a * q 0 + b * q 1, -b * q 0 + a * q 1, q 2] := rfl

/-- An obliquely ruled graph over the corresponding affine rectangle. -/
def obliqueGraph (a b : ℝ) (f : ℝ → ℝ) (I J : Set ℝ) : Set (Space 3) :=
  {q | a * q 0 + b * q 1 ∈ I ∧ -b * q 0 + a * q 1 ∈ J ∧
    q 2 = f (a * q 0 + b * q 1)}

end
end AffineRuled
end CountingOMinimal

#print axioms CountingOMinimal.AffineRuled.finiteJRectification_image_lipschitz

namespace CountingOMinimal
namespace AffineRuled

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

lemma backward_forward (a b : ℝ) (hD : a ^ 2 + b ^ 2 ≠ 0) (q : Space 3) :
    backwardMap a b (forwardMap a b q) = q := by
  funext i
  fin_cases i
  · change a * ((a * q 0 - b * q 1) / (a ^ 2 + b ^ 2)) +
      b * ((b * q 0 + a * q 1) / (a ^ 2 + b ^ 2)) = q 0
    field_simp [hD]
    <;> ring
  · change -b * ((a * q 0 - b * q 1) / (a ^ 2 + b ^ 2)) +
      a * ((b * q 0 + a * q 1) / (a ^ 2 + b ^ 2)) = q 1
    field_simp [hD]
    <;> ring
  · rfl

lemma forward_backward (a b : ℝ) (hD : a ^ 2 + b ^ 2 ≠ 0) (q : Space 3) :
    forwardMap a b (backwardMap a b q) = q := by
  funext i
  fin_cases i
  · change (a * (a * q 0 + b * q 1) - b * (-b * q 0 + a * q 1)) /
      (a ^ 2 + b ^ 2) = q 0
    field_simp [hD]
    <;> ring
  · change (b * (a * q 0 + b * q 1) + a * (-b * q 0 + a * q 1)) /
      (a ^ 2 + b ^ 2) = q 1
    field_simp [hD]
    <;> ring
  · rfl

/-- The forward map sends ordinary ruled graphs exactly to oblique graphs. -/
lemma forwardMap_image_ruledGraph (a b : ℝ) (hD : a ^ 2 + b ^ 2 ≠ 0)
    (f : ℝ → ℝ) (I J : Set ℝ) :
    forwardMap a b '' Ruled.ruledGraph f I J = obliqueGraph a b f I J := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h0 := congrFun (backward_forward a b hD p) 0
    have h1 := congrFun (backward_forward a b hD p) 1
    simp only [backwardMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.vecHead, Matrix.vecTail] at h0 h1
    refine ⟨?_, ?_, ?_⟩
    · rw [h0]
      exact hp.1
    · rw [h1]
      exact hp.2.1
    · change p 2 = f (a * forwardMap a b p 0 + b * forwardMap a b p 1)
      rw [h0]
      exact hp.2.2
  · intro hq
    refine ⟨backwardMap a b q, ?_, forward_backward a b hD q⟩
    exact ⟨hq.1, hq.2.1, hq.2.2⟩

/-- Boundedness of an oblique graph implies boundedness of its source curve-surface. -/
lemma isBounded_ruledGraph_of_obliqueGraph (a b : ℝ) (hD : a ^ 2 + b ^ 2 ≠ 0)
    {f : ℝ → ℝ} {I J : Set ℝ}
    (hbdd : Bornology.IsBounded (obliqueGraph a b f I J)) :
    Bornology.IsBounded (Ruled.ruledGraph f I J) := by
  have hb := (lipschitzWith_backwardMap a b).isBounded_image hbdd
  have hset : backwardMap a b '' obliqueGraph a b f I J =
      Ruled.ruledGraph f I J := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq.1, hq.2.1, hq.2.2⟩
    · intro hp
      refine ⟨forwardMap a b p, ?_, backward_forward a b hD p⟩
      have him : forwardMap a b p ∈ forwardMap a b '' Ruled.ruledGraph f I J :=
        ⟨p, hp, rfl⟩
      rwa [forwardMap_image_ruledGraph a b hD] at him
  rwa [hset] at hb

end
end AffineRuled
end CountingOMinimal

namespace CountingOMinimal
namespace AffineRuled

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

/-- Forget the middle coordinate of a point in `Space 3`. -/
def dropMiddleLinear : Space 3 →ₗ[ℝ] Space 2 where
  toFun q := ![q 0, q 2]
  map_add' p q := by
    funext i
    fin_cases i <;> simp
  map_smul' c p := by
    funext i
    fin_cases i <;> simp

/-- Continuous-linear version of `dropMiddleLinear`. -/
def dropMiddleMap : Space 3 →L[ℝ] Space 2 :=
  LinearMap.toContinuousLinearMap dropMiddleLinear

lemma lipschitzWith_dropMiddleMap :
    LipschitzWith ‖dropMiddleMap‖₊ dropMiddleMap :=
  dropMiddleMap.lipschitzWith

@[simp] lemma dropMiddleMap_apply (q : Space 3) :
    dropMiddleMap q = ![q 0, q 2] := rfl

/-- Insert a fixed transverse coordinate in a planar curve. -/
def curveSection (j : ℝ) (p : Space 2) : Space 3 := ![p 0, j, p 1]

lemma lipschitzWith_curveSection (j : ℝ) : LipschitzWith 1 (curveSection j) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  fin_cases i
  · exact dist_le_pi_dist p q 0
  · simp [curveSection]
  · exact dist_le_pi_dist p q 1

@[simp] lemma dropMiddle_curveSection (j : ℝ) (p : Space 2) :
    dropMiddleMap (curveSection j p) = p := by
  funext i
  fin_cases i <;> rfl

/-- A nonempty ruled surface has a bounded source curve whenever it is bounded. -/
lemma isBounded_realGraph_of_ruledGraph {f : ℝ → ℝ} {I J : Set ℝ}
    (hJ : J.Nonempty) (hbdd : Bornology.IsBounded (Ruled.ruledGraph f I J)) :
    Bornology.IsBounded (OneDim.realGraph f I) := by
  obtain ⟨j, hj⟩ := hJ
  have hsub : curveSection j '' OneDim.realGraph f I ⊆ Ruled.ruledGraph f I J := by
    rintro q ⟨p, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨ht, hj, rfl⟩
  have hsection : Bornology.IsBounded (curveSection j '' OneDim.realGraph f I) :=
    hbdd.subset hsub
  have hdrop := lipschitzWith_dropMiddleMap.isBounded_image hsection
  have himage : dropMiddleMap '' (curveSection j '' OneDim.realGraph f I) =
      OneDim.realGraph f I := by
    ext p
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      change dropMiddleMap (curveSection j r) ∈ OneDim.realGraph f I
      rw [dropMiddle_curveSection]
      exact hr
    · intro hp
      exact ⟨curveSection j p, ⟨p, hp, rfl⟩, dropMiddle_curveSection j p⟩
  rwa [himage] at hdrop

/-- Finite rectification of an obliquely ruled definable graph, given an
explicit bound on the defining curve. -/
theorem finiteJRectification_obliqueGraph_of_definable
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b u v C : ℝ} (hD : a ^ 2 + b ^ 2 ≠ 0) (huv : u < v)
    (hfC : ∀ t ∈ Ioo u v, |f t| ≤ C) {J : Set ℝ}
    (hJ : Bornology.IsBounded J) :
    Ruled.FiniteJRectification (obliqueGraph a b f (Ioo u v) J) 2 := by
  rw [← forwardMap_image_ruledGraph a b hD]
  exact finiteJRectification_image_lipschitz (lipschitzWith_forwardMap a b)
    (Ruled.finiteJRectification_ruledGraph_of_definable S hf huv hfC hJ)

/-- Finite rectification with boundedness required only of the displayed
oblique surface, not separately of the defining function. -/
theorem finiteJRectification_obliqueGraph_bounded
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b u v : ℝ} (hD : a ^ 2 + b ^ 2 ≠ 0) (huv : u < v)
    {J : Set ℝ} (hJ : Bornology.IsBounded J)
    (hbdd : Bornology.IsBounded (obliqueGraph a b f (Ioo u v) J)) :
    Ruled.FiniteJRectification (obliqueGraph a b f (Ioo u v) J) 2 := by
  by_cases hJn : J.Nonempty
  · have hsourceR : Bornology.IsBounded (Ruled.ruledGraph f (Ioo u v) J) :=
      isBounded_ruledGraph_of_obliqueGraph a b hD hbdd
    have hsource : Bornology.IsBounded (OneDim.realGraph f (Ioo u v)) :=
      isBounded_realGraph_of_ruledGraph hJn hsourceR
    rw [← forwardMap_image_ruledGraph a b hD]
    exact finiteJRectification_image_lipschitz (lipschitzWith_forwardMap a b)
      (Ruled.finiteJRectification_ruledGraph_bounded S hf huv hJ hsource)
  · rw [Set.not_nonempty_iff_eq_empty] at hJn
    subst J
    have hempty : obliqueGraph a b f (Ioo u v) (∅ : Set ℝ) = ∅ := by
      ext q
      simp [obliqueGraph]
    rw [hempty]
    exact ⟨∅, Set.finite_empty, by simp, by simp⟩

/-- The finite-Hausdorff-measure rectifiability corollary. -/
theorem isHJRctifiable_obliqueGraph_bounded
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b u v : ℝ} (hD : a ^ 2 + b ^ 2 ≠ 0) (huv : u < v)
    {J : Set ℝ} (hJ : Bornology.IsBounded J)
    (hbdd : Bornology.IsBounded (obliqueGraph a b f (Ioo u v) J)) :
    IsHJRctifiable (obliqueGraph a b f (Ioo u v) J) 2 :=
  (finiteJRectification_obliqueGraph_bounded S hf hD huv hJ hbdd).isHJRctifiable

end
end AffineRuled
end CountingOMinimal

#print axioms CountingOMinimal.AffineRuled.forwardMap_image_ruledGraph
#print axioms CountingOMinimal.AffineRuled.isBounded_ruledGraph_of_obliqueGraph
#print axioms CountingOMinimal.AffineRuled.isBounded_realGraph_of_ruledGraph
#print axioms CountingOMinimal.AffineRuled.finiteJRectification_obliqueGraph_of_definable
#print axioms CountingOMinimal.AffineRuled.finiteJRectification_obliqueGraph_bounded
#print axioms CountingOMinimal.AffineRuled.isHJRctifiable_obliqueGraph_bounded

namespace CountingOMinimal
namespace AffineRuled

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

/-- The graph `z = sqrt (x+y)` over `0 < x+y < 1`, `-1 < y-x < 1`. -/
def diagonalSqrtGraph : Set (Space 3) :=
  obliqueGraph 1 1 Real.sqrt (Ioo 0 1) (Ioo (-1) 1)

/-- A diagonally ruled square-root surface has a finite exact rectification. -/
theorem finiteJRectification_diagonalSqrtGraph (S : OMinStructure) :
    Ruled.FiniteJRectification diagonalSqrtGraph 2 := by
  apply finiteJRectification_obliqueGraph_of_definable S
    (Ruled.definable_graphF_sqrt S) (C := 1) (by norm_num) (by norm_num)
    _ (Metric.isBounded_Ioo (-1) 1)
  intro t ht
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr ht.2.le

/-- Its `(H²,2)`-rectifiability, including finite H²-measure. -/
theorem isHJRctifiable_diagonalSqrtGraph (S : OMinStructure) :
    IsHJRctifiable diagonalSqrtGraph 2 :=
  (finiteJRectification_diagonalSqrtGraph S).isHJRctifiable

end
end AffineRuled
end CountingOMinimal

#print axioms CountingOMinimal.AffineRuled.finiteJRectification_diagonalSqrtGraph
#print axioms CountingOMinimal.AffineRuled.isHJRctifiable_diagonalSqrtGraph
