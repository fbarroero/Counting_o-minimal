/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: finiteness of H² for graphs, by projection charts — and the exact residual reduction

Paper context: §5, Proposition 5.6 and Proposition 5.2's finiteness clause.  After
`Section5/TwoDimAssembly.lean`, the whole of `d = 2` rests on `H²`-finiteness of the
graph-over-a-two-cell shape.  This file attacks that, and reduces the general case to a named finite
chart cover.

Proved:

* `H_inverseSurface_ne_top`, `H_inverseSurfaceY_ne_top` — finiteness from an *inverse-function*
  chart: where one partial dominates the other (`1 ≤ |f_x|`, `|f_y| ≤ 2|f_x|`) the height-first map
  is injective and its inverse is C¹ with bounded derivative, so `Section5/AreaFiniteness.lean`
  applies; no Lipschitz bound on `f` itself;
* `H_graphOn_ne_top_of_bounded_partialY_horizontalStrictMono` — finiteness from a bound on one
  partial plus strict monotonicity of the horizontal sections;
* `H_graphOn_ne_top_of_injective_coordinate_projections`,
  `isHJRctifiable_graphOn_of_injective_coordinate_projections` — full `IsHJRctifiable` at dimension 2
  for graphs whose both coordinate projections are injective, with **no** bound on either partial;
* `isHJRctifiable_graphOn_of_coordinateMono_convex` — for `B` bounded, open and **convex**, `f` of
  class C¹ on `B` with bounded image, and merely non-strict `MonotoneOn` on every horizontal and
  vertical slice, the graph over `B` is `(H²,2)`-rectifiable: three overlapping open gradient regions
  (both partials small → the landed AreaFiniteness; one partial dominant → the inverse chart);
  `H_graphOn_ne_top_of_coordinateMono` and `isHJRctifiable_graphOn_of_coordinateMono` replace
  convexity by order-connected slices, and `H_surface_ne_top_of_large_injective_coordinate_projections`
  asks injectivity only where the relevant partial exceeds 1;
* `H_graphOn_ne_top_of_finiteProjectionChartCover` — **the exact residual reduction**: general graph
  `H²`-finiteness follows from a finite cover of the graph by open bounded C¹ patches on which the
  height-first or side-first projection is injective where the relevant partial norm exceeds 1.

Not proved: the construction of that cover for an arbitrary definable graph, hence no general
finiteness and no general Proposition 5.6.

Provenance: swarm `smxelpo2m`, member m4; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.AreaFiniteness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

namespace CountingOMinimal.FinitenessTwo

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

abbrev Plane := Space 2

/-- The linear functional with the two displayed coefficients. -/
def row (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.proj 0 + b • ContinuousLinearMap.proj 1

@[simp] lemma row_apply (a b : ℝ) (v : Plane) : row a b v = a * v 0 + b * v 1 := by
  simp [row]

/-- A two-by-two matrix acting on the supremum-normed plane. -/
def mat (a b c d : ℝ) : Plane →L[ℝ] Plane :=
  ContinuousLinearMap.pi ![row a b, row c d]

@[simp] lemma mat_apply (a b c d : ℝ) (v : Plane) :
    mat a b c d v = ![a * v 0 + b * v 1, c * v 0 + d * v 1] := by
  funext i
  fin_cases i <;> simp [mat]

/-- The shear-floor matrix `[a b; 0 1]`, with `a ≠ 0`, as a continuous equivalence. -/
def floorEquiv (a b : ℝ) (ha : a ≠ 0) : Plane ≃L[ℝ] Plane :=
  ({ toLinearMap := (mat a b 0 1).toLinearMap
     invFun := fun q => ![(q 0 - b * q 1) / a, q 1]
     left_inv := by
       intro p
       funext i
       fin_cases i <;> simp [mat_apply] <;> field_simp <;> ring
     right_inv := by
       intro q
       funext i
       fin_cases i <;> simp [mat_apply] <;> field_simp <;> ring } : Plane ≃ₗ[ℝ] Plane).toContinuousLinearEquiv

@[simp] lemma floorEquiv_apply (a b : ℝ) (ha : a ≠ 0) (v : Plane) :
    floorEquiv a b ha v = mat a b 0 1 v := rfl

@[simp] lemma floorEquiv_symm_apply (a b : ℝ) (ha : a ≠ 0) (q : Plane) :
    (floorEquiv a b ha).symm q = ![(q 0 - b * q 1) / a, q 1] := rfl

/-- A uniform inverse-derivative bound on the height-first charts:
the first partial is at least one in absolute value and dominates half the second. -/
lemma floorEquiv_symm_nnnorm_le_three {a b : ℝ} (ha : a ≠ 0)
    (ha1 : 1 ≤ |a|) (hba : |b| ≤ 2 * |a|) :
    ‖((floorEquiv a b ha).symm : Plane →L[ℝ] Plane)‖₊ ≤ 3 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 3)
  intro q
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have hrecip : 1 / |a| ≤ (1 : ℝ) := by
    rw [div_le_iff₀ ha0]
    simpa using ha1
  have hq0 : |q 0| ≤ ‖q‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm q (0 : Fin 2)
  have hq1 : |q 1| ≤ ‖q‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm q (1 : Fin 2)
  rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * ‖q‖)]
  intro i
  fin_cases i
  · change |(q 0 - b * q 1) / a| ≤ 3 * ‖q‖
    rw [abs_div]
    calc
      |q 0 - b * q 1| / |a| ≤ (‖q‖ + 2 * |a| * ‖q‖) / |a| := by
        apply div_le_div_of_nonneg_right _ ha0.le
        calc
          |q 0 - b * q 1| ≤ |q 0| + |b * q 1| := abs_sub _ _
          _ = |q 0| + |b| * |q 1| := by rw [abs_mul]
          _ ≤ ‖q‖ + (2 * |a|) * ‖q‖ := add_le_add hq0 (mul_le_mul hba hq1 (abs_nonneg _) (by positivity))
          _ = ‖q‖ + 2 * |a| * ‖q‖ := by ring
      _ = (1 / |a| + 2) * ‖q‖ := by
        field_simp
        <;> ring
      _ ≤ 3 * ‖q‖ := by nlinarith [norm_nonneg q]
  · change |q 1| ≤ 3 * ‖q‖
    nlinarith [norm_nonneg q]

/-- The two coordinate partials of a continuous linear functional describe it. -/
lemma eq_row_partials (D : Plane →L[ℝ] ℝ) :
    D = row (D ![1, 0]) (D ![0, 1]) := by
  ext v
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    funext i
    fin_cases i <;> simp
  calc
    D v = D (v 0 • ![1, 0] + v 1 • ![0, 1]) := congrArg D hv
    _ = v 0 * D ![1, 0] + v 1 * D ![0, 1] := by
      rw [map_add, map_smul, map_smul]
      simp [smul_eq_mul]
    _ = row (D ![1, 0]) (D ![0, 1]) v := by
      simp only [row_apply]
      ring

/-- The height-first coordinate change used to reparametrize a surface. -/
def heightFirst (f : Plane → ℝ) (p : Plane) : Plane := ![f p, p 1]

/-- The derivative of `(x,y) ↦ (f(x,y),y)` is the floor matrix of the partials. -/
lemma hasFDerivAt_heightFirst {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (heightFirst f)
      (mat ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) 0 1) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasFDerivAt f (ContinuousLinearMap.proj 0 ∘L
      mat ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) 0 1) p
    have heq : ContinuousLinearMap.proj 0 ∘L
        mat ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) 0 1 = fderiv ℝ f p := by
      ext v
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, mat_apply,
        Matrix.cons_val_zero, ContinuousLinearMap.proj_apply]
      exact (congrArg (fun L : Plane →L[ℝ] ℝ => L v)
        (eq_row_partials (fderiv ℝ f p))).symm
    rw [heq]
    exact hf.hasFDerivAt
  · change HasFDerivAt (fun q : Plane => q 1) (ContinuousLinearMap.proj 1 ∘L
      mat ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) 0 1) p
    have heq : ContinuousLinearMap.proj (1 : Fin 2) ∘L
        mat ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) 0 1 =
        (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) := by
      ext v
      simp [mat]
    rw [heq]
    exact (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt

/-- A selected inverse of a function on a specified set, with junk values off its image. -/
noncomputable def preimageOn (F : Plane → Plane) (U : Set Plane) (q : Plane) : Plane := by
  classical
  exact if hq : q ∈ F '' U then Classical.choose hq else 0

lemma preimageOn_mem {F : Plane → Plane} {U : Set Plane} {q : Plane}
    (hq : q ∈ F '' U) : preimageOn F U q ∈ U := by
  classical
  rw [preimageOn, dif_pos hq]
  exact (Classical.choose_spec hq).1

lemma preimageOn_apply {F : Plane → Plane} {U : Set Plane} {q : Plane}
    (hq : q ∈ F '' U) : F (preimageOn F U q) = q := by
  classical
  rw [preimageOn, dif_pos hq]
  exact (Classical.choose_spec hq).2

lemma preimageOn_image {F : Plane → Plane} {U : Set Plane} (hF : InjOn F U)
    {p : Plane} (hp : p ∈ U) : preimageOn F U (F p) = p := by
  classical
  apply hF (preimageOn_mem ⟨p, hp, rfl⟩) hp
  exact preimageOn_apply ⟨p, hp, rfl⟩

/-- At a nonzero first partial, the selected inverse has the expected derivative. -/
lemma hasFDerivAt_preimageOn_heightFirst {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hF : InjOn (heightFirst f) U)
    {p : Plane} (hp : p ∈ U)
    (ha : (fderiv ℝ f p) ![1, 0] ≠ 0) :
    HasFDerivAt (preimageOn (heightFirst f) U)
      (((floorEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) ha).symm :
        Plane →L[ℝ] Plane)) (heightFirst f p) := by
  have hfd : DifferentiableAt ℝ f p :=
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)
  have hFcont : ContDiffAt ℝ 1 (heightFirst f) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hf.contDiffAt (hU.mem_nhds hp)
    · exact (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffAt
  have hs := hFcont.hasStrictFDerivAt
    (hasFDerivAt_heightFirst hfd) one_ne_zero
  have hs' : HasStrictFDerivAt (heightFirst f)
      ((floorEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) ha :
        Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) p := hs
  apply HasStrictFDerivAt.hasFDerivAt
  apply hs'.to_local_left_inverse
  filter_upwards [hU.mem_nhds hp] with q hq
  exact preimageOn_image hF hq

/-- Nonvanishing of the first partial makes the height-first image open. -/
lemma isOpen_image_heightFirst {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (ha : ∀ p ∈ U, (fderiv ℝ f p) ![1, 0] ≠ 0) :
    IsOpen (heightFirst f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨p, hp, rfl⟩
  have hfd : DifferentiableAt ℝ f p :=
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)
  have hFcont : ContDiffAt ℝ 1 (heightFirst f) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hf.contDiffAt (hU.mem_nhds hp)
    · exact (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffAt
  have hs := hFcont.hasStrictFDerivAt (hasFDerivAt_heightFirst hfd) one_ne_zero
  have hs' : HasStrictFDerivAt (heightFirst f)
      ((floorEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) (ha p hp) :
        Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) p := hs
  rw [← hs'.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hU.mem_nhds hp)

/-- The graph parametrization with its two base coordinates first. -/
def surfaceParam (f : Plane → ℝ) (p : Plane) : Space 3 := ![p 0, p 1, f p]

/-- The reparametrized surface chart over height-first coordinates. -/
def inverseSurfaceParam (g : Plane → Plane) (q : Plane) : Space 3 :=
  ![g q 0, g q 1, q 0]

/-- Derivative of the surface chart obtained from a height-first inverse. -/
def inverseSurfaceDeriv (D : Plane →L[ℝ] Plane) : Plane →L[ℝ] Space 3 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0 ∘L D,
    ContinuousLinearMap.proj 1 ∘L D, ContinuousLinearMap.proj 0]

lemma hasFDerivAt_inverseSurfaceParam {g : Plane → Plane} {q : Plane}
    {D : Plane →L[ℝ] Plane} (hg : HasFDerivAt g D q) :
    HasFDerivAt (inverseSurfaceParam g) (inverseSurfaceDeriv D) q := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp q hg
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp q hg
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt

lemma inverseSurfaceDeriv_nnnorm_le_three {D : Plane →L[ℝ] Plane}
    (hD : ‖D‖₊ ≤ 3) : ‖inverseSurfaceDeriv D‖₊ ≤ 3 := by
  rw [← NNReal.coe_le_coe] at hD ⊢
  push_cast at hD ⊢
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 3)
  intro v
  rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * ‖v‖)]
  have hv : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v (0 : Fin 2)
  have hDv : ‖D v‖ ≤ 3 * ‖v‖ :=
    (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  intro i
  fin_cases i
  · change ‖(D v) 0‖ ≤ 3 * ‖v‖
    exact (norm_le_pi_norm (D v) (0 : Fin 2)).trans hDv
  · change ‖(D v) 1‖ ≤ 3 * ‖v‖
    exact (norm_le_pi_norm (D v) (1 : Fin 2)).trans hDv
  · change ‖v 0‖ ≤ 3 * ‖v‖
    nlinarith [norm_nonneg v]

/-- The inverse chart covers precisely the original surface patch. -/
lemma inverseSurfaceParam_image {f : Plane → ℝ} {U : Set Plane}
    (hF : InjOn (heightFirst f) U) :
    inverseSurfaceParam (preimageOn (heightFirst f) U) '' (heightFirst f '' U) =
      surfaceParam f '' U := by
  ext r
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨p, hp, ?_⟩
    have hg := preimageOn_image hF hp
    have hg' : preimageOn (heightFirst f) U ![f p, p 1] = p := by
      simpa only [heightFirst] using hg
    simp only [inverseSurfaceParam, surfaceParam, heightFirst, hg'
      , Matrix.cons_val_zero, Matrix.cons_val_one]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨heightFirst f p, ⟨p, hp, rfl⟩, ?_⟩
    have hg := preimageOn_image hF hp
    have hg' : preimageOn (heightFirst f) U ![f p, p 1] = p := by
      simpa only [heightFirst] using hg
    simp only [inverseSurfaceParam, surfaceParam, heightFirst, hg'
      , Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Derivative of the ordinary surface parametrization. -/
def surfaceDeriv (D : Plane →L[ℝ] ℝ) : Plane →L[ℝ] Space 3 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, D]

lemma hasFDerivAt_surfaceParam {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (surfaceParam f) (surfaceDeriv (fderiv ℝ f p)) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  · exact hf.hasFDerivAt

lemma surfaceDeriv_nnnorm_le {K : NNReal} (hK : 1 ≤ K)
    {D : Plane →L[ℝ] ℝ}
    (hD : ‖D ![1, 0]‖ + ‖D ![0, 1]‖ ≤ (K : ℝ)) :
    ‖surfaceDeriv D‖₊ ≤ K := by
  rw [← NNReal.coe_le_coe]
  push_cast
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv0 : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v (0 : Fin 2)
  have hv1 : ‖v 1‖ ≤ ‖v‖ := norm_le_pi_norm v (1 : Fin 2)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hsmall : ‖v‖ ≤ (K : ℝ) * ‖v‖ := by
    nth_rewrite 1 [← one_mul ‖v‖]
    exact mul_le_mul_of_nonneg_right hK1 (norm_nonneg _)
  have hDv : ‖D v‖ ≤ (K : ℝ) * ‖v‖ := by
    calc
      ‖D v‖ = ‖v 0 * D ![1, 0] + v 1 * D ![0, 1]‖ := by
        congr 1
        have heq := congrArg (fun L : Plane →L[ℝ] ℝ => L v) (eq_row_partials D)
        rw [row_apply] at heq
        simpa only [mul_comm] using heq
      _ ≤ ‖v 0 * D ![1, 0]‖ + ‖v 1 * D ![0, 1]‖ := norm_add_le _ _
      _ = ‖v 0‖ * ‖D ![1, 0]‖ + ‖v 1‖ * ‖D ![0, 1]‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ (‖D ![1, 0]‖ + ‖D ![0, 1]‖) * ‖v‖ := by
        nlinarith [norm_nonneg (D ![1, 0]), norm_nonneg (D ![0, 1]), norm_nonneg v]
      _ ≤ (K : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) * ‖v‖)]
  intro i
  fin_cases i
  · exact hv0.trans hsmall
  · exact hv1.trans hsmall
  · exact hDv

/-- Finite area on a bounded open patch with bounded coordinate partials. -/
theorem H_surface_ne_top_of_bounded_partials {f : Plane → ℝ} {B : Set Plane} {K : NNReal}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hK : 1 ≤ K)
    (hpartials : ∀ p ∈ B, ‖(fderiv ℝ f p) ![1, 0]‖ +
      ‖(fderiv ℝ f p) ![0, 1]‖ ≤ (K : ℝ)) :
    H 3 2 (surfaceParam f '' B) ≠ ⊤ := by
  apply H_image_ne_top_of_bounded_fderivWithin hB.measurableSet hBbdd
  · intro p hp
    have hfd := (hf.contDiffAt (hB.mem_nhds hp)).differentiableAt one_ne_zero
    exact (hasFDerivAt_surfaceParam hfd).differentiableAt.differentiableWithinAt
  · intro p hp
    have hfd := (hf.contDiffAt (hB.mem_nhds hp)).differentiableAt one_ne_zero
    have hd := hasFDerivAt_surfaceParam hfd
    rw [hd.differentiableAt.fderivWithin (hB.uniqueDiffWithinAt hp), hd.fderiv]
    exact surfaceDeriv_nnnorm_le hK (hpartials p hp)

/-- **Finite area after a height-first coordinate change.**  No derivative bound on the
original surface function is assumed. -/
theorem H_inverseSurface_ne_top {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (hf : ContDiffOn ℝ 1 f U) (hF : InjOn (heightFirst f) U)
    (hfbbdd : Bornology.IsBounded (f '' U))
    (ha1 : ∀ p ∈ U, 1 ≤ |(fderiv ℝ f p) ![1, 0]|)
    (hba : ∀ p ∈ U, |(fderiv ℝ f p) ![0, 1]| ≤
      2 * |(fderiv ℝ f p) ![1, 0]|) :
    H 3 2 (surfaceParam f '' U) ≠ ⊤ := by
  let F := heightFirst f
  let g := preimageOn F U
  have ha : ∀ p ∈ U, (fderiv ℝ f p) ![1, 0] ≠ 0 := by
    intro p hp hzero
    have := ha1 p hp
    rw [hzero] at this
    norm_num at this
  have hVopen : IsOpen (F '' U) := isOpen_image_heightFirst hU hf ha
  have hVbdd : Bornology.IsBounded (F '' U) := by
    rw [← forall_isBounded_image_eval_iff]
    intro i
    fin_cases i
    · convert hfbbdd using 1
      simp [F, heightFirst, image_image, Function.comp_def]
    · exact (hUbdd.image_eval (1 : Fin 2)).subset (by
        rintro r ⟨q, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, by simp [F, heightFirst]⟩)
  have hder (p : Plane) (hp : p ∈ U) : HasFDerivAt g
      (((floorEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) (ha p hp)).symm :
        Plane →L[ℝ] Plane)) (F p) := by
    exact hasFDerivAt_preimageOn_heightFirst hU hf hF hp (ha p hp)
  rw [← inverseSurfaceParam_image hF]
  apply H_image_ne_top_of_bounded_fderivWithin hVopen.measurableSet hVbdd
  · rintro q ⟨p, hp, rfl⟩
    exact (hasFDerivAt_inverseSurfaceParam (hder p hp)).differentiableAt.differentiableWithinAt
  · rintro q ⟨p, hp, rfl⟩
    have hd := hasFDerivAt_inverseSurfaceParam (hder p hp)
    rw [hd.differentiableAt.fderivWithin (hVopen.uniqueDiffWithinAt ⟨p, hp, rfl⟩), hd.fderiv]
    exact inverseSurfaceDeriv_nnnorm_le_three
      (floorEquiv_symm_nnnorm_le_three (ha p hp) (ha1 p hp) (hba p hp))

lemma isOpen_inter_lt_of_continuousOn {B : Set Plane} {g : Plane → ℝ}
    (hB : IsOpen B) (hg : ContinuousOn g B) (a : ℝ) :
    IsOpen (B ∩ {p | a < g p}) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpB, hpa⟩
  filter_upwards [hB.mem_nhds hpB,
    (hg.continuousAt (hB.mem_nhds hpB)) (lt_mem_nhds hpa)] with q hqB hqa
  exact ⟨hqB, hqa⟩

lemma isOpen_inter_gt_of_continuousOn {B : Set Plane} {g : Plane → ℝ}
    (hB : IsOpen B) (hg : ContinuousOn g B) (a : ℝ) :
    IsOpen (B ∩ {p | g p < a}) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpB, hpa⟩
  filter_upwards [hB.mem_nhds hpB,
    (hg.continuousAt (hB.mem_nhds hpB)) (gt_mem_nhds hpa)] with q hqB hqa
  exact ⟨hqB, hqa⟩

/-- The height-second coordinate change `(x,y) ↦ (x,f(x,y))`. -/
def sideFirst (f : Plane → ℝ) (p : Plane) : Plane := ![p 0, f p]

/-- Matrix of the derivative of `sideFirst`, as an equivalence when `b ≠ 0`. -/
def sideEquiv (a b : ℝ) (hb : b ≠ 0) : Plane ≃L[ℝ] Plane :=
  ({ toLinearMap := (mat 1 0 a b).toLinearMap
     invFun := fun q => ![q 0, (q 1 - a * q 0) / b]
     left_inv := by
       intro p
       funext i
       fin_cases i <;> simp [mat_apply] <;> field_simp <;> ring
     right_inv := by
       intro q
       funext i
       fin_cases i <;> simp [mat_apply] <;> field_simp <;> ring } : Plane ≃ₗ[ℝ] Plane).toContinuousLinearEquiv

@[simp] lemma sideEquiv_symm_apply (a b : ℝ) (hb : b ≠ 0) (q : Plane) :
    (sideEquiv a b hb).symm q = ![q 0, (q 1 - a * q 0) / b] := rfl

lemma sideEquiv_symm_nnnorm_le_three {a b : ℝ} (hb : b ≠ 0)
    (hb1 : 1 ≤ |b|) (hab : |a| ≤ 2 * |b|) :
    ‖((sideEquiv a b hb).symm : Plane →L[ℝ] Plane)‖₊ ≤ 3 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 3)
  intro q
  have hb0 : 0 < |b| := abs_pos.mpr hb
  have hrecip : 1 / |b| ≤ (1 : ℝ) := by
    rw [div_le_iff₀ hb0]
    simpa using hb1
  have hq0 : |q 0| ≤ ‖q‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm q (0 : Fin 2)
  have hq1 : |q 1| ≤ ‖q‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm q (1 : Fin 2)
  rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * ‖q‖)]
  intro i
  fin_cases i
  · change |q 0| ≤ 3 * ‖q‖
    nlinarith [norm_nonneg q]
  · change |(q 1 - a * q 0) / b| ≤ 3 * ‖q‖
    rw [abs_div]
    calc
      |q 1 - a * q 0| / |b| ≤ (‖q‖ + 2 * |b| * ‖q‖) / |b| := by
        apply div_le_div_of_nonneg_right _ hb0.le
        calc
          |q 1 - a * q 0| ≤ |q 1| + |a * q 0| := abs_sub _ _
          _ = |q 1| + |a| * |q 0| := by rw [abs_mul]
          _ ≤ ‖q‖ + (2 * |b|) * ‖q‖ := add_le_add hq1 (mul_le_mul hab hq0 (abs_nonneg _) (by positivity))
          _ = ‖q‖ + 2 * |b| * ‖q‖ := by ring
      _ = (1 / |b| + 2) * ‖q‖ := by
        field_simp
        <;> ring
      _ ≤ 3 * ‖q‖ := by nlinarith [norm_nonneg q]
lemma hasFDerivAt_sideFirst {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (sideFirst f)
      (mat 1 0 ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1])) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasFDerivAt (fun q : Plane => q 0) (ContinuousLinearMap.proj 0 ∘L
      mat 1 0 ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1])) p
    have heq : ContinuousLinearMap.proj (0 : Fin 2) ∘L
        mat 1 0 ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) =
        (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) := by
      ext v
      simp [mat]
    rw [heq]
    exact (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt
  · change HasFDerivAt f (ContinuousLinearMap.proj 1 ∘L
      mat 1 0 ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1])) p
    have heq : ContinuousLinearMap.proj 1 ∘L
        mat 1 0 ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) = fderiv ℝ f p := by
      ext v
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, mat_apply,
        Matrix.cons_val_one, Matrix.head_cons, ContinuousLinearMap.proj_apply]
      exact (congrArg (fun L : Plane →L[ℝ] ℝ => L v)
        (eq_row_partials (fderiv ℝ f p))).symm
    rw [heq]
    exact hf.hasFDerivAt

lemma hasFDerivAt_preimageOn_sideFirst {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hF : InjOn (sideFirst f) U)
    {p : Plane} (hp : p ∈ U)
    (hb : (fderiv ℝ f p) ![0, 1] ≠ 0) :
    HasFDerivAt (preimageOn (sideFirst f) U)
      (((sideEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) hb).symm :
        Plane →L[ℝ] Plane)) (sideFirst f p) := by
  have hfd : DifferentiableAt ℝ f p :=
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)
  have hFcont : ContDiffAt ℝ 1 (sideFirst f) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffAt
    · exact hf.contDiffAt (hU.mem_nhds hp)
  have hs := hFcont.hasStrictFDerivAt (hasFDerivAt_sideFirst hfd) one_ne_zero
  have hs' : HasStrictFDerivAt (sideFirst f)
      ((sideEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) hb :
        Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) p := hs
  apply HasStrictFDerivAt.hasFDerivAt
  apply hs'.to_local_left_inverse
  filter_upwards [hU.mem_nhds hp] with q hq
  exact preimageOn_image hF hq

lemma isOpen_image_sideFirst {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (hb : ∀ p ∈ U, (fderiv ℝ f p) ![0, 1] ≠ 0) :
    IsOpen (sideFirst f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨p, hp, rfl⟩
  have hfd : DifferentiableAt ℝ f p :=
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)
  have hFcont : ContDiffAt ℝ 1 (sideFirst f) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffAt
    · exact hf.contDiffAt (hU.mem_nhds hp)
  have hs := hFcont.hasStrictFDerivAt (hasFDerivAt_sideFirst hfd) one_ne_zero
  have hs' : HasStrictFDerivAt (sideFirst f)
      ((sideEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) (hb p hp) :
        Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) p := hs
  rw [← hs'.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hU.mem_nhds hp)

def inverseSurfaceParamY (g : Plane → Plane) (q : Plane) : Space 3 :=
  ![g q 0, g q 1, q 1]

def inverseSurfaceDerivY (D : Plane →L[ℝ] Plane) : Plane →L[ℝ] Space 3 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0 ∘L D,
    ContinuousLinearMap.proj 1 ∘L D, ContinuousLinearMap.proj 1]

lemma hasFDerivAt_inverseSurfaceParamY {g : Plane → Plane} {q : Plane}
    {D : Plane →L[ℝ] Plane} (hg : HasFDerivAt g D q) :
    HasFDerivAt (inverseSurfaceParamY g) (inverseSurfaceDerivY D) q := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp q hg
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp q hg
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt

lemma inverseSurfaceDerivY_nnnorm_le_three {D : Plane →L[ℝ] Plane}
    (hD : ‖D‖₊ ≤ 3) : ‖inverseSurfaceDerivY D‖₊ ≤ 3 := by
  rw [← NNReal.coe_le_coe] at hD ⊢
  push_cast at hD ⊢
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 3)
  intro v
  rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * ‖v‖)]
  have hv : ‖v 1‖ ≤ ‖v‖ := norm_le_pi_norm v (1 : Fin 2)
  have hDv : ‖D v‖ ≤ 3 * ‖v‖ :=
    (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  intro i
  fin_cases i
  · change ‖(D v) 0‖ ≤ 3 * ‖v‖
    exact (norm_le_pi_norm (D v) (0 : Fin 2)).trans hDv
  · change ‖(D v) 1‖ ≤ 3 * ‖v‖
    exact (norm_le_pi_norm (D v) (1 : Fin 2)).trans hDv
  · change ‖v 1‖ ≤ 3 * ‖v‖
    nlinarith [norm_nonneg v]

lemma inverseSurfaceParamY_image {f : Plane → ℝ} {U : Set Plane}
    (hF : InjOn (sideFirst f) U) :
    inverseSurfaceParamY (preimageOn (sideFirst f) U) '' (sideFirst f '' U) =
      surfaceParam f '' U := by
  ext r
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨p, hp, ?_⟩
    have hg := preimageOn_image hF hp
    have hg' : preimageOn (sideFirst f) U ![p 0, f p] = p := by
      simpa only [sideFirst] using hg
    simp [inverseSurfaceParamY, surfaceParam, sideFirst, hg']
  · rintro ⟨p, hp, rfl⟩
    refine ⟨sideFirst f p, ⟨p, hp, rfl⟩, ?_⟩
    have hg := preimageOn_image hF hp
    have hg' : preimageOn (sideFirst f) U ![p 0, f p] = p := by
      simpa only [sideFirst] using hg
    simp [inverseSurfaceParamY, surfaceParam, sideFirst, hg']

/-- The symmetric finite-area theorem, using the height-second chart. -/
theorem H_inverseSurfaceY_ne_top {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (hf : ContDiffOn ℝ 1 f U) (hF : InjOn (sideFirst f) U)
    (hfbbdd : Bornology.IsBounded (f '' U))
    (hb1 : ∀ p ∈ U, 1 ≤ |(fderiv ℝ f p) ![0, 1]|)
    (hab : ∀ p ∈ U, |(fderiv ℝ f p) ![1, 0]| ≤
      2 * |(fderiv ℝ f p) ![0, 1]|) :
    H 3 2 (surfaceParam f '' U) ≠ ⊤ := by
  let F := sideFirst f
  let g := preimageOn F U
  have hb : ∀ p ∈ U, (fderiv ℝ f p) ![0, 1] ≠ 0 := by
    intro p hp hzero
    have := hb1 p hp
    rw [hzero] at this
    norm_num at this
  have hVopen : IsOpen (F '' U) := isOpen_image_sideFirst hU hf hb
  have hVbdd : Bornology.IsBounded (F '' U) := by
    rw [← forall_isBounded_image_eval_iff]
    intro i
    fin_cases i
    · exact (hUbdd.image_eval (0 : Fin 2)).subset (by
        rintro r ⟨q, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, by simp [F, sideFirst]⟩)
    · convert hfbbdd using 1
      simp [F, sideFirst, image_image]
  have hder (p : Plane) (hp : p ∈ U) : HasFDerivAt g
      (((sideEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) (hb p hp)).symm :
        Plane →L[ℝ] Plane)) (F p) := by
    exact hasFDerivAt_preimageOn_sideFirst hU hf hF hp (hb p hp)
  rw [← inverseSurfaceParamY_image hF]
  apply H_image_ne_top_of_bounded_fderivWithin hVopen.measurableSet hVbdd
  · rintro q ⟨p, hp, rfl⟩
    exact (hasFDerivAt_inverseSurfaceParamY (hder p hp)).differentiableAt.differentiableWithinAt
  · rintro q ⟨p, hp, rfl⟩
    have hd := hasFDerivAt_inverseSurfaceParamY (hder p hp)
    rw [hd.differentiableAt.fderivWithin (hVopen.uniqueDiffWithinAt ⟨p, hp, rfl⟩), hd.fderiv]
    exact inverseSurfaceDerivY_nnnorm_le_three
      (sideEquiv_symm_nnnorm_le_three (hb p hp) (hb1 p hp) (hab p hp))


/-- The derivative of the horizontal line `(x,y)`. -/
def horizontalDir : ℝ →L[ℝ] Plane :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ, 0]

@[simp] lemma horizontalDir_apply (x : ℝ) : horizontalDir x = ![x, 0] := by
  funext i
  fin_cases i <;> simp [horizontalDir]

lemma hasDerivAt_horizontalLine (y x : ℝ) :
    HasDerivAt (fun t => ![t, y]) ![1, 0] x := by
  have h := (horizontalDir.hasDerivAt (x := x)).add_const ![0, y]
  simpa [horizontalDir_apply, Matrix.add_apply] using h

lemma hasDerivAt_horizontalSlice {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun x => f ![x, p 1]) ((fderiv ℝ f p) ![1, 0]) (p 0) := by
  have heta : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> simp
  have hfp : DifferentiableAt ℝ f ![p 0, p 1] := by rwa [heta]
  have h := hfp.hasFDerivAt.comp_hasDerivAt (p 0) (hasDerivAt_horizontalLine (p 1) (p 0))
  simpa only [Function.comp_def, heta] using h

lemma eq_zero_of_hasDerivAt_of_eventuallyEq_right {g : ℝ → ℝ} {a d : ℝ}
    (hd : HasDerivAt g d a) (hconst : g =ᶠ[nhdsWithin a (Ioi a)] fun _ => g a) : d = 0 := by
  have hzero : HasDerivWithinAt g 0 (Ioi a) a := by
    apply (hasDerivWithinAt_const a (Ioi a) (g a)).congr_of_eventuallyEq
      hconst
    rfl
  have heq := (uniqueDiffWithinAt_Ioi a).eq
    (show HasFDerivWithinAt g (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) (Ioi a) a from hzero)
    (show HasFDerivWithinAt g (ContinuousLinearMap.toSpanSingleton ℝ d) (Ioi a) a from
      hd.hasDerivWithinAt)
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) heq
  simpa using h.symm

/-- Equal endpoint values on a monotone order-connected slice force vanishing derivative
at the lower endpoint. -/
lemma eq_zero_of_monotoneOn_eq_of_lt {S : Set ℝ} (hS : OrdConnected S)
    {g : ℝ → ℝ} (hg : MonotoneOn g S) {a b d : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (heq : g a = g b)
    (hd : HasDerivAt g d a) : d = 0 := by
  apply eq_zero_of_hasDerivAt_of_eventuallyEq_right hd
  have hIio : ∀ᶠ t in nhdsWithin a (Ioi a), t < b := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hab] with t ht _
    exact ht
  filter_upwards [self_mem_nhdsWithin, hIio] with t hat htb
  have ht : t ∈ S := hS.out ha hb ⟨hat.le, htb.le⟩
  have hlower := hg ha ht hat.le
  have hupper := hg ht hb htb.le
  apply le_antisymm
  · rw [heq]
    exact hupper
  · exact hlower

/-- Ordinary horizontal monotonicity; slices are also required to be order connected. -/
def HorizontalMonoOn (f : Plane → ℝ) (B : Set Plane) : Prop :=
  ∀ y, MonotoneOn (fun x => f ![x, y]) {x | ![x, y] ∈ B}

def OrdConnectedHorizontal (B : Set Plane) : Prop :=
  ∀ y, OrdConnected {x | ![x, y] ∈ B}

lemma injOn_heightFirst_large_of_horizontalMono {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hmono : HorizontalMonoOn f B) (hconn : OrdConnectedHorizontal B) :
    InjOn (heightFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![1, 0]‖}) := by
  have heta (p : Plane) : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> simp
  rintro p ⟨hpB, hpx⟩ q ⟨hqB, hqx⟩ heq
  change 1 < ‖(fderiv ℝ f p) ![1, 0]‖ at hpx
  change 1 < ‖(fderiv ℝ f q) ![1, 0]‖ at hqx
  have hyRaw := congrArg (fun r : Plane => r 1) heq
  change p 1 = q 1 at hyRaw
  have hy : p 1 = q 1 := hyRaw
  have hffRaw := congrArg (fun r : Plane => r 0) heq
  change f p = f q at hffRaw
  have hff : f p = f q := hffRaw
  have hfd (r : Plane) (hr : r ∈ B) : DifferentiableAt ℝ f r :=
    (hf.contDiffAt (hB.mem_nhds hr)).differentiableAt one_ne_zero
  have hx : p 0 = q 0 := by
    rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
    · exfalso
      have hpS : p 0 ∈ {x | ![x, p 1] ∈ B} := by
        change ![p 0, p 1] ∈ B
        rw [heta]
        exact hpB
      have hqS : q 0 ∈ {x | ![x, p 1] ∈ B} := by
        change ![q 0, p 1] ∈ B
        rw [hy, heta]
        exact hqB
      have hend : f ![p 0, p 1] = f ![q 0, p 1] := by
        calc
          f ![p 0, p 1] = f p := by rw [heta]
          _ = f q := hff
          _ = f ![q 0, p 1] := by rw [hy, heta]
      have hzero := eq_zero_of_monotoneOn_eq_of_lt (hconn (p 1))
        (hmono (p 1)) hpS hqS hlt hend (hasDerivAt_horizontalSlice (hfd p hpB))
      rw [hzero, norm_zero] at hpx
      linarith
    · exact heq
    · exfalso
      have hpS : q 0 ∈ {x | ![x, q 1] ∈ B} := by
        change ![q 0, q 1] ∈ B
        rw [heta]
        exact hqB
      have hqS : p 0 ∈ {x | ![x, q 1] ∈ B} := by
        change ![p 0, q 1] ∈ B
        rw [← hy, heta]
        exact hpB
      have hend : f ![q 0, q 1] = f ![p 0, q 1] := by
        calc
          f ![q 0, q 1] = f q := by rw [heta]
          _ = f p := hff.symm
          _ = f ![p 0, q 1] := by rw [← hy, heta]
      have hzero := eq_zero_of_monotoneOn_eq_of_lt (hconn (q 1))
        (hmono (q 1)) hpS hqS hgt hend (hasDerivAt_horizontalSlice (hfd q hqB))
      rw [hzero, norm_zero] at hqx
      linarith
  funext i
  fin_cases i
  · exact hx
  · exact hy

/-- The small-normal-first-partial and first-partial-dominant regions. -/
def smallXRegion (f : Plane → ℝ) (B : Set Plane) (M : ℝ) : Set Plane :=
  B ∩ {p | ‖(fderiv ℝ f p) ![1, 0]‖ < M + 1}

def largeXRegion (f : Plane → ℝ) (B : Set Plane) (M : ℝ) : Set Plane :=
  B ∩ {p | M < ‖(fderiv ℝ f p) ![1, 0]‖}

/-- **Finite area with an unbounded first partial.**  The second partial is bounded and
height-first projection is injective.  The two overlapping open patches cover the base. -/
theorem H_surface_ne_top_of_bounded_partialY_inj {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B)) (hF : InjOn (heightFirst f) B)
    {M : ℝ} (hM : 1 ≤ M) (hy : ∀ p ∈ B, ‖(fderiv ℝ f p) ![0, 1]‖ ≤ M) :
    H 3 2 (surfaceParam f '' B) ≠ ⊤ := by
  have hDx : ContinuousOn (fun p => ((fderiv ℝ f p) ![1, 0])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hsmallOpen : IsOpen (smallXRegion f B M) :=
    isOpen_inter_gt_of_continuousOn hB hDx.norm (M + 1)
  have hlargeOpen : IsOpen (largeXRegion f B M) :=
    isOpen_inter_lt_of_continuousOn hB hDx.norm M
  let K : NNReal := ⟨2 * M + 1, by positivity⟩
  have hK : 1 ≤ K := by
    change (1 : ℝ) ≤ 2 * M + 1
    nlinarith
  have hsmall : H 3 2 (surfaceParam f '' smallXRegion f B M) ≠ ⊤ := by
    apply H_surface_ne_top_of_bounded_partials hsmallOpen
      (hBbdd.subset inter_subset_left) (hf.mono inter_subset_left) hK
    rintro p ⟨hpB, hpx⟩
    have hpy := hy p hpB
    change ‖(fderiv ℝ f p) ![1, 0]‖ + ‖(fderiv ℝ f p) ![0, 1]‖ ≤ 2 * M + 1
    change ‖(fderiv ℝ f p) ![1, 0]‖ < M + 1 at hpx
    linarith
  have hlarge : H 3 2 (surfaceParam f '' largeXRegion f B M) ≠ ⊤ := by
    apply H_inverseSurface_ne_top hlargeOpen (hBbdd.subset inter_subset_left)
      (hf.mono inter_subset_left) (hF.mono inter_subset_left)
      (hfbbdd.subset (image_mono inter_subset_left))
    · rintro p ⟨hpB, hpx⟩
      change M < ‖(fderiv ℝ f p) ![1, 0]‖ at hpx
      have := hM.trans_lt hpx
      simpa only [Real.norm_eq_abs] using this.le
    · rintro p ⟨hpB, hpx⟩
      change M < ‖(fderiv ℝ f p) ![1, 0]‖ at hpx
      have hpy := hy p hpB
      rw [Real.norm_eq_abs] at hpy hpx
      nlinarith
  have hcover : B = smallXRegion f B M ∪ largeXRegion f B M := by
    ext p
    simp only [smallXRegion, largeXRegion, mem_union, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro hp
      by_cases hx : ‖(fderiv ℝ f p) ![1, 0]‖ < M + 1
      · exact Or.inl ⟨hp, hx⟩
      · refine Or.inr ⟨hp, ?_⟩
        push_neg at hx
        linarith
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  rw [hcover, image_union]
  exact measure_union_ne_top hsmall hlarge


lemma isOpen_inter_lt_of_continuousOn₂ {B : Set Plane} {g h : Plane → ℝ}
    (hB : IsOpen B) (hg : ContinuousOn g B) (hh : ContinuousOn h B) :
    IsOpen (B ∩ {p | g p < h p}) := by
  have ho := isOpen_inter_lt_of_continuousOn hB (hh.sub hg) 0
  convert ho using 1
  ext p
  simp only [mem_inter_iff, mem_setOf_eq, Pi.sub_apply]
  constructor
  · rintro ⟨hp, hph⟩
    exact ⟨hp, by linarith⟩
  · rintro ⟨hp, hph⟩
    exact ⟨hp, by linarith⟩

/-- Three overlapping regions determined by the two coordinate partials. -/
def smallBothRegion (f : Plane → ℝ) (B : Set Plane) : Set Plane :=
  (B ∩ {p | ‖(fderiv ℝ f p) ![1, 0]‖ < 2}) ∩
    {p | ‖(fderiv ℝ f p) ![0, 1]‖ < 2}

def dominantXRegion (f : Plane → ℝ) (B : Set Plane) : Set Plane :=
  (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![1, 0]‖}) ∩
    {p | ‖(fderiv ℝ f p) ![0, 1]‖ < 2 * ‖(fderiv ℝ f p) ![1, 0]‖}

def dominantYRegion (f : Plane → ℝ) (B : Set Plane) : Set Plane :=
  (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖}) ∩
    {p | ‖(fderiv ℝ f p) ![1, 0]‖ < 2 * ‖(fderiv ℝ f p) ![0, 1]‖}

/-- **Finite \(H^2\) without any derivative bound.**  Height-first and height-second
projection injectivity is needed only on the corresponding large-partial region. -/
theorem H_surface_ne_top_of_large_injective_coordinate_projections
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hFX : InjOn (heightFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![1, 0]‖}))
    (hFY : InjOn (sideFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖})) :
    H 3 2 (surfaceParam f '' B) ≠ ⊤ := by
  have hDx : ContinuousOn (fun p => ((fderiv ℝ f p) ![1, 0])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hDy : ContinuousOn (fun p => ((fderiv ℝ f p) ![0, 1])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hsmallOpen : IsOpen (smallBothRegion f B) :=
    isOpen_inter_gt_of_continuousOn
      (isOpen_inter_gt_of_continuousOn hB hDx.norm 2) (hDy.norm.mono inter_subset_left) 2
  have hlargeXOpen : IsOpen (dominantXRegion f B) :=
    isOpen_inter_lt_of_continuousOn₂
      (isOpen_inter_lt_of_continuousOn hB hDx.norm 1) (hDy.norm.mono inter_subset_left)
      ((continuousOn_const.mul hDx.norm).mono inter_subset_left)
  have hlargeYOpen : IsOpen (dominantYRegion f B) :=
    isOpen_inter_lt_of_continuousOn₂
      (isOpen_inter_lt_of_continuousOn hB hDy.norm 1) (hDx.norm.mono inter_subset_left)
      ((continuousOn_const.mul hDy.norm).mono inter_subset_left)
  have hsmallB : smallBothRegion f B ⊆ B := fun p hp => hp.1.1
  have hlargeXB : dominantXRegion f B ⊆ B := fun p hp => hp.1.1
  have hlargeYB : dominantYRegion f B ⊆ B := fun p hp => hp.1.1
  have hlargeXInj : InjOn (heightFirst f) (dominantXRegion f B) := by
    apply hFX.mono
    rintro p ⟨⟨hpB, hx⟩, hxy⟩
    exact ⟨hpB, hx⟩
  have hlargeYInj : InjOn (sideFirst f) (dominantYRegion f B) := by
    apply hFY.mono
    rintro p ⟨⟨hpB, hy⟩, hyx⟩
    exact ⟨hpB, hy⟩
  have hsmall : H 3 2 (surfaceParam f '' smallBothRegion f B) ≠ ⊤ := by
    apply H_surface_ne_top_of_bounded_partials hsmallOpen
      (hBbdd.subset hsmallB) (hf.mono hsmallB) (by norm_num : (1 : NNReal) ≤ 4)
    rintro p ⟨⟨hpB, hx⟩, hy⟩
    change ‖(fderiv ℝ f p) ![1, 0]‖ < 2 at hx
    change ‖(fderiv ℝ f p) ![0, 1]‖ < 2 at hy
    change ‖(fderiv ℝ f p) ![1, 0]‖ + ‖(fderiv ℝ f p) ![0, 1]‖ ≤ (4 : ℝ)
    linarith
  have hlargeX : H 3 2 (surfaceParam f '' dominantXRegion f B) ≠ ⊤ := by
    apply H_inverseSurface_ne_top hlargeXOpen (hBbdd.subset hlargeXB)
      (hf.mono hlargeXB) hlargeXInj
      (hfbbdd.subset (image_mono hlargeXB))
    · rintro p ⟨⟨hpB, hx⟩, hxy⟩
      change 1 < ‖(fderiv ℝ f p) ![1, 0]‖ at hx
      simpa only [Real.norm_eq_abs] using hx.le
    · rintro p ⟨⟨hpB, hx⟩, hxy⟩
      change ‖(fderiv ℝ f p) ![0, 1]‖ < 2 * ‖(fderiv ℝ f p) ![1, 0]‖ at hxy
      simpa only [Real.norm_eq_abs] using hxy.le
  have hlargeY : H 3 2 (surfaceParam f '' dominantYRegion f B) ≠ ⊤ := by
    apply H_inverseSurfaceY_ne_top hlargeYOpen (hBbdd.subset hlargeYB)
      (hf.mono hlargeYB) hlargeYInj
      (hfbbdd.subset (image_mono hlargeYB))
    · rintro p ⟨⟨hpB, hy⟩, hyx⟩
      change 1 < ‖(fderiv ℝ f p) ![0, 1]‖ at hy
      simpa only [Real.norm_eq_abs] using hy.le
    · rintro p ⟨⟨hpB, hy⟩, hyx⟩
      change ‖(fderiv ℝ f p) ![1, 0]‖ < 2 * ‖(fderiv ℝ f p) ![0, 1]‖ at hyx
      simpa only [Real.norm_eq_abs] using hyx.le
  have hcover : B = smallBothRegion f B ∪ dominantXRegion f B ∪ dominantYRegion f B := by
    ext p
    simp only [smallBothRegion, dominantXRegion, dominantYRegion, mem_union,
      mem_inter_iff, mem_setOf_eq]
    constructor
    · intro hpB
      by_cases hx0 : ‖(fderiv ℝ f p) ![1, 0]‖ < 2
      · by_cases hy0 : ‖(fderiv ℝ f p) ![0, 1]‖ < 2
        · exact Or.inl (Or.inl ⟨⟨hpB, hx0⟩, hy0⟩)
        · refine Or.inr ⟨⟨hpB, ?_⟩, ?_⟩
          · push_neg at hy0
            linarith
          · push_neg at hy0
            nlinarith [norm_nonneg ((fderiv ℝ f p) ![0, 1])]
      · by_cases hxy : ‖(fderiv ℝ f p) ![0, 1]‖ <
            2 * ‖(fderiv ℝ f p) ![1, 0]‖
        · exact Or.inl (Or.inr ⟨⟨hpB, by push_neg at hx0; linarith⟩, hxy⟩)
        · refine Or.inr ⟨⟨hpB, ?_⟩, ?_⟩
          · push_neg at hx0 hxy
            nlinarith [norm_nonneg ((fderiv ℝ f p) ![1, 0])]
          · push_neg at hx0 hxy
            nlinarith [norm_nonneg ((fderiv ℝ f p) ![0, 1])]
    · rintro (h | h)
      · rcases h with h | h
        · exact h.1.1
        · exact h.1.1
      · exact h.1.1
  rw [hcover, image_union, image_union]
  exact measure_union_ne_top (measure_union_ne_top hsmall hlargeX) hlargeY

/-- Strict monotonicity on every horizontal section of the base. -/
def HorizontalStrictMonoOn (f : Plane → ℝ) (B : Set Plane) : Prop :=
  ∀ y, StrictMonoOn (fun x => f ![x, y]) {x | ![x, y] ∈ B}

lemma injOn_heightFirst_of_horizontalStrictMono {f : Plane → ℝ} {B : Set Plane}
    (hmono : HorizontalStrictMonoOn f B) : InjOn (heightFirst f) B := by
  have heta (p : Plane) : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> simp
  intro p hp q hq heq
  have hy : p 1 = q 1 := by
    have h := congrArg (fun r : Plane => r 1) heq
    exact h
  have hff : f p = f q := congrArg (fun r : Plane => r 0) heq
  have hx : p 0 = q 0 := by
    apply (hmono (p 1)).injOn
    · change ![p 0, p 1] ∈ B
      rw [heta]
      exact hp
    · change ![q 0, p 1] ∈ B
      rw [hy]
      change ![q 0, q 1] ∈ B
      rw [heta]
      exact hq
    · change f ![p 0, p 1] = f ![q 0, p 1]
      calc
        f ![p 0, p 1] = f p := by rw [heta]
        _ = f q := hff
        _ = f ![q 0, p 1] := by
          rw [hy]
          change f q = f ![q 0, q 1]
          rw [heta]
  funext i
  fin_cases i
  · exact hx
  · exact hy

/-- Finite area for a surface with bounded second partial and strictly increasing
horizontal sections. -/
theorem H_surface_ne_top_of_bounded_partialY_horizontalStrictMono
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B)) (hmono : HorizontalStrictMonoOn f B)
    {M : ℝ} (hM : 1 ≤ M) (hy : ∀ p ∈ B, ‖(fderiv ℝ f p) ![0, 1]‖ ≤ M) :
    H 3 2 (surfaceParam f '' B) ≠ ⊤ :=
  H_surface_ne_top_of_bounded_partialY_inj hB hBbdd hf hfbbdd
    (injOn_heightFirst_of_horizontalStrictMono hmono) hM hy

lemma surfaceParam_eq_snocPt (f : Plane → ℝ) (p : Plane) :
    surfaceParam f p = snocPt p (f p) := by
  funext i
  fin_cases i <;> simp [surfaceParam, snocPt]

lemma surfaceParam_image_eq_graphOn (f : Plane → ℝ) (B : Set Plane) :
    surfaceParam f '' B = graphOn f ∩ {p | init p ∈ B} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [surfaceParam_eq_snocPt]
    simp [graphOn, hx]
  · intro hp
    refine ⟨init p, hp.2, ?_⟩
    rw [surfaceParam_eq_snocPt]
    change snocPt (init (p)) (f (init p)) = p
    rw [hp.1]
    exact snocPt_init_lastCoord p

/-- The weaker global-injectivity form of the three-patch theorem. -/
theorem H_surface_ne_top_of_injective_coordinate_projections
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hFX : InjOn (heightFirst f) B) (hFY : InjOn (sideFirst f) B) :
    H 3 2 (surfaceParam f '' B) ≠ ⊤ :=
  H_surface_ne_top_of_large_injective_coordinate_projections hB hBbdd hf hfbbdd
    (hFX.mono inter_subset_left) (hFY.mono inter_subset_left)

/-- Standard `graphOn` form: finite area with injective coordinate projections. -/
theorem H_graphOn_ne_top_of_injective_coordinate_projections
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hFX : InjOn (heightFirst f) B) (hFY : InjOn (sideFirst f) B) :
    H 3 2 (graphOn f ∩ {p | init p ∈ B}) ≠ ⊤ := by
  rw [← surfaceParam_image_eq_graphOn]
  exact H_surface_ne_top_of_injective_coordinate_projections
    hB hBbdd hf hfbbdd hFX hFY


/-- Standard `graphOn` form of the bounded-second-partial monotonicity theorem. -/
theorem H_graphOn_ne_top_of_bounded_partialY_horizontalStrictMono
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B)) (hmono : HorizontalStrictMonoOn f B)
    {M : ℝ} (hM : 1 ≤ M) (hy : ∀ p ∈ B, ‖(fderiv ℝ f p) ![0, 1]‖ ≤ M) :
    H 3 2 (graphOn f ∩ {p | init p ∈ B}) ≠ ⊤ := by
  rw [← surfaceParam_image_eq_graphOn]
  exact H_surface_ne_top_of_bounded_partialY_horizontalStrictMono
    hB hBbdd hf hfbbdd hmono hM hy

/-- Strict monotonicity on every vertical section of the base. -/
def VerticalStrictMonoOn (f : Plane → ℝ) (B : Set Plane) : Prop :=
  ∀ x, StrictMonoOn (fun y => f ![x, y]) {y | ![x, y] ∈ B}

lemma injOn_sideFirst_of_verticalStrictMono {f : Plane → ℝ} {B : Set Plane}
    (hmono : VerticalStrictMonoOn f B) : InjOn (sideFirst f) B := by
  have heta (p : Plane) : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> simp
  intro p hp q hq heq
  have hx : p 0 = q 0 := by
    have h := congrArg (fun r : Plane => r 0) heq
    exact h
  have hff : f p = f q := congrArg (fun r : Plane => r 1) heq
  have hy : p 1 = q 1 := by
    apply (hmono (p 0)).injOn
    · change ![p 0, p 1] ∈ B
      rw [heta]
      exact hp
    · change ![p 0, q 1] ∈ B
      rw [hx]
      change ![q 0, q 1] ∈ B
      rw [heta]
      exact hq
    · change f ![p 0, p 1] = f ![p 0, q 1]
      calc
        f ![p 0, p 1] = f p := by rw [heta]
        _ = f q := hff
        _ = f ![p 0, q 1] := by
          rw [hx]
          change f q = f ![q 0, q 1]
          rw [heta]
  funext i
  fin_cases i
  · exact hx
  · exact hy

/-- Finite area for bounded \(C^1\) surfaces whose horizontal and vertical sections are
all strictly monotone.  Neither partial derivative is required to be bounded. -/
theorem H_graphOn_ne_top_of_separatelyStrictMono
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hmonoX : HorizontalStrictMonoOn f B) (hmonoY : VerticalStrictMonoOn f B) :
    H 3 2 (graphOn f ∩ {p | init p ∈ B}) ≠ ⊤ :=
  H_graphOn_ne_top_of_injective_coordinate_projections hB hBbdd hf hfbbdd
    (injOn_heightFirst_of_horizontalStrictMono hmonoX)
    (injOn_sideFirst_of_verticalStrictMono hmonoY)

lemma contDiffOn_surfaceParam {f : Plane → ℝ} {B : Set Plane}
    (hf : ContDiffOn ℝ 1 f B) : ContDiffOn ℝ 1 (surfaceParam f) B := by
  apply contDiffOn_pi'
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffOn
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contDiffOn
  · exact hf

/-- Full Definition-5.5 rectifiability with injective coordinate projections. -/
theorem isHJRctifiable_graphOn_of_injective_coordinate_projections
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hFX : InjOn (heightFirst f) B) (hFY : InjOn (sideFirst f) B) :
    IsHJRctifiable (graphOn f ∩ {p | init p ∈ B}) 2 := by
  rw [← surfaceParam_image_eq_graphOn]
  exact (countableJRectification_image_of_contDiffOn hB
    (contDiffOn_surfaceParam hf)).isHJRctifiable
      (H_surface_ne_top_of_injective_coordinate_projections
        hB hBbdd hf hfbbdd hFX hFY)

/-- Full Definition-5.5 rectifiability for bounded \(C^1\) surfaces with separately
strictly monotone horizontal and vertical sections. -/
theorem isHJRctifiable_graphOn_of_separatelyStrictMono
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hmonoX : HorizontalStrictMonoOn f B) (hmonoY : VerticalStrictMonoOn f B) :
    IsHJRctifiable (graphOn f ∩ {p | init p ∈ B}) 2 :=
  isHJRctifiable_graphOn_of_injective_coordinate_projections hB hBbdd hf hfbbdd
    (injOn_heightFirst_of_horizontalStrictMono hmonoX)
    (injOn_sideFirst_of_verticalStrictMono hmonoY)

/-- The derivative of the vertical line `(x,y)`. -/
def verticalDir : ℝ →L[ℝ] Plane :=
  ContinuousLinearMap.pi ![0, ContinuousLinearMap.id ℝ ℝ]

@[simp] lemma verticalDir_apply (y : ℝ) : verticalDir y = ![0, y] := by
  funext i
  fin_cases i <;> simp [verticalDir]

lemma hasDerivAt_verticalLine (x y : ℝ) :
    HasDerivAt (fun t => ![x, t]) ![0, 1] y := by
  have h := (verticalDir.hasDerivAt (x := y)).add_const ![x, 0]
  simpa [verticalDir_apply, Matrix.add_apply] using h

lemma hasDerivAt_verticalSlice {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun y => f ![p 0, y]) ((fderiv ℝ f p) ![0, 1]) (p 1) := by
  have heta : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> simp
  have hfp : DifferentiableAt ℝ f ![p 0, p 1] := by rwa [heta]
  have h := hfp.hasFDerivAt.comp_hasDerivAt (p 1) (hasDerivAt_verticalLine (p 0) (p 1))
  simpa only [Function.comp_def, heta] using h

def VerticalMonoOn (f : Plane → ℝ) (B : Set Plane) : Prop :=
  ∀ x, MonotoneOn (fun y => f ![x, y]) {y | ![x, y] ∈ B}

def OrdConnectedVertical (B : Set Plane) : Prop :=
  ∀ x, OrdConnected {y | ![x, y] ∈ B}

lemma injOn_sideFirst_large_of_verticalMono {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hmono : VerticalMonoOn f B) (hconn : OrdConnectedVertical B) :
    InjOn (sideFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖}) := by
  have heta (p : Plane) : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> simp
  rintro p ⟨hpB, hpy⟩ q ⟨hqB, hqy⟩ heq
  change 1 < ‖(fderiv ℝ f p) ![0, 1]‖ at hpy
  change 1 < ‖(fderiv ℝ f q) ![0, 1]‖ at hqy
  have hxRaw := congrArg (fun r : Plane => r 0) heq
  change p 0 = q 0 at hxRaw
  have hx : p 0 = q 0 := hxRaw
  have hffRaw := congrArg (fun r : Plane => r 1) heq
  change f p = f q at hffRaw
  have hff : f p = f q := hffRaw
  have hfd (r : Plane) (hr : r ∈ B) : DifferentiableAt ℝ f r :=
    (hf.contDiffAt (hB.mem_nhds hr)).differentiableAt one_ne_zero
  have hy : p 1 = q 1 := by
    rcases lt_trichotomy (p 1) (q 1) with hlt | heq | hgt
    · exfalso
      have hpS : p 1 ∈ {y | ![p 0, y] ∈ B} := by
        change ![p 0, p 1] ∈ B
        rw [heta]
        exact hpB
      have hqS : q 1 ∈ {y | ![p 0, y] ∈ B} := by
        change ![p 0, q 1] ∈ B
        rw [hx, heta]
        exact hqB
      have hend : f ![p 0, p 1] = f ![p 0, q 1] := by
        calc
          f ![p 0, p 1] = f p := by rw [heta]
          _ = f q := hff
          _ = f ![p 0, q 1] := by rw [hx, heta]
      have hzero := eq_zero_of_monotoneOn_eq_of_lt (hconn (p 0))
        (hmono (p 0)) hpS hqS hlt hend (hasDerivAt_verticalSlice (hfd p hpB))
      rw [hzero, norm_zero] at hpy
      linarith
    · exact heq
    · exfalso
      have hpS : q 1 ∈ {y | ![q 0, y] ∈ B} := by
        change ![q 0, q 1] ∈ B
        rw [heta]
        exact hqB
      have hqS : p 1 ∈ {y | ![q 0, y] ∈ B} := by
        change ![q 0, p 1] ∈ B
        rw [← hx, heta]
        exact hpB
      have hend : f ![q 0, q 1] = f ![q 0, p 1] := by
        calc
          f ![q 0, q 1] = f q := by rw [heta]
          _ = f p := hff.symm
          _ = f ![q 0, p 1] := by rw [← hx, heta]
      have hzero := eq_zero_of_monotoneOn_eq_of_lt (hconn (q 0))
        (hmono (q 0)) hpS hqS hgt hend (hasDerivAt_verticalSlice (hfd q hqB))
      rw [hzero, norm_zero] at hqy
      linarith
  funext i
  fin_cases i
  · exact hx
  · exact hy

/-- Finite area with ordinary coordinatewise monotonicity on order-connected slices.
Strict monotonicity and bounded derivatives are not required. -/
theorem H_graphOn_ne_top_of_coordinateMono {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hmonoX : HorizontalMonoOn f B) (hmonoY : VerticalMonoOn f B)
    (hconnX : OrdConnectedHorizontal B) (hconnY : OrdConnectedVertical B) :
    H 3 2 (graphOn f ∩ {p | init p ∈ B}) ≠ ⊤ := by
  rw [← surfaceParam_image_eq_graphOn]
  exact H_surface_ne_top_of_large_injective_coordinate_projections
    hB hBbdd hf hfbbdd
    (injOn_heightFirst_large_of_horizontalMono hB hf hmonoX hconnX)
    (injOn_sideFirst_large_of_verticalMono hB hf hmonoY hconnY)

/-- Full rectifiability with ordinary coordinatewise monotonicity on order-connected slices. -/
theorem isHJRctifiable_graphOn_of_coordinateMono {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hmonoX : HorizontalMonoOn f B) (hmonoY : VerticalMonoOn f B)
    (hconnX : OrdConnectedHorizontal B) (hconnY : OrdConnectedVertical B) :
    IsHJRctifiable (graphOn f ∩ {p | init p ∈ B}) 2 := by
  rw [← surfaceParam_image_eq_graphOn]
  exact (countableJRectification_image_of_contDiffOn hB
    (contDiffOn_surfaceParam hf)).isHJRctifiable
      (H_surface_ne_top_of_large_injective_coordinate_projections
        hB hBbdd hf hfbbdd
        (injOn_heightFirst_large_of_horizontalMono hB hf hmonoX hconnX)
        (injOn_sideFirst_large_of_verticalMono hB hf hmonoY hconnY))

lemma ordConnectedHorizontal_of_convex {B : Set Plane} (hB : Convex ℝ B) :
    OrdConnectedHorizontal B := by
  intro y
  apply Convex.ordConnected
  intro a ha b hb u v hu hv huv
  have h := hB ha hb hu hv huv
  change ![u * a + v * b, y] ∈ B
  simpa [← add_mul, huv] using h

lemma ordConnectedVertical_of_convex {B : Set Plane} (hB : Convex ℝ B) :
    OrdConnectedVertical B := by
  intro x
  apply Convex.ordConnected
  intro a ha b hb u v hu hv huv
  have h := hB ha hb hu hv huv
  change ![x, u * a + v * b] ∈ B
  simpa [← add_mul, huv] using h

/-- Convex-base form of the coordinate-monotone rectifiability theorem. -/
theorem isHJRctifiable_graphOn_of_coordinateMono_convex
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBconv : Convex ℝ B) (hBbdd : Bornology.IsBounded B)
    (hf : ContDiffOn ℝ 1 f B) (hfbbdd : Bornology.IsBounded (f '' B))
    (hmonoX : HorizontalMonoOn f B) (hmonoY : VerticalMonoOn f B) :
    IsHJRctifiable (graphOn f ∩ {p | init p ∈ B}) 2 :=
  isHJRctifiable_graphOn_of_coordinateMono hB hBbdd hf hfbbdd hmonoX hmonoY
    (ordConnectedHorizontal_of_convex hBconv) (ordConnectedVertical_of_convex hBconv)

/-- A finite cover by patches to which the inverse-coordinate area theorem applies.
This is the precise analytic input needed from a future cell-decomposition argument. -/
def FiniteProjectionChartCover (f : Plane → ℝ) (B : Set Plane) : Prop :=
  ∃ T : Set (Set Plane), T.Finite ∧ B ⊆ ⋃₀ T ∧
    ∀ C ∈ T, IsOpen C ∧ Bornology.IsBounded C ∧ ContDiffOn ℝ 1 f C ∧
      Bornology.IsBounded (f '' C) ∧
      InjOn (heightFirst f) (C ∩ {p | 1 < ‖(fderiv ℝ f p) ![1, 0]‖}) ∧
      InjOn (sideFirst f) (C ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖})

/-- Finiteness from a finite projection-chart cover. -/
theorem H_graphOn_ne_top_of_finiteProjectionChartCover
    {f : Plane → ℝ} {B : Set Plane} (hcover : FiniteProjectionChartCover f B) :
    H 3 2 (graphOn f ∩ {p | init p ∈ B}) ≠ ⊤ := by
  obtain ⟨T, hTf, hBT, hT⟩ := hcover
  have hsubs : surfaceParam f '' B ⊆ ⋃ C ∈ T, surfaceParam f '' C := by
    rintro q ⟨p, hp, rfl⟩
    obtain ⟨C, hCT, hpC⟩ := hBT hp
    simp only [mem_iUnion]
    exact ⟨C, hCT, p, hpC, rfl⟩
  rw [← surfaceParam_image_eq_graphOn]
  apply ne_top_of_le_ne_top ?_ (measure_mono hsubs)
  apply measure_biUnion_ne_top hTf
  intro C hCT
  obtain ⟨hCopen, hCbdd, hfC, hfCbdd, hFX, hFY⟩ := hT C hCT
  exact H_surface_ne_top_of_large_injective_coordinate_projections
    hCopen hCbdd hfC hfCbdd hFX hFY

#print axioms CountingOMinimal.FinitenessTwo.H_inverseSurface_ne_top
#print axioms CountingOMinimal.FinitenessTwo.inverseSurfaceParam_image

#print axioms CountingOMinimal.FinitenessTwo.H_surface_ne_top_of_bounded_partialY_inj
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_of_bounded_partialY_horizontalStrictMono

#print axioms CountingOMinimal.FinitenessTwo.H_inverseSurfaceY_ne_top
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_of_injective_coordinate_projections
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_of_separatelyStrictMono

#print axioms CountingOMinimal.FinitenessTwo.isHJRctifiable_graphOn_of_injective_coordinate_projections
#print axioms CountingOMinimal.FinitenessTwo.isHJRctifiable_graphOn_of_separatelyStrictMono

#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_of_coordinateMono
#print axioms CountingOMinimal.FinitenessTwo.isHJRctifiable_graphOn_of_coordinateMono

#print axioms CountingOMinimal.FinitenessTwo.isHJRctifiable_graphOn_of_coordinateMono_convex

#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_of_finiteProjectionChartCover
#print axioms CountingOMinimal.FinitenessTwo.H_surface_ne_top_of_large_injective_coordinate_projections
