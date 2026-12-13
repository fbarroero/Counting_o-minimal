/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: surfaces of revolution are finitely 2-rectifiable

Paper context: §5, Proposition 5.6, through `Ruled.boundedCellTwoFiniteRectification_of_graph`.
A further structured family of the last `d = 2` shape, not covered by the ruled, additive, product,
tensor or oblique-ruled theorems: bounded definable surfaces of revolution.

* `Revolution.isJRectifiable_revolutionImage`, `finiteJRectification_revolutionImage` — the
  revolution of a rectifiable meridian curve is a rectifiable surface: the revolution map
  `(ρ, θ) ↦ (ρ cos θ, ρ sin θ, f ρ)` is Lipschitz on bounded `ρ`, and `revolutionImage_sUnion`
  distributes over unions;
* `Revolution.finiteJRectification_radialGraph_of_definable`,
  `finiteJRectification_radialGraph_Ico_of_definable` — for definable `f` and a bound on it, the
  radial graph `{(x, y, f (√(x²+y²)))}` over an annulus (open, or half-open at the inner radius) is a
  finite exact union of bounded Lipschitz images;
* `finiteJRectification_radialGraph_bounded` / `isHJRctifiable_radialGraph_bounded` — the same from
  *boundedness of the surface alone*, the bound on `f` being derived
  (`exists_abs_bound_of_radialGraph_isBounded`), with the `Ico` variants for a disc
  (`0 ≤ a`, inner radius included);
* `finiteJRectification_meridianCurve_of_definable`, `revolution_meridianCurve_eq_radialGraph` —
  the meridian curve description that connects the two.

Not covered: arbitrary defining functions and arbitrary two-cells.

Provenance: swarm `smxelpo2m`, member m6; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import Extras.Supplements.Section5.TensorSurfaces
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace CountingOMinimal
namespace Revolution

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

/-- Rotate a plane curve in the `(r,z)` plane through angles in `J`. -/
def revolutionImage (A : Set (Space 2)) (J : Set ℝ) : Set (Space 3) :=
  {q | ∃ p ∈ A, ∃ θ ∈ J, q 0 = p 0 * Real.cos θ ∧
    q 1 = p 0 * Real.sin θ ∧ q 2 = p 1}

/-- The rotation of a curve chart, on `Ruled.ruledParamDomain B J`. -/
def revolutionParam (φ : Space 1 → Space 2) (p : Space 2) : Space 3 :=
  ![φ (init p) 0 * Real.cos (lastCoord p),
    φ (init p) 0 * Real.sin (lastCoord p), φ (init p) 1]

lemma revolutionParam_image (B : Set (Space 1)) (J : Set ℝ)
    (φ : Space 1 → Space 2) :
    revolutionParam φ '' Ruled.ruledParamDomain B J =
      revolutionImage (φ '' B) J := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨φ (init p), ⟨init p, hp.1, rfl⟩, lastCoord p, hp.2, ?_, ?_, ?_⟩ <;>
      simp [revolutionParam]
  · rintro ⟨r, ⟨x, hxB, rfl⟩, θ, hθ, hq0, hq1, hq2⟩
    let p : Space 2 := snocPt x θ
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · simpa [p] using hxB
    · simpa [p] using hθ
    · funext i
      fin_cases i
      · simpa [revolutionParam, p] using hq0.symm
      · simpa [revolutionParam, p] using hq1.symm
      · simpa [revolutionParam, p] using hq2.symm

/-- Rotating a curve chart is Lipschitz on every bounded angular parameter set.
Only the radial coordinate bound is needed; sine and cosine supply the other
bounds in the product estimate. -/
lemma lipschitzOnWith_revolutionParam {B : Set (Space 1)} {J : Set ℝ}
    {φ : Space 1 → Space 2} {L C : NNReal}
    (hφ : LipschitzOnWith L φ B) (hφb : ∀ u ∈ B, |φ u 0| ≤ (C : ℝ)) :
    LipschitzOnWith (C + L) (revolutionParam φ)
      (Ruled.ruledParamDomain B J) := by
  let D := Ruled.ruledParamDomain B J
  have hcoord (j : Fin 2) :
      LipschitzOnWith L (fun p : Space 2 => φ (init p) j) D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    calc
      dist (φ (init p) j) (φ (init q) j) ≤ dist (φ (init p)) (φ (init q)) :=
        dist_le_pi_dist _ _ _
      _ ≤ (L : ℝ) * dist (init p) (init q) := hφ.dist_le_mul _ hp.1 _ hq.1
      _ ≤ (L : ℝ) * dist p q :=
        mul_le_mul_of_nonneg_left (dist_init_le p q) L.coe_nonneg
  have hcos : LipschitzOnWith 1 (fun p : Space 2 => Real.cos (lastCoord p)) D := by
    have h := Real.lipschitzWith_cos.comp_lipschitzOnWith
      (lipschitzWith_lastCoord (n := 1)).lipschitzOnWith (s := D)
    simpa [Function.comp_def] using h
  have hsin : LipschitzOnWith 1 (fun p : Space 2 => Real.sin (lastCoord p)) D := by
    have h := Real.lipschitzWith_sin.comp_lipschitzOnWith
      (lipschitzWith_lastCoord (n := 1)).lipschitzOnWith (s := D)
    simpa [Function.comp_def] using h
  have hx : LipschitzOnWith (C + L)
      (fun p : Space 2 => φ (init p) 0 * Real.cos (lastCoord p)) D := by
    simpa using lipschitzOnWith_mul_of_bounded (Rg := 1) (hcoord 0) hcos
      (fun p hp => hφb (init p) hp.1) (fun _ _ => Real.abs_cos_le_one _)
  have hy : LipschitzOnWith (C + L)
      (fun p : Space 2 => φ (init p) 0 * Real.sin (lastCoord p)) D := by
    simpa using lipschitzOnWith_mul_of_bounded (Rg := 1) (hcoord 0) hsin
      (fun p hp => hφb (init p) hp.1) (fun _ _ => Real.abs_sin_le_one _)
  have hz : LipschitzOnWith (C + L) (fun p : Space 2 => φ (init p) 1) D :=
    (hcoord 1).weaken (by simp)
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  apply (dist_pi_le_iff (mul_nonneg (C + L).coe_nonneg dist_nonneg)).2
  intro i
  fin_cases i
  · simpa [revolutionParam] using hx.dist_le_mul p hp q hq
  · simpa [revolutionParam] using hy.dist_le_mul p hp q hq
  · simpa [revolutionParam] using hz.dist_le_mul p hp q hq

/-- A one-dimensional Lipschitz image rotated through a bounded angular set is
an exact two-dimensional Lipschitz image. -/
theorem isJRectifiable_revolutionImage {A : Set (Space 2)} {J : Set ℝ}
    (hA : IsJRectifiable A 1) (hJ : Bornology.IsBounded J) :
    IsJRectifiable (revolutionImage A J) 2 := by
  obtain ⟨B, L, φ, hB, hφ, himage⟩ := hA
  obtain ⟨C, hC0, hC⟩ := Ruled.exists_coord_bound_of_bounded
    (Ruled.IsJRectifiable.isBounded ⟨B, L, φ, hB, hφ, himage⟩)
  let Cn : NNReal := ⟨C, hC0⟩
  have hφb : ∀ u ∈ B, |φ u 0| ≤ (Cn : ℝ) := by
    intro u hu
    exact hC (φ u) (by rw [← himage]; exact ⟨u, hu, rfl⟩) 0
  exact ⟨Ruled.ruledParamDomain B J, Cn + L, revolutionParam φ,
    Ruled.isBounded_ruledParamDomain hB hJ,
    lipschitzOnWith_revolutionParam hφ hφb,
    by rw [revolutionParam_image, himage]⟩

lemma revolutionImage_sUnion (T : Set (Set (Space 2))) (J : Set ℝ) :
    revolutionImage (⋃₀ T) J = ⋃₀ ((fun A => revolutionImage A J) '' T) := by
  ext q
  constructor
  · rintro ⟨p, ⟨A, hAT, hpA⟩, θ, hθ, hq0, hq1, hq2⟩
    exact ⟨revolutionImage A J, ⟨A, hAT, rfl⟩, ⟨p, hpA, θ, hθ, hq0, hq1, hq2⟩⟩
  · rintro ⟨B, ⟨A, hAT, rfl⟩, ⟨p, hpA, θ, hθ, hq0, hq1, hq2⟩⟩
    exact ⟨p, ⟨A, hAT, hpA⟩, θ, hθ, hq0, hq1, hq2⟩

/-- Finite exact curve rectifications rotate to finite exact surface
rectifications, with one surface chart for each curve chart. -/
theorem finiteJRectification_revolutionImage {A : Set (Space 2)} {J : Set ℝ}
    (hA : Ruled.FiniteJRectification A 1) (hJ : Bornology.IsBounded J) :
    Ruled.FiniteJRectification (revolutionImage A J) 2 := by
  obtain ⟨T, hTf, hT, hAT⟩ := hA
  refine ⟨(fun B => revolutionImage B J) '' T, hTf.image _, ?_, ?_⟩
  · rintro B ⟨A, hAT, rfl⟩
    exact isJRectifiable_revolutionImage (hT A hAT) hJ
  · rw [hAT, revolutionImage_sUnion]

/-- Every bounded definable generating curve has a finitely 2-rectifiable
surface of revolution over every bounded angular parameter set. -/
theorem finiteJRectification_revolution_curve_bounded
    (S : OMinStructure) {γ : ℝ → Space 2}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hbdd : Bornology.IsBounded (γ '' Ioo a b))
    {J : Set ℝ} (hJ : Bornology.IsBounded J) :
    Ruled.FiniteJRectification (revolutionImage (γ '' Ioo a b) J) 2 :=
  finiteJRectification_revolutionImage
    (Ruled.finiteJRectification_curve_bounded S hγdef hab hbdd) hJ

/-- The same surface has finite two-dimensional Hausdorff measure and is
`(H²,2)`-rectifiable. -/
theorem isHJRctifiable_revolution_curve_bounded
    (S : OMinStructure) {γ : ℝ → Space 2}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hbdd : Bornology.IsBounded (γ '' Ioo a b))
    {J : Set ℝ} (hJ : Bornology.IsBounded J) :
    IsHJRctifiable (revolutionImage (γ '' Ioo a b) J) 2 :=
  (finiteJRectification_revolution_curve_bounded S hγdef hab hbdd hJ).isHJRctifiable

/-- A generating curve of a graph of revolution. -/
def meridianCurve (f : ℝ → ℝ) (r : ℝ) : Space 2 := ![r, f r]

/-- The graph `z = f (√(x²+y²))` with its radius constrained to `I`. -/
def radialGraph (f : ℝ → ℝ) (I : Set ℝ) : Set (Space 3) :=
  {q | Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ∈ I ∧
    q 2 = f (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))}

/-- On a nonnegative radial interval, rotation through `(-π,π]` is exactly the
usual radial graph.  Complex polar coordinates provide the angle at every
point, including zero. -/
lemma revolution_meridianCurve_eq_radialGraph_of_nonneg {f : ℝ → ℝ} {I : Set ℝ}
    (hI : ∀ r ∈ I, 0 ≤ r) :
    revolutionImage (meridianCurve f '' I) (Ioc (-Real.pi) Real.pi) =
      radialGraph f I := by
  ext q
  constructor
  · rintro ⟨p, ⟨r, hr, rfl⟩, θ, hθ, hq0, hq1, hq2⟩
    have hr0 : 0 ≤ r := hI r hr
    simp only [meridianCurve, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hq0 hq1 hq2
    have hsqrt : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) = r := by
      rw [hq0, hq1]
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc
          (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
              r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      rw [hsq, Real.sqrt_sq hr0]
    change Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ∈ I ∧
      q 2 = f (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))
    rw [hsqrt]
    exact ⟨hr, hq2⟩
  · rintro ⟨hr, hq2⟩
    let r := Real.sqrt (q 0 ^ 2 + q 1 ^ 2)
    let z : ℂ := (q 0 : ℂ) + (q 1 : ℂ) * Complex.I
    have hznorm : ‖z‖ = r := by
      simp [z, r, Complex.norm_def, Complex.normSq_add_mul_I]
    refine ⟨meridianCurve f r, ⟨r, hr, rfl⟩, z.arg, Complex.arg_mem_Ioc z, ?_, ?_, ?_⟩
    · have h := Complex.norm_mul_cos_arg z
      rw [hznorm] at h
      simpa [meridianCurve, z] using h.symm
    · have h := Complex.norm_mul_sin_arg z
      rw [hznorm] at h
      simpa [meridianCurve, z] using h.symm
    · simpa [meridianCurve, r] using hq2

lemma revolution_meridianCurve_eq_radialGraph {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) :
    revolutionImage (meridianCurve f '' Ioo a b) (Ioc (-Real.pi) Real.pi) =
      radialGraph f (Ioo a b) :=
  revolution_meridianCurve_eq_radialGraph_of_nonneg
    (fun _ hr => ha.trans hr.1.le)

/-- The meridian curve of a bounded definable function has a finite exact
one-dimensional rectification. -/
theorem finiteJRectification_meridianCurve_of_definable
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b C : ℝ} (hab : a < b) (hfC : ∀ r ∈ Ioo a b, |f r| ≤ C) :
    Ruled.FiniteJRectification (meridianCurve f '' Ioo a b) 1 := by
  let D : ℝ := |a| + |b| + |C|
  apply Ruled.finiteJRectification_curve_of_definable_coordinates S
    (C := D) (γ := meridianCurve f) ?_ hab (by positivity) ?_
  · intro i
    fin_cases i
    · simpa [meridianCurve] using Tensor.definable_graphF_id S
    · simpa [meridianCurve] using hf
  · intro r hr i
    have hrabs : |r| ≤ |a| + |b| := by
      rw [abs_le]
      constructor <;>
        linarith [hr.1, hr.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
    have hrD : |r| ≤ D := by
      exact hrabs.trans (by dsimp [D]; nlinarith [abs_nonneg C])
    have hfD : |f r| ≤ D := by
      calc
        |f r| ≤ C := hfC r hr
        _ ≤ D := by
          dsimp [D]
          nlinarith [le_abs_self C, abs_nonneg a, abs_nonneg b]
    fin_cases i
    · simpa [meridianCurve] using hrD
    · simpa [meridianCurve] using hfD

/-- Bounded definable radial graphs are finite exact unions of Lipschitz
images.  No continuity or differentiability is assumed on `f`; the only bound
is the stated bound on its generating values. -/
theorem finiteJRectification_radialGraph_of_definable
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b C : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hfC : ∀ r ∈ Ioo a b, |f r| ≤ C) :
    Ruled.FiniteJRectification (radialGraph f (Ioo a b)) 2 := by
  rw [← revolution_meridianCurve_eq_radialGraph ha]
  exact finiteJRectification_revolutionImage
    (finiteJRectification_meridianCurve_of_definable S hf hab hfC)
    (Metric.isBounded_Ioc _ _)

/-- The same conclusion holds when the nonnegative radial interval contains
its left endpoint.  In particular, `a = 0` gives the full punctured disk
together with its center. -/
theorem finiteJRectification_radialGraph_Ico_of_definable
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b C : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hfC : ∀ r ∈ Ioo a b, |f r| ≤ C) :
    Ruled.FiniteJRectification (radialGraph f (Ico a b)) 2 := by
  rw [← revolution_meridianCurve_eq_radialGraph_of_nonneg
    (I := Ico a b) (fun _ hr => ha.trans hr.1)]
  apply finiteJRectification_revolutionImage _ (Metric.isBounded_Ioc _ _)
  have hI : Ico a b = {a} ∪ Ioo a b := by
    ext r
    simp only [mem_Ico, mem_union, mem_singleton_iff, mem_Ioo]
    constructor
    · rintro ⟨har, hrb⟩
      rcases eq_or_lt_of_le har with har' | har'
      · exact Or.inl har'.symm
      · exact Or.inr ⟨har', hrb⟩
    · rintro (rfl | ⟨har, hrb⟩)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨har.le, hrb⟩
  rw [hI, Set.image_union]
  apply Ruled.FiniteJRectification.union
  · rw [Set.image_singleton]
    exact Ruled.finiteJRectification_of_isJRectifiable
      (OneDim.isJRectifiable_singleton_one (meridianCurve f a))
  · exact finiteJRectification_meridianCurve_of_definable S hf hab hfC

/-- In particular, a bounded definable radial graph has finite `H²` and is
`(H²,2)`-rectifiable. -/
theorem isHJRctifiable_radialGraph_of_definable
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b C : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hfC : ∀ r ∈ Ioo a b, |f r| ≤ C) :
    IsHJRctifiable (radialGraph f (Ioo a b)) 2 :=
  (finiteJRectification_radialGraph_of_definable S hf ha hab hfC).isHJRctifiable

/-- Endpoint-inclusive radial graphs also satisfy `(H²,2)`-rectifiability with
finite two-dimensional Hausdorff measure. -/
theorem isHJRctifiable_radialGraph_Ico_of_definable
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b C : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hfC : ∀ r ∈ Ioo a b, |f r| ≤ C) :
    IsHJRctifiable (radialGraph f (Ico a b)) 2 :=
  (finiteJRectification_radialGraph_Ico_of_definable S hf ha hab hfC).isHJRctifiable

/-- Boundedness of a radial graph on a nonnegative interval gives a uniform
bound for its defining function.  The ray `y = 0` meets every radius. -/
lemma exists_abs_bound_of_radialGraph_isBounded {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hbdd : Bornology.IsBounded (radialGraph f (Ioo a b))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo a b, |f r| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := Ruled.exists_coord_bound_of_bounded hbdd
  refine ⟨C, hC0, fun r hr => ?_⟩
  have hr0 : 0 ≤ r := ha.trans hr.1.le
  let q : Space 3 := ![r, 0, f r]
  have hsqrt : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) = r := by
    simp [q, Real.sqrt_sq hr0]
  have hq : q ∈ radialGraph f (Ioo a b) := by
    change Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ∈ Ioo a b ∧
      q 2 = f (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))
    rw [hsqrt]
    exact ⟨hr, rfl⟩
  simpa [q] using hC q hq (2 : Fin 3)

/-- Boundedness of the surface alone suffices: no separate bound for `f` is
part of this finite exact rectification theorem. -/
theorem finiteJRectification_radialGraph_bounded
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbdd : Bornology.IsBounded (radialGraph f (Ioo a b))) :
    Ruled.FiniteJRectification (radialGraph f (Ioo a b)) 2 := by
  obtain ⟨C, hC0, hfC⟩ := exists_abs_bound_of_radialGraph_isBounded ha hbdd
  exact finiteJRectification_radialGraph_of_definable S hf ha hab hfC

/-- Surface-bounded version of the endpoint-inclusive theorem. -/
theorem finiteJRectification_radialGraph_Ico_bounded
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbdd : Bornology.IsBounded (radialGraph f (Ico a b))) :
    Ruled.FiniteJRectification (radialGraph f (Ico a b)) 2 := by
  have hsub : radialGraph f (Ioo a b) ⊆ radialGraph f (Ico a b) := by
    rintro q ⟨hr, hq2⟩
    exact ⟨⟨hr.1.le, hr.2⟩, hq2⟩
  obtain ⟨C, hC0, hfC⟩ := exists_abs_bound_of_radialGraph_isBounded ha (hbdd.subset hsub)
  exact finiteJRectification_radialGraph_Ico_of_definable S hf ha hab hfC

/-- Finite-measure corollary assuming only boundedness of the radial graph. -/
theorem isHJRctifiable_radialGraph_bounded
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbdd : Bornology.IsBounded (radialGraph f (Ioo a b))) :
    IsHJRctifiable (radialGraph f (Ioo a b)) 2 :=
  (finiteJRectification_radialGraph_bounded S hf ha hab hbdd).isHJRctifiable

/-- Finite-measure corollary for the endpoint-inclusive, surface-bounded form. -/
theorem isHJRctifiable_radialGraph_Ico_bounded
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbdd : Bornology.IsBounded (radialGraph f (Ico a b))) :
    IsHJRctifiable (radialGraph f (Ico a b)) 2 :=
  (finiteJRectification_radialGraph_Ico_bounded S hf ha hab hbdd).isHJRctifiable

end
end Revolution
end CountingOMinimal

#print axioms CountingOMinimal.Revolution.revolutionParam_image
#print axioms CountingOMinimal.Revolution.lipschitzOnWith_revolutionParam
#print axioms CountingOMinimal.Revolution.isJRectifiable_revolutionImage
#print axioms CountingOMinimal.Revolution.revolutionImage_sUnion
#print axioms CountingOMinimal.Revolution.finiteJRectification_revolutionImage
#print axioms CountingOMinimal.Revolution.finiteJRectification_revolution_curve_bounded
#print axioms CountingOMinimal.Revolution.isHJRctifiable_revolution_curve_bounded
#print axioms CountingOMinimal.Revolution.revolution_meridianCurve_eq_radialGraph_of_nonneg
#print axioms CountingOMinimal.Revolution.revolution_meridianCurve_eq_radialGraph
#print axioms CountingOMinimal.Revolution.finiteJRectification_meridianCurve_of_definable
#print axioms CountingOMinimal.Revolution.finiteJRectification_radialGraph_of_definable
#print axioms CountingOMinimal.Revolution.finiteJRectification_radialGraph_Ico_of_definable
#print axioms CountingOMinimal.Revolution.isHJRctifiable_radialGraph_of_definable
#print axioms CountingOMinimal.Revolution.isHJRctifiable_radialGraph_Ico_of_definable
#print axioms CountingOMinimal.Revolution.exists_abs_bound_of_radialGraph_isBounded
#print axioms CountingOMinimal.Revolution.finiteJRectification_radialGraph_bounded
#print axioms CountingOMinimal.Revolution.finiteJRectification_radialGraph_Ico_bounded
#print axioms CountingOMinimal.Revolution.isHJRctifiable_radialGraph_bounded
#print axioms CountingOMinimal.Revolution.isHJRctifiable_radialGraph_Ico_bounded
