/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §6/§5: a Jacobian-minor atlas for finite `H²` of curved planar vector images

The open case of the finiteness residual is `j = 2` in ambient dimension `m ≥ 4`: a bounded
definable 2-cell whose outer constructor is a graph over a *curved* 2-cell.  This file does not
prove that case, but it reduces it to a concrete geometric statement with explicit constants and
**no measure or rectifiability hypothesis**.

Take a C¹ vector map `G : Plane → Space m` on an open `U`.

* If two output coordinates `P = (G a, G b)` form an injective map with bounded image, nonzero
  Jacobian `δ = (G a)_x (G b)_y − (G a)_y (G b)_x`, and the two families of Jacobian minors
  `det(∂(G b, G k))`, `det(∂(G a, G k))` are each bounded by `2|δ|` on `U`, then *inversion*
  expresses every remaining output derivative as a quotient of those minors by `δ`, with norm at
  most `4`.  Hence `H m 2 (G '' U) ≠ ⊤` (`H_image_ne_top_of_coordinatePair_inverse`) — no global
  Lipschitz or area hypothesis, and injectivity is an explicit hypothesis, never inferred from a
  nonzero minor (see `Extras/Counterexamples/Section5/MinorObstruction.lean`).
* `BoundedDerivativePatch`, `CoordinatePairMinorPatch`, `PlanarJacobianAtlas` — a finite open cover
  of the parameter set by patches of either kind; `H_image_ne_top_of_planarJacobianAtlas` assembles
  the pieces.
* `PlanarJacobianAtlasAvailable S` — the geometric input: every bounded definable index-two cell
  `B` of `Plane`, with `G` C¹ and definable on it and `G '' B` bounded, admits such a finite atlas.
  `c1FullCellVectorImageTwoExactMeasureFinite_of_jacobianAtlas` and
  `boundedGraphCellTwoExactMeasureFinite_of_jacobianAtlas` feed it into the curved-base vector
  reduction, and `boundedDefinableHFinite_at_most_two_of_jacobianAtlas` into §6's `j ≤ 2` residual
  (`Section6/HFinite.lean`).

So the still-open `j = 2`, `m ≥ 4` case is reduced to *constructing these atlases by definable cell
decomposition* — a statement about derivatives and minors only.
-/
import CountingOMinimal.Section5.CurvedBaseReduction
import CountingOMinimal.Section6.HFinite
import CountingOMinimal.Section5.FinitenessTwo

namespace CountingOMinimal
namespace VectorJacobianAtlas

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open FinitenessTwo

/-- Two selected output coordinates as a planar map. -/
def coordinatePair {m : ℕ} (G : Plane → Space m) (a b : Fin m) (p : Plane) : Plane :=
  ![G p a, G p b]

/-- A general invertible two-by-two matrix. -/
def minorEquiv (a b c d : ℝ) (hδ : a * d - b * c ≠ 0) : Plane ≃L[ℝ] Plane :=
  ({ toLinearMap := (mat a b c d).toLinearMap
     invFun := fun q => ![(d * q 0 - b * q 1) / (a * d - b * c),
       (-c * q 0 + a * q 1) / (a * d - b * c)]
     left_inv := by
       have h₁ : d * a - b * c ≠ 0 := by
         rw [show d * a - b * c = a * d - b * c by ring]
         exact hδ
       have h₂ : a * d - c * b ≠ 0 := by
         rw [show a * d - c * b = a * d - b * c by ring]
         exact hδ
       intro p
       funext i
       fin_cases i <;> simp [mat_apply] <;> field_simp [hδ, h₁, h₂] <;> ring
     right_inv := by
       have h₁ : d * a - c * b ≠ 0 := by
         rw [show d * a - c * b = a * d - b * c by ring]
         exact hδ
       intro q
       funext i
       fin_cases i <;> simp [mat_apply] <;> field_simp [hδ, h₁] <;> ring } :
    Plane ≃ₗ[ℝ] Plane).toContinuousLinearEquiv

@[simp] lemma minorEquiv_symm_apply (a b c d : ℝ) (hδ : a * d - b * c ≠ 0)
    (q : Plane) : (minorEquiv a b c d hδ).symm q =
      ![(d * q 0 - b * q 1) / (a * d - b * c),
        (-c * q 0 + a * q 1) / (a * d - b * c)] := rfl

/-- One output after inversion has two minor-over-determinant coefficients. -/
lemma row_comp_minorEquiv_symm_norm_le {a b c d r s : ℝ}
    (hδ : a * d - b * c ≠ 0)
    (h₁ : |d * r - c * s| ≤ 2 * |a * d - b * c|)
    (h₂ : |b * r - a * s| ≤ 2 * |a * d - b * c|) (v : Plane) :
    ‖(row r s ∘L ((minorEquiv a b c d hδ).symm : Plane →L[ℝ] Plane)) v‖ ≤
      4 * ‖v‖ := by
  let δ := a * d - b * c
  have hδ0 : 0 < |δ| := abs_pos.mpr hδ
  have h₁' : |(d * r - c * s) / δ| ≤ 2 := by
    rw [abs_div, div_le_iff₀ hδ0]
    exact h₁
  have h₂' : |(-(b * r - a * s)) / δ| ≤ 2 := by
    rw [abs_div, abs_neg, div_le_iff₀ hδ0]
    exact h₂
  have hv0 : |v 0| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (0 : Fin 2)
  have hv1 : |v 1| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (1 : Fin 2)
  have heq : r * ((d * v 0 - b * v 1) / δ) + s * ((-c * v 0 + a * v 1) / δ) =
      ((d * r - c * s) / δ) * v 0 + ((-(b * r - a * s)) / δ) * v 1 := by
    dsimp [δ]
    field_simp [hδ] ; ring
  change ‖r * ((d * v 0 - b * v 1) / δ) + s * ((-c * v 0 + a * v 1) / δ)‖ ≤
    4 * ‖v‖
  rw [Real.norm_eq_abs, heq]
  calc
    |((d * r - c * s) / δ) * v 0 + ((-(b * r - a * s)) / δ) * v 1| ≤
        |((d * r - c * s) / δ) * v 0| + |((-(b * r - a * s)) / δ) * v 1| :=
      abs_add_le _ _
    _ = |(d * r - c * s) / δ| * |v 0| + |(-(b * r - a * s)) / δ| * |v 1| := by
      rw [abs_mul, abs_mul]
    _ ≤ 2 * ‖v‖ + 2 * ‖v‖ := by
      exact add_le_add
        (mul_le_mul h₁' hv0 (abs_nonneg _) (by norm_num))
        (mul_le_mul h₂' hv1 (abs_nonneg _) (by norm_num))
    _ = 4 * ‖v‖ := by ring

/-- The derivative of a two-output coordinate projection. -/
lemma hasFDerivAt_coordinatePair {m : ℕ} {G : Plane → Space m} {a b : Fin m} {p : Plane}
    (ha : DifferentiableAt ℝ (fun q => G q a) p)
    (hb : DifferentiableAt ℝ (fun q => G q b) p) :
    HasFDerivAt (coordinatePair G a b)
      (mat ((fderiv ℝ (fun q => G q a) p) ![1, 0])
        ((fderiv ℝ (fun q => G q a) p) ![0, 1])
        ((fderiv ℝ (fun q => G q b) p) ![1, 0])
        ((fderiv ℝ (fun q => G q b) p) ![0, 1])) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasFDerivAt (fun q => G q a) (ContinuousLinearMap.proj 0 ∘L
      mat ((fderiv ℝ (fun q => G q a) p) ![1, 0])
        ((fderiv ℝ (fun q => G q a) p) ![0, 1])
        ((fderiv ℝ (fun q => G q b) p) ![1, 0])
        ((fderiv ℝ (fun q => G q b) p) ![0, 1])) p
    have heq : ContinuousLinearMap.proj (0 : Fin 2) ∘L
        mat ((fderiv ℝ (fun q => G q a) p) ![1, 0])
          ((fderiv ℝ (fun q => G q a) p) ![0, 1])
          ((fderiv ℝ (fun q => G q b) p) ![1, 0])
          ((fderiv ℝ (fun q => G q b) p) ![0, 1]) = fderiv ℝ (fun q => G q a) p := by
      ext v
      exact (congrArg (fun L : Plane →L[ℝ] ℝ => L v)
        (eq_row_partials (fderiv ℝ (fun q => G q a) p))).symm
    rw [heq]
    exact ha.hasFDerivAt
  · change HasFDerivAt (fun q => G q b) (ContinuousLinearMap.proj 1 ∘L
      mat ((fderiv ℝ (fun q => G q a) p) ![1, 0])
        ((fderiv ℝ (fun q => G q a) p) ![0, 1])
        ((fderiv ℝ (fun q => G q b) p) ![1, 0])
        ((fderiv ℝ (fun q => G q b) p) ![0, 1])) p
    have heq : ContinuousLinearMap.proj (1 : Fin 2) ∘L
        mat ((fderiv ℝ (fun q => G q a) p) ![1, 0])
          ((fderiv ℝ (fun q => G q a) p) ![0, 1])
          ((fderiv ℝ (fun q => G q b) p) ![1, 0])
          ((fderiv ℝ (fun q => G q b) p) ![0, 1]) = fderiv ℝ (fun q => G q b) p := by
      ext v
      exact (congrArg (fun L : Plane →L[ℝ] ℝ => L v)
        (eq_row_partials (fderiv ℝ (fun q => G q b) p))).symm
    rw [heq]
    exact hb.hasFDerivAt

/-- A nonvanishing coordinate-pair Jacobian has open image. -/
lemma isOpen_image_coordinatePair {m : ℕ} {G : Plane → Space m} {a b : Fin m}
    {U : Set Plane} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
    (hδ : ∀ p ∈ U, (fderiv ℝ (fun q => G q a) p) ![1, 0] *
      (fderiv ℝ (fun q => G q b) p) ![0, 1] -
      (fderiv ℝ (fun q => G q a) p) ![0, 1] *
      (fderiv ℝ (fun q => G q b) p) ![1, 0] ≠ 0) :
    IsOpen (coordinatePair G a b '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨p, hp, rfl⟩
  have hfd (k : Fin m) : DifferentiableAt ℝ (fun r => G r k) p := by
    have hk : ContDiffOn ℝ 1 (fun r => G r k) U := contDiffOn_pi.mp hG k
    exact (hk.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hPcont : ContDiffAt ℝ 1 (coordinatePair G a b) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact (contDiffOn_pi.mp hG a).contDiffAt (hU.mem_nhds hp)
    · exact (contDiffOn_pi.mp hG b).contDiffAt (hU.mem_nhds hp)
  have hs := hPcont.hasStrictFDerivAt
    (hasFDerivAt_coordinatePair (hfd a) (hfd b)) one_ne_zero
  have hs' : HasStrictFDerivAt (coordinatePair G a b)
      ((minorEquiv ((fderiv ℝ (fun r => G r a) p) ![1, 0])
        ((fderiv ℝ (fun r => G r a) p) ![0, 1])
        ((fderiv ℝ (fun r => G r b) p) ![1, 0])
        ((fderiv ℝ (fun r => G r b) p) ![0, 1]) (hδ p hp) :
        Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) p := hs
  rw [← hs'.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hU.mem_nhds hp)

/-- Derivative of the selected inverse of a coordinate-pair projection. -/
lemma hasFDerivAt_preimageOn_coordinatePair {m : ℕ} {G : Plane → Space m}
    {a b : Fin m} {U : Set Plane}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
    (hF : InjOn (coordinatePair G a b) U) {p : Plane} (hp : p ∈ U)
    (hδ : (fderiv ℝ (fun q => G q a) p) ![1, 0] *
      (fderiv ℝ (fun q => G q b) p) ![0, 1] -
      (fderiv ℝ (fun q => G q a) p) ![0, 1] *
      (fderiv ℝ (fun q => G q b) p) ![1, 0] ≠ 0) :
    HasFDerivAt (preimageOn (coordinatePair G a b) U)
      ((minorEquiv ((fderiv ℝ (fun q => G q a) p) ![1, 0])
        ((fderiv ℝ (fun q => G q a) p) ![0, 1])
        ((fderiv ℝ (fun q => G q b) p) ![1, 0])
        ((fderiv ℝ (fun q => G q b) p) ![0, 1]) hδ).symm :
        Plane →L[ℝ] Plane) (coordinatePair G a b p) := by
  have hfd (k : Fin m) : DifferentiableAt ℝ (fun r => G r k) p := by
    have hk : ContDiffOn ℝ 1 (fun r => G r k) U := contDiffOn_pi.mp hG k
    exact (hk.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hPcont : ContDiffAt ℝ 1 (coordinatePair G a b) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact (contDiffOn_pi.mp hG a).contDiffAt (hU.mem_nhds hp)
    · exact (contDiffOn_pi.mp hG b).contDiffAt (hU.mem_nhds hp)
  have hs := hPcont.hasStrictFDerivAt
    (hasFDerivAt_coordinatePair (hfd a) (hfd b)) one_ne_zero
  have hs' : HasStrictFDerivAt (coordinatePair G a b)
      ((minorEquiv ((fderiv ℝ (fun r => G r a) p) ![1, 0])
        ((fderiv ℝ (fun r => G r a) p) ![0, 1])
        ((fderiv ℝ (fun r => G r b) p) ![1, 0])
        ((fderiv ℝ (fun r => G r b) p) ![0, 1]) hδ :
        Plane ≃L[ℝ] Plane) : Plane →L[ℝ] Plane) p := hs
  apply HasStrictFDerivAt.hasFDerivAt
  apply hs'.to_local_left_inverse
  filter_upwards [hU.mem_nhds hp] with q hq
  exact preimageOn_image hF hq

/-- The selected coordinate-pair inverse covers the original vector image. -/
lemma comp_preimageOn_coordinatePair_image {m : ℕ} (G : Plane → Space m)
    (a b : Fin m) (U : Set Plane) (hF : InjOn (coordinatePair G a b) U) :
    (G ∘ preimageOn (coordinatePair G a b) U) '' (coordinatePair G a b '' U) = G '' U := by
  ext y
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, by rw [Function.comp_apply, preimageOn_image hF hp]⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨coordinatePair G a b p, ⟨p, hp, rfl⟩, ?_⟩
    simp only [Function.comp_apply]
    rw [preimageOn_image hF hp]

/-- Finite `H²` of a vector image from one globally injective coordinate-pair
projection and explicit Jacobian-minor bounds. -/
theorem H_image_ne_top_of_coordinatePair_inverse {m : ℕ} {G : Plane → Space m}
    {U : Set Plane} {a b : Fin m}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
    (hVbdd : Bornology.IsBounded (coordinatePair G a b '' U))
    (hF : InjOn (coordinatePair G a b) U)
    (hδ : ∀ p ∈ U, (fderiv ℝ (fun q => G q a) p) ![1, 0] *
      (fderiv ℝ (fun q => G q b) p) ![0, 1] -
      (fderiv ℝ (fun q => G q a) p) ![0, 1] *
      (fderiv ℝ (fun q => G q b) p) ![1, 0] ≠ 0)
    (hminor₁ : ∀ p ∈ U, ∀ k : Fin m,
      |(fderiv ℝ (fun q => G q b) p) ![0, 1] *
          (fderiv ℝ (fun q => G q k) p) ![1, 0] -
        (fderiv ℝ (fun q => G q b) p) ![1, 0] *
          (fderiv ℝ (fun q => G q k) p) ![0, 1]| ≤
      2 * |(fderiv ℝ (fun q => G q a) p) ![1, 0] *
        (fderiv ℝ (fun q => G q b) p) ![0, 1] -
        (fderiv ℝ (fun q => G q a) p) ![0, 1] *
        (fderiv ℝ (fun q => G q b) p) ![1, 0]|)
    (hminor₂ : ∀ p ∈ U, ∀ k : Fin m,
      |(fderiv ℝ (fun q => G q a) p) ![0, 1] *
          (fderiv ℝ (fun q => G q k) p) ![1, 0] -
        (fderiv ℝ (fun q => G q a) p) ![1, 0] *
          (fderiv ℝ (fun q => G q k) p) ![0, 1]| ≤
      2 * |(fderiv ℝ (fun q => G q a) p) ![1, 0] *
        (fderiv ℝ (fun q => G q b) p) ![0, 1] -
        (fderiv ℝ (fun q => G q a) p) ![0, 1] *
        (fderiv ℝ (fun q => G q b) p) ![1, 0]|) :
    H m 2 (G '' U) ≠ ⊤ := by
  let F : Plane → Plane := coordinatePair G a b
  let g : Plane → Plane := preimageOn F U
  have hF' : InjOn F U := hF
  have hVopen : IsOpen (F '' U) := isOpen_image_coordinatePair hU hG hδ
  have hVbdd' : Bornology.IsBounded (F '' U) := hVbdd
  have hfd (k : Fin m) (p : Plane) (hp : p ∈ U) :
      DifferentiableAt ℝ (fun q => G q k) p := by
    have hk : ContDiffOn ℝ 1 (fun q => G q k) U := contDiffOn_pi.mp hG k
    exact (hk.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hder (p : Plane) (hp : p ∈ U) : HasFDerivAt g
      ((minorEquiv ((fderiv ℝ (fun q => G q a) p) ![1, 0])
        ((fderiv ℝ (fun q => G q a) p) ![0, 1])
        ((fderiv ℝ (fun q => G q b) p) ![1, 0])
        ((fderiv ℝ (fun q => G q b) p) ![0, 1]) (hδ p hp)).symm :
        Plane →L[ℝ] Plane) (F p) := by
    exact hasFDerivAt_preimageOn_coordinatePair hU hG hF' hp (hδ p hp)
  have hcomp (p : Plane) (hp : p ∈ U) : HasFDerivAt (G ∘ g)
      (ContinuousLinearMap.pi (fun k : Fin m =>
        (fderiv ℝ (fun q => G q k) (g (F p))) ∘L
        ((minorEquiv ((fderiv ℝ (fun q => G q a) p) ![1, 0])
          ((fderiv ℝ (fun q => G q a) p) ![0, 1])
          ((fderiv ℝ (fun q => G q b) p) ![1, 0])
          ((fderiv ℝ (fun q => G q b) p) ![0, 1]) (hδ p hp)).symm :
          Plane →L[ℝ] Plane))) (F p) := by
    apply hasFDerivAt_pi.mpr
    intro k
    have hg : g (F p) = p := by
      change preimageOn F U (F p) = p
      exact preimageOn_image hF' hp
    have hout : HasFDerivAt (fun q => G q k)
        (fderiv ℝ (fun q => G q k) (g (F p))) (g (F p)) := by
      rw [hg]
      exact (hfd k p hp).hasFDerivAt
    exact hout.comp (F p) (hder p hp)
  rw [← comp_preimageOn_coordinatePair_image G a b U hF]
  apply H_image_ne_top_of_bounded_fderivWithin (K := (4 : NNReal))
    hVopen.measurableSet hVbdd'
  · rintro q ⟨p, hp, rfl⟩
    exact (hcomp p hp).differentiableAt.differentiableWithinAt
  · rintro q ⟨p, hp, rfl⟩
    have hd := hcomp p hp
    rw [hd.differentiableAt.fderivWithin (hVopen.uniqueDiffWithinAt ⟨p, hp, rfl⟩),
      hd.fderiv]
    rw [← NNReal.coe_le_coe]
    push_cast
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 4)
    intro v
    rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ‖v‖)]
    intro k
    have hg : g (F p) = p := by
      change preimageOn F U (F p) = p
      exact preimageOn_image hF' hp
    rw [hg]
    change ‖((fderiv ℝ (fun q => G q k) p) ∘L
      ((minorEquiv ((fderiv ℝ (fun q => G q a) p) ![1, 0])
        ((fderiv ℝ (fun q => G q a) p) ![0, 1])
        ((fderiv ℝ (fun q => G q b) p) ![1, 0])
        ((fderiv ℝ (fun q => G q b) p) ![0, 1]) (hδ p hp)).symm :
        Plane →L[ℝ] Plane)) v‖ ≤ 4 * ‖v‖
    rw [eq_row_partials (fderiv ℝ (fun q => G q k) p)]
    exact row_comp_minorEquiv_symm_norm_le (hδ p hp) (hminor₁ p hp k)
      (hminor₂ p hp k) v

/-- A bounded-domain patch with bounded derivative. -/
def BoundedDerivativePatch {m : ℕ} (G : Plane → Space m) (C : Set Plane) : Prop :=
  Bornology.IsBounded C ∧ ∃ K : NNReal, ∀ x ∈ C, ‖fderivWithin ℝ G C x‖₊ ≤ K

/-- A patch with an injective coordinate-pair projection and the two families
of minor bounds used after its inversion. -/
def CoordinatePairMinorPatch {m : ℕ} (G : Plane → Space m) (C : Set Plane) : Prop :=
  ∃ a b : Fin m, Bornology.IsBounded (coordinatePair G a b '' C) ∧
    InjOn (coordinatePair G a b) C ∧
    (∀ p ∈ C, (fderiv ℝ (fun q => G q a) p) ![1, 0] *
      (fderiv ℝ (fun q => G q b) p) ![0, 1] -
      (fderiv ℝ (fun q => G q a) p) ![0, 1] *
      (fderiv ℝ (fun q => G q b) p) ![1, 0] ≠ 0) ∧
    (∀ p ∈ C, ∀ k : Fin m,
      |(fderiv ℝ (fun q => G q b) p) ![0, 1] *
          (fderiv ℝ (fun q => G q k) p) ![1, 0] -
        (fderiv ℝ (fun q => G q b) p) ![1, 0] *
          (fderiv ℝ (fun q => G q k) p) ![0, 1]| ≤
      2 * |(fderiv ℝ (fun q => G q a) p) ![1, 0] *
        (fderiv ℝ (fun q => G q b) p) ![0, 1] -
        (fderiv ℝ (fun q => G q a) p) ![0, 1] *
        (fderiv ℝ (fun q => G q b) p) ![1, 0]|) ∧
    (∀ p ∈ C, ∀ k : Fin m,
      |(fderiv ℝ (fun q => G q a) p) ![0, 1] *
          (fderiv ℝ (fun q => G q k) p) ![1, 0] -
        (fderiv ℝ (fun q => G q a) p) ![1, 0] *
          (fderiv ℝ (fun q => G q k) p) ![0, 1]| ≤
      2 * |(fderiv ℝ (fun q => G q a) p) ![1, 0] *
        (fderiv ℝ (fun q => G q b) p) ![0, 1] -
        (fderiv ℝ (fun q => G q a) p) ![0, 1] *
        (fderiv ℝ (fun q => G q b) p) ![1, 0]|)

/-- A finite open atlas using only bounded derivatives and Jacobian-minor
bounds.  There is no Hausdorff-measure hypothesis in this geometric input. -/
def PlanarJacobianAtlas {m : ℕ} (G : Plane → Space m) (B : Set Plane) : Prop :=
  ∃ T : Finset (Set Plane),
    (∀ p ∈ B, ∃ C ∈ T, p ∈ C) ∧
    (∀ C ∈ T, IsOpen C ∧ C ⊆ B ∧
      (BoundedDerivativePatch G C ∨ CoordinatePairMinorPatch G C))

/-- Every vector image with a finite Jacobian-minor atlas has finite `H²`. -/
theorem H_image_ne_top_of_planarJacobianAtlas {m : ℕ} {G : Plane → Space m}
    {B : Set Plane} (hG : ContDiffOn ℝ 1 G B)
    (hatlas : PlanarJacobianAtlas G B) : H m 2 (G '' B) ≠ ⊤ := by
  classical
  obtain ⟨T, hcover, hT⟩ := hatlas
  have hfin : H m 2 (⋃ C ∈ (T : Set (Set Plane)), G '' C) ≠ ⊤ := by
    apply measure_biUnion_ne_top T.finite_toSet
    intro C hCT
    obtain ⟨hCopen, hCB, hkind⟩ := hT C hCT
    have hGC : ContDiffOn ℝ 1 G C := hG.mono hCB
    rcases hkind with hsmall | hchart
    · obtain ⟨hCbdd, K, hK⟩ := hsmall
      exact H_image_ne_top_of_bounded_fderivWithin hCopen.measurableSet hCbdd
        hGC.differentiableOn_one hK
    · obtain ⟨a, b, hVbdd, hF, hδ, hminor₁, hminor₂⟩ := hchart
      exact H_image_ne_top_of_coordinatePair_inverse hCopen hGC hVbdd hF hδ hminor₁ hminor₂
  apply ne_top_of_le_ne_top hfin (measure_mono ?_)
  rintro y ⟨p, hpB, rfl⟩
  obtain ⟨C, hCT, hpC⟩ := hcover p hpB
  simp only [mem_iUnion]
  exact ⟨C, hCT, p, hpC, rfl⟩

/-- The atlas input, quantified over exactly the class appearing in the
existing curved-base vector residual. -/
def PlanarJacobianAtlasAvailable (S : OMinStructure) : Prop :=
  ∀ {m : ℕ} {B : Set Plane} {G : Plane → Space m}, IsCell S 2 B 2 →
    ContDiffOn ℝ 1 G B → DMapOn S B G → Bornology.IsBounded (G '' B) →
      PlanarJacobianAtlas G B

/-- The existing vector-valued planar residual follows from Jacobian atlases. -/
theorem c1FullCellVectorImageTwoExactMeasureFinite_of_jacobianAtlas
    (S : OMinStructure) (hatlas : PlanarJacobianAtlasAvailable S) :
    CurvedBaseReduction.C1FullCellVectorImageTwoExactMeasureFinite S := by
  intro m B G hB hG hGdef hGbdd
  exact H_image_ne_top_of_planarJacobianAtlas hG (hatlas hB hG hGdef hGbdd)

/-- New reduction of the curved-base graph-cell residual to explicit
coordinate-pair Jacobian atlases. -/
theorem boundedGraphCellTwoExactMeasureFinite_of_jacobianAtlas
    (S : OMinStructure) (hatlas : PlanarJacobianAtlasAvailable S) :
    BoundedGraphCellTwoExactMeasureFinite S :=
  CurvedBaseReduction.boundedGraphCellTwoExactMeasureFinite_of_c1FullCellVector S
    (c1FullCellVectorImageTwoExactMeasureFinite_of_jacobianAtlas S hatlas)

/-- Consequently, the `j ≤ 2` fragment of §6's named residual follows from
Jacobian atlases. -/
theorem boundedDefinableHFinite_at_most_two_of_jacobianAtlas
    (S : OMinStructure) (hatlas : PlanarJacobianAtlasAvailable S) :
    ∀ {n j : ℕ} (A : Set (Space n)), S.Definable n A → Bornology.IsBounded A →
      dim S n A ≤ (j : WithBot ℕ) → j ≤ 2 → H n j A ≠ ⊤ :=
  boundedDefinableHFinite_at_most_two_of_graphMeasureFinite S
    (boundedGraphCellTwoExactMeasureFinite_of_jacobianAtlas S hatlas)

end
end VectorJacobianAtlas
end CountingOMinimal

#print axioms CountingOMinimal.VectorJacobianAtlas.row_comp_minorEquiv_symm_norm_le
#print axioms CountingOMinimal.VectorJacobianAtlas.H_image_ne_top_of_coordinatePair_inverse
#print axioms CountingOMinimal.VectorJacobianAtlas.H_image_ne_top_of_planarJacobianAtlas
#print axioms CountingOMinimal.VectorJacobianAtlas.boundedGraphCellTwoExactMeasureFinite_of_jacobianAtlas
#print axioms CountingOMinimal.VectorJacobianAtlas.boundedDefinableHFinite_at_most_two_of_jacobianAtlas
