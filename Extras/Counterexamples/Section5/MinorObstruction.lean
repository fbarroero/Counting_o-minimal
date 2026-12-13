/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: a nonzero Jacobian does not give injectivity — the Joukowski obstruction

Paper context: §5, Proposition 5.6, and the `M`-cell/immersion route to a Lipschitz-graph cover.

A machine-checked obstruction to the naive rank/immersion argument: on the open bounded rectangular
cell `(3/4, 7/8) × (-2/3, 2/3)` the rational Joukowski map
`G(x, y) = (x + x/(x²+y²), y - y/(x²+y²))` is definable in every o-minimal structure, of class `C¹`,
has bounded image, and has Jacobian determinant `((x-1)²+y²)((x+1)²+y²)/(x²+y²)²` which is strictly
positive everywhere on the cell — and yet `G` is **not injective** there:
`G(4/5, 3/5) = G(4/5, -3/5) = (8/5, 0)`.

`MinorObstruction.definable_nonzero_minor_not_injective_counterexample`.

Consequence: a constant-sign nonzero minor (or a positive Jacobian) does *not* make the projection
globally injective, even on a rectangle and even for a map definable in every structure.  So a
Lipschitz-graph cover cannot be obtained by "pick the dominant minor and invert"; it needs a
finite-sheeted or local-chart argument instead.

Provenance: swarm `smxfd0g23`, member m5; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.FinitenessTwo
import Extras.Supplements.Section5.SeparableSurfaces
open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff
open CountingOMinimal CountingOMinimal.FinitenessTwo
namespace CountingOMinimal
namespace MinorObstruction
noncomputable section
def rad (p : Plane) : ℝ := p 0 ^ 2 + p 1 ^ 2
@[simp] lemma fst_four_zero (q : Space (2 + 2)) : (fst (m := 2) (n := 2) q) 0 = q 0 := rfl
@[simp] lemma fst_four_one (q : Space (2 + 2)) : (fst (m := 2) (n := 2) q) 1 = q 1 := rfl
@[simp] lemma snd_four_zero (q : Space (2 + 2)) : (snd (m := 2) (n := 2) q) 0 = q 2 := rfl
@[simp] lemma snd_four_one (q : Space (2 + 2)) : (snd (m := 2) (n := 2) q) 1 = q 3 := rfl
def joukowski (p : Plane) : Plane := ![p 0 + p 0 / rad p, p 1 - p 1 / rad p]
def jacA (p : Plane) : ℝ := 1 + (p 1 ^ 2 - p 0 ^ 2) / (rad p) ^ 2
def jacB (p : Plane) : ℝ := -2 * p 0 * p 1 / (rad p) ^ 2
def joukowskiDeriv (p : Plane) : Plane →L[ℝ] Plane :=
  mat (jacA p) (jacB p) (-jacB p) (jacA p)
lemma hasFDerivAt_rad (p : Plane) : HasFDerivAt rad (row (2*p 0) (2*p 1)) p := by
  have hx := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p
  convert (hx.mul hx).add (hy.mul hy) using 1
  · ext v
    simp [rad, pow_two]
  · ext v
    simp [row]
    ring
@[simp] lemma joukowskiDeriv_zero (p : Plane) :
    ContinuousLinearMap.proj 0 ∘L joukowskiDeriv p = row (jacA p) (jacB p) := by
  ext v
  simp [joukowskiDeriv, mat]
@[simp] lemma joukowskiDeriv_one (p : Plane) :
    ContinuousLinearMap.proj 1 ∘L joukowskiDeriv p = row (-jacB p) (jacA p) := by
  ext v
  simp [joukowskiDeriv, mat]
lemma hasFDerivAt_u (p : Plane) (hp : rad p ≠ 0) :
    HasFDerivAt (fun q : Plane => q 0 + q 0 / rad q) (row (jacA p) (jacB p)) p := by
  have hx := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p
  have hi := (hasFDerivAt_inv hp).comp p (hasFDerivAt_rad p)
  convert hx.add (hx.mul hi) using 1
  · ext v
    simp [div_eq_mul_inv]
  · ext v
    simp [row, jacA, jacB]
    field_simp
    simp only [rad]
    ring
lemma hasFDerivAt_v (p : Plane) (hp : rad p ≠ 0) :
    HasFDerivAt (fun q : Plane => q 1 - q 1 / rad q) (row (-jacB p) (jacA p)) p := by
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p
  have hi := (hasFDerivAt_inv hp).comp p (hasFDerivAt_rad p)
  convert hy.sub (hy.mul hi) using 1
  · ext v
    simp [div_eq_mul_inv]
  · ext v
    simp [row, jacA, jacB]
    field_simp
    simp only [rad]
    ring
lemma hasFDerivAt_joukowski (p : Plane) (hp : rad p ≠ 0) :
    HasFDerivAt joukowski (joukowskiDeriv p) p := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasFDerivAt_u p hp
  · exact hasFDerivAt_v p hp

lemma joukowski_eq_iff (p v : Plane) (hp : rad p ≠ 0) :
    v = joukowski p ↔ (v 0 - p 0) * rad p = p 0 ∧ (v 1 - p 1) * rad p = -p 1 := by
  constructor
  · intro h
    subst v
    constructor
    · simp [joukowski]
      field_simp [hp]
    · simp [joukowski]
      field_simp [hp]
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · change v 0 = p 0 + p 0 / rad p
      field_simp [hp]
      nlinarith [h0]
    · change v 1 = p 1 - p 1 / rad p
      field_simp [hp]
      nlinarith [h1]

def box : Set Plane :=
  {p | (3 : ℝ)/4 < p 0 ∧ p 0 < (7 : ℝ)/8 ∧ -(2 : ℝ)/3 < p 1 ∧ p 1 < (2 : ℝ)/3}
def zPlus : Plane := ![(4 : ℝ)/5, (3 : ℝ)/5]
def zMinus : Plane := ![(4 : ℝ)/5, -(3 : ℝ)/5]
lemma rad_pos_of_mem_box {p : Plane} (hp : p ∈ box) : 0 < rad p := by
  have hx : 0 < p 0 := by linarith [hp.1]
  have hy : 0 ≤ p 1 ^ 2 := sq_nonneg (p 1)
  unfold rad
  nlinarith [sq_pos_of_pos hx]
lemma rad_ne_zero_of_mem_box {p : Plane} (hp : p ∈ box) : rad p ≠ 0 :=
  ne_of_gt (rad_pos_of_mem_box hp)
lemma box_eq_rectangle : box = Separable.rectangle ((3 : ℝ)/4) ((7 : ℝ)/8)
    (-(2 : ℝ)/3) ((2 : ℝ)/3) := by
  ext p
  simp only [box, Separable.rectangle, mem_ofPred_eq, mem_Ioo]
  simp only [and_assoc]
lemma isCell_box (S : OMinStructure) : IsCell S 2 box 2 := by
  rw [box_eq_rectangle]
  exact Separable.isCell_rectangle S (by norm_num) (by norm_num)
lemma dmapOn_joukowski_box (S : OMinStructure) : DMapOn S box joukowski := by
  have hbox : S.Definable 2 box := IsCell.definable S (isCell_box S)
  have hcyl : S.Definable (2 + 2) {q : Space (2 + 2) | fst q ∈ box} :=
    definable_cylFst S 2 hbox
  have hP1 : S.Definable 4 {q : Space 4 |
      (q 2 - q 0) * (q 0 ^ 2 + q 1 ^ 2) - q 0 = 0} := by
    have h := S.semialgebraic 4 (IsSemialgebraic.zero
      (((MvPolynomial.X 2 - MvPolynomial.X 0) *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) - MvPolynomial.X 0 :
        MvPolynomial (Fin 4) ℝ)))
    convert h using 2
    ext p
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_pow]
  have hP2 : S.Definable 4 {q : Space 4 |
      (q 3 - q 1) * (q 0 ^ 2 + q 1 ^ 2) + q 1 = 0} := by
    have h := S.semialgebraic 4 (IsSemialgebraic.zero
      (((MvPolynomial.X 3 - MvPolynomial.X 1) *
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) + MvPolynomial.X 1 :
        MvPolynomial (Fin 4) ℝ)))
    convert h using 2
    ext p
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_pow]
  have hset : ({q : Space (2 + 2) | fst q ∈ box} ∩
      ({q : Space 4 | (q 2 - q 0) * (q 0 ^ 2 + q 1 ^ 2) - q 0 = 0} ∩
        {q : Space 4 | (q 3 - q 1) * (q 0 ^ 2 + q 1 ^ 2) + q 1 = 0})) =
      {q : Space (2 + 2) | fst q ∈ box ∧ snd q = joukowski (fst q)} := by
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hboxmem, hp1, hp2⟩
      refine ⟨hboxmem, (joukowski_eq_iff _ _ (rad_ne_zero_of_mem_box hboxmem)).2 ?_⟩
      have hp1' := sub_eq_zero.mp hp1
      have hp2' := eq_neg_of_add_eq_zero_left hp2
      constructor
      · simpa [rad] using hp1'
      · simpa [rad] using hp2'
    · rintro ⟨hboxmem, hs⟩
      have hh := (joukowski_eq_iff _ _ (rad_ne_zero_of_mem_box hboxmem)).1 hs
      refine ⟨hboxmem, ?_, ?_⟩
      · apply sub_eq_zero.mpr
        simpa [rad] using hh.1
      · have hh2 : (q 3 - q 1) * (q 0 ^ 2 + q 1 ^ 2) = -q 1 := by
          simpa [rad] using hh.2
        linarith
  change S.Definable (2 + 2)
    {q : Space (2 + 2) | fst q ∈ box ∧ snd q = joukowski (fst q)}
  rw [← hset]
  exact lemma_3_1_i_proof S hcyl (lemma_3_1_i_proof S hP1 hP2)

lemma box_open : IsOpen box := by
  have h0 : Continuous (fun p : Plane => p 0) := continuous_apply 0
  have h1 : Continuous (fun p : Plane => p 1) := continuous_apply 1
  rw [show box = {p : Plane | (3 : ℝ)/4 < p 0} ∩ ({p : Plane | p 0 < (7 : ℝ)/8} ∩
      ({p : Plane | -(2 : ℝ)/3 < p 1} ∩ {p : Plane | p 1 < (2 : ℝ)/3})) by ext p; rfl]
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
lemma box_bounded : Bornology.IsBounded box := by
  apply Bornology.forall_isBounded_image_eval_iff.1
  intro i
  fin_cases i
  · apply (Metric.isBounded_Ioo ((3 : ℝ)/4) ((7 : ℝ)/8)).subset
    rintro r ⟨p, hp, rfl⟩
    exact ⟨hp.1, hp.2.1⟩
  · apply (Metric.isBounded_Ioo (-(2 : ℝ)/3) ((2 : ℝ)/3)).subset
    rintro r ⟨p, hp, rfl⟩
    exact ⟨hp.2.2.1, hp.2.2.2⟩
lemma lower_x_of_mem_closure_box {p : Plane} (hp : p ∈ closure box) : (3 : ℝ)/4 ≤ p 0 := by
  have hsub : box ⊆ {q : Plane | (3 : ℝ)/4 ≤ q 0} := by
    intro q hq
    exact hq.1.le
  exact closure_minimal hsub (isClosed_le continuous_const (continuous_apply 0)) hp
lemma continuousOn_joukowski_closure_box : ContinuousOn joukowski (closure box) := by
  intro p hp
  have hx : 0 < p 0 := by linarith [lower_x_of_mem_closure_box hp]
  have hr : rad p ≠ 0 := by
    have hy : 0 ≤ p 1 ^ 2 := sq_nonneg (p 1)
    unfold rad
    nlinarith [sq_pos_of_pos hx]
  exact (hasFDerivAt_joukowski p hr).continuousAt.continuousWithinAt
lemma joukowski_image_box_bounded : Bornology.IsBounded (joukowski '' box) := by
  have hcompact : IsCompact (joukowski '' closure box) :=
    box_bounded.isCompact_closure.image_of_continuousOn continuousOn_joukowski_closure_box
  exact hcompact.isBounded.subset (image_mono subset_closure)
lemma contDiffOn_joukowski_box : ContDiffOn ℝ 1 joukowski box := by
  intro p hp
  have hr := rad_ne_zero_of_mem_box hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1 (fun q : Plane => q 0 + q 0 / rad q) p
    unfold rad at *
    fun_prop (disch := assumption)
  · change ContDiffAt ℝ 1 (fun q : Plane => q 1 - q 1 / rad q) p
    unfold rad at *
    fun_prop (disch := assumption)
lemma joukowskiDeriv_det (p : Plane) (hp : rad p ≠ 0) :
    (joukowskiDeriv p) ![1, 0] 0 * (joukowskiDeriv p) ![0, 1] 1 -
      (joukowskiDeriv p) ![0, 1] 0 * (joukowskiDeriv p) ![1, 0] 1 =
    (((p 0 - 1) ^ 2 + p 1 ^ 2) * ((p 0 + 1) ^ 2 + p 1 ^ 2)) / (rad p) ^ 2 := by
  simp [joukowskiDeriv, jacA, jacB]
  field_simp
  simp only [rad]
  ring
lemma joukowskiDeriv_det_pos_of_mem_box {p : Plane} (hp : p ∈ box) :
    0 < (joukowskiDeriv p) ![1, 0] 0 * (joukowskiDeriv p) ![0, 1] 1 -
      (joukowskiDeriv p) ![0, 1] 0 * (joukowskiDeriv p) ![1, 0] 1 := by
  have hr := rad_pos_of_mem_box hp
  rw [joukowskiDeriv_det p (ne_of_gt hr)]
  apply div_pos
  · apply mul_pos
    · have hx : p 0 - 1 ≠ 0 := by linarith [hp.2.1]
      nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (p 1)]
    · have hx : 0 < p 0 + 1 := by linarith [hp.1]
      nlinarith [sq_pos_of_pos hx, sq_nonneg (p 1)]
  · exact sq_pos_of_pos hr
lemma fderiv_joukowski_det_pos_of_mem_box {p : Plane} (hp : p ∈ box) :
    0 < (fderiv ℝ joukowski p) ![1, 0] 0 * (fderiv ℝ joukowski p) ![0, 1] 1 -
      (fderiv ℝ joukowski p) ![0, 1] 0 * (fderiv ℝ joukowski p) ![1, 0] 1 := by
  rw [(hasFDerivAt_joukowski p (rad_ne_zero_of_mem_box hp)).fderiv]
  exact joukowskiDeriv_det_pos_of_mem_box hp
lemma zPlus_mem_box : zPlus ∈ box := by
  norm_num [box, zPlus]
lemma zMinus_mem_box : zMinus ∈ box := by
  norm_num [box, zMinus]
lemma joukowski_zPlus : joukowski zPlus = ![(8 : ℝ)/5, 0] := by
  funext i
  fin_cases i <;> norm_num [joukowski, zPlus, rad]
lemma joukowski_zMinus : joukowski zMinus = ![(8 : ℝ)/5, 0] := by
  funext i
  fin_cases i <;> norm_num [joukowski, zMinus, rad]
lemma not_injectiveOn_joukowski_box : ¬ InjOn joukowski box := by
  intro hinj
  have heq : joukowski zPlus = joukowski zMinus := by
    rw [joukowski_zPlus, joukowski_zMinus]
  have hpq := hinj zPlus_mem_box zMinus_mem_box heq
  have hi := congrArg (fun p : Plane => p 1) hpq
  norm_num [zPlus, zMinus] at hi
/-- A nonzero Jacobian determinant with constant sign on an open bounded rectangle does not imply
injectivity, even for a `C¹` map with bounded image. -/
theorem nonzero_minor_not_injective_counterexample :
    IsOpen box ∧ Bornology.IsBounded box ∧ ContDiffOn ℝ 1 joukowski box ∧
      Bornology.IsBounded (joukowski '' box) ∧
      (∀ p ∈ box, 0 < (fderiv ℝ joukowski p) ![1, 0] 0 *
        (fderiv ℝ joukowski p) ![0, 1] 1 - (fderiv ℝ joukowski p) ![0, 1] 0 *
        (fderiv ℝ joukowski p) ![1, 0] 1) ∧ ¬ InjOn joukowski box :=
  ⟨box_open, box_bounded, contDiffOn_joukowski_box, joukowski_image_box_bounded,
    fun _ => fderiv_joukowski_det_pos_of_mem_box, not_injectiveOn_joukowski_box⟩

/-- Fully definable form of the counterexample: an index-two planar cell, a definable `C¹` vector
map with bounded image and everywhere positive Jacobian determinant, but no injectivity. -/
theorem definable_nonzero_minor_not_injective_counterexample (S : OMinStructure) :
    IsCell S 2 box 2 ∧ DMapOn S box joukowski ∧
      IsOpen box ∧ Bornology.IsBounded box ∧ ContDiffOn ℝ 1 joukowski box ∧
      Bornology.IsBounded (joukowski '' box) ∧
      (∀ p ∈ box, 0 < (fderiv ℝ joukowski p) ![1, 0] 0 *
        (fderiv ℝ joukowski p) ![0, 1] 1 - (fderiv ℝ joukowski p) ![0, 1] 0 *
        (fderiv ℝ joukowski p) ![1, 0] 1) ∧ ¬ InjOn joukowski box :=
  ⟨isCell_box S, dmapOn_joukowski_box S, box_open, box_bounded, contDiffOn_joukowski_box,
    joukowski_image_box_bounded, (fun _ => fderiv_joukowski_det_pos_of_mem_box),
    not_injectiveOn_joukowski_box⟩
end
end MinorObstruction
end CountingOMinimal

#print axioms CountingOMinimal.MinorObstruction.isCell_box
#print axioms CountingOMinimal.MinorObstruction.dmapOn_joukowski_box
#print axioms CountingOMinimal.MinorObstruction.hasFDerivAt_joukowski
#print axioms CountingOMinimal.MinorObstruction.nonzero_minor_not_injective_counterexample
#print axioms CountingOMinimal.MinorObstruction.definable_nonzero_minor_not_injective_counterexample
