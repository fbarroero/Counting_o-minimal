/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.Defs

/-!
A semialgebraic example testing the real-valued formulation of Section 6.
-/

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal
noncomputable section

/-- The hyperbola over the horizontal unit interval. -/
def badCurve : Set (Space 2) :=
  {x | 0 < x 0 ∧ x 0 < 1 ∧ x 0 * x 1 = 1}

private theorem semialgebraic_inter {n : ℕ} {A B : Set (Space n)}
    (hA : IsSemialgebraic n A) (hB : IsSemialgebraic n B) :
    IsSemialgebraic n (A ∩ B) := by
  have h := IsSemialgebraic.compl (IsSemialgebraic.union hA.compl hB.compl)
  convert h using 1
  ext x
  simp

/-- The example is semialgebraic, hence definable in every o-minimal structure. -/
theorem badCurve_semialgebraic : IsSemialgebraic 2 badCurve := by
  let p₀ : MvPolynomial (Fin 2) ℝ := -MvPolynomial.X 0
  let p₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - 1
  let p₂ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
  have h₀ : IsSemialgebraic 2 {x : Space 2 | 0 < x 0} := by
    have h := IsSemialgebraic.lt p₀
    convert h using 1 <;> ext x <;> simp [p₀]
  have h₁ : IsSemialgebraic 2 {x : Space 2 | x 0 < 1} := by
    have h := IsSemialgebraic.lt p₁
    convert h using 1 <;> ext x <;> simp [p₁]
  have h₂ : IsSemialgebraic 2 {x : Space 2 | x 0 * x 1 = 1} := by
    have h := IsSemialgebraic.zero p₂
    convert h using 1 <;> ext x <;> simp [p₂, sub_eq_zero]
  have h := semialgebraic_inter (semialgebraic_inter h₀ h₁) h₂
  unfold badCurve
  convert h using 1 <;> ext x <;> simp [and_assoc]

theorem badCurve_definable (S : OMinStructure) : S.Definable 2 badCurve :=
  S.semialgebraic 2 badCurve_semialgebraic

/-- The horizontal coordinate as an orthonormal system. -/
def badHorizontal : Fin 1 → Space 2 :=
  fun _ i => if i = 0 then 1 else 0

theorem badHorizontal_orthonormal : OrthonormalSystem 1 2 badHorizontal := by
  intro k l
  fin_cases k
  fin_cases l
  simp [badHorizontal, Fin.sum_univ_two]

@[simp] theorem badHorizontal_projCoeff (x : Space 2) (k : Fin 1) :
    projCoeff badHorizontal x k = x 0 := by
  fin_cases k
  simp [projCoeff, badHorizontal, Fin.sum_univ_two]

/-- Projection to the second coordinate axis. -/
def secondProjE (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => if i = 1 then x.ofLp 1 else 0)

/-- The corresponding map on `Space 2`. -/
def secondProj (x : Space 2) : Space 2 :=
  WithLp.ofLp (secondProjE (WithLp.toLp 2 x))

@[simp] theorem secondProj_apply (x : Space 2) (i : Fin 2) :
    secondProj x i = if i = 1 then x 1 else 0 := by
  fin_cases i <;> rfl

/-- The second coordinate axis, parametrized by `Space 1`. -/
def secondAxisLinear : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun y := WithLp.toLp 2 (fun i => if i = 1 then y.ofLp 0 else 0)
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- The parametrization of the second coordinate axis is a linear isometry. -/
def secondAxisE : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap := secondAxisLinear
  norm_map' y := by
    change ‖secondAxisLinear y‖ = ‖y‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [secondAxisLinear, Fin.sum_univ_two]

def secondAxis (y : Space 1) : Space 2 :=
  WithLp.ofLp (secondAxisE (WithLp.toLp 2 y))

@[simp] theorem secondAxis_apply (y : Space 1) (i : Fin 2) :
    secondAxis y i = if i = 1 then y 0 else 0 := by
  fin_cases i <;> simp [secondAxis, secondAxisE, secondAxisLinear]

/-- The points above height one on the second axis. -/
def badHeights : Set (Space 1) := {y | 1 < y 0}

/-- The horizontal coefficient projection is exactly the unit open interval. -/
theorem badHorizontalProjection :
    projCoeff badHorizontal '' badCurve =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change projCoeff badHorizontal x 0 ∈ Set.Ioo 0 1
    simpa using ⟨hx.1, hx.2.1⟩
  · intro hy
    have hy' : 0 < y 0 ∧ y 0 < 1 := by
      simpa [MeasurableEquiv.funUnique] using hy
    let x : Space 2 := fun i => if i = 0 then y 0 else (y 0)⁻¹
    have hx : x ∈ badCurve := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [x] using hy'.1
      · simpa [x] using hy'.2
      · change y 0 * (y 0)⁻¹ = 1
        exact mul_inv_cancel₀ (ne_of_gt hy'.1)
    refine ⟨x, hx, ?_⟩
    funext k
    fin_cases k
    simp [x]

/-- Its real Lebesgue measure is one. -/
theorem badHorizontalVolume : volume.real (projCoeff badHorizontal '' badCurve) = 1 := by
  rw [badHorizontalProjection]
  have hm : (volume : Measure (Space 1))
      ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo (0 : ℝ) 1) =
        volume (Set.Ioo (0 : ℝ) 1) :=
    (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)).nullMeasurableSet
  change ((volume : Measure (Space 1))
    ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo (0 : ℝ) 1)).toReal = 1
  rw [hm]
  simpa using Real.volume_real_Ioo_of_le (a := (0 : ℝ)) (b := 1) zero_le_one

theorem badCurve_one_lt_snd {x : Space 2} (hx : x ∈ badCurve) : 1 < x 1 := by
  have hx0 : x 0 ≠ 0 := ne_of_gt hx.1
  have hxi : x 1 = (x 0)⁻¹ := by
    apply mul_left_cancel₀ hx0
    rw [hx.2.2, mul_inv_cancel₀ hx0]
  rw [hxi]
  exact one_lt_inv_iff₀.mpr ⟨hx.1, hx.2.1⟩

/-- Projecting the hyperbola to the second coordinate gives exactly all
heights above one. -/
theorem secondProj_badCurve :
    secondProj '' badCurve = secondAxis '' badHeights := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    let y : Space 1 := fun _ => x 1
    have hy : y ∈ badHeights := badCurve_one_lt_snd hx
    refine ⟨y, hy, ?_⟩
    funext i
    fin_cases i <;> simp [y]
  · rintro ⟨y, hy, rfl⟩
    have hr : (0 : ℝ) < y 0 := zero_lt_one.trans hy
    let x : Space 2 := fun i => if i = 0 then (y 0)⁻¹ else y 0
    have hx : x ∈ badCurve := by
      refine ⟨?_, ?_, ?_⟩
      · change (0 : ℝ) < (y 0)⁻¹
        exact inv_pos.mpr hr
      · change (y 0)⁻¹ < 1
        exact inv_lt_one_of_one_lt₀ hy
      · change (y 0)⁻¹ * y 0 = 1
        exact inv_mul_cancel₀ (ne_of_gt hr)
    refine ⟨x, hx, ?_⟩
    funext i
    fin_cases i <;> simp [x]

/-- Hausdorff measure transported to the Euclidean copy, on arbitrary sets. -/
theorem H_apply_toLp_ce {n j : ℕ} (s : Set (Space n)) :
    H n j s = (Measure.euclideanHausdorffMeasure j :
      Measure (EuclideanSpace ℝ (Fin n))) (WithLp.toLp 2 '' s) := by
  rw [H]
  calc
    (Measure.map WithLp.ofLp (Measure.euclideanHausdorffMeasure j :
      Measure (EuclideanSpace ℝ (Fin n)))) s =
        Measure.euclideanHausdorffMeasure j (WithLp.ofLp ⁻¹' s) := by
          exact (MeasurableEquiv.toLp 2 (Space n)).symm.map_apply s
    _ = _ := by
      congr 1
      ext x
      constructor
      · intro hx
        exact ⟨WithLp.ofLp x, hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy

theorem H_eq_volume_ce (n : ℕ) : H n n = (volume : Measure (Space n)) := by
  rw [H, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact (PiLp.volume_preserving_ofLp (Fin n)).map_eq

theorem H_isometry_image_ce {p q j : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)} (hf : Isometry f)
    (s : Set (Space p)) :
    H q j (WithLp.ofLp '' (f '' (WithLp.toLp 2 '' s))) = H p j s := by
  rw [H_apply_toLp_ce, H_apply_toLp_ce]
  have himage : WithLp.toLp 2 ''
      (WithLp.ofLp '' (f '' (WithLp.toLp 2 '' s))) = f '' (WithLp.toLp 2 '' s) := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨WithLp.ofLp (f (WithLp.toLp 2 x)),
        ⟨f (WithLp.toLp 2 x), ⟨x, hx, rfl⟩, rfl⟩, by simp⟩
  rw [himage, hf.euclideanHausdorffMeasure_image]

theorem euclideanHausdorffMeasure_image_le_of_lipschitz_ce {n j : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith 1 f) (s : Set (EuclideanSpace ℝ (Fin n))) :
    Measure.euclideanHausdorffMeasure j (f '' s) ≤
      Measure.euclideanHausdorffMeasure j s := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    Measure.nnreal_smul_coe_apply]
  exact mul_le_mul_of_nonneg_left
    (by simpa using hf.hausdorffMeasure_image_le (d := (j : ℝ)) (by positivity) s)
    zero_le

/-- The second-coordinate projection is nonexpansive. -/
theorem lipschitz_secondProjE : LipschitzWith 1 secondProjE := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hsub : secondProjE x - secondProjE y = secondProjE (x - y) := by
    ext i
    fin_cases i <;> simp [secondProjE]
  rw [hsub, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [secondProjE, Fin.sum_univ_two]
  norm_num
  positivity

/-- The isometric parametrization transports one-dimensional Hausdorff measure
onto the second axis. -/
theorem H_secondAxis_image (A : Set (Space 1)) :
    H 2 1 (secondAxis '' A) = H 1 1 A := by
  have hi := H_isometry_image_ce (j := 1) (s := A) secondAxisE.isometry
  have heq : WithLp.ofLp '' (secondAxisE '' (WithLp.toLp 2 '' A)) =
      secondAxis '' A := by
    ext z
    constructor
    · rintro ⟨x, ⟨y, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨secondAxisE (WithLp.toLp 2 y),
        ⟨WithLp.toLp 2 y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  rw [heq] at hi
  exact hi

/-- The set of heights has infinite volume. -/
theorem H_badHeights : H 1 1 badHeights = ⊤ := by
  rw [H_eq_volume_ce]
  have heq : badHeights =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioi (1 : ℝ) := by
    ext y
    rfl
  rw [heq]
  have hm : (volume : Measure (Space 1))
      ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioi (1 : ℝ)) =
        volume (Set.Ioi (1 : ℝ)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (1 : ℝ))).nullMeasurableSet
  rw [hm, Real.volume_Ioi]

/-- The projected graph has infinite Hausdorff measure. -/
theorem H_secondProj_badCurve : H 2 1 (secondProj '' badCurve) = ⊤ := by
  rw [secondProj_badCurve, H_secondAxis_image, H_badHeights]

/-- Coordinate projection gives the corresponding lower bound for the graph. -/
theorem H_secondProj_badCurve_le : H 2 1 (secondProj '' badCurve) ≤ H 2 1 badCurve := by
  rw [H_apply_toLp_ce, H_apply_toLp_ce]
  have heq : WithLp.toLp 2 '' (secondProj '' badCurve) =
      secondProjE '' (WithLp.toLp 2 '' badCurve) := by
    ext z
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 y, ⟨y, hy, rfl⟩, by
        apply WithLp.ofLp_injective
        rfl⟩
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨secondProj y, ⟨y, hy, rfl⟩, ?_⟩
      apply WithLp.ofLp_injective
      rfl
  rw [heq]
  exact euclideanHausdorffMeasure_image_le_of_lipschitz_ce lipschitz_secondProjE _

/-- The curve has infinite `H¹`, despite having unit horizontal projection. -/
theorem H_badCurve : H 2 1 badCurve = ⊤ := by
  apply top_unique
  rw [← H_secondProj_badCurve]
  exact H_secondProj_badCurve_le

/-- In particular, the real-valued right-hand side used in (6.3) vanishes. -/
theorem H_badCurve_toReal : (H 2 1 badCurve).toReal = 0 := by
  rw [H_badCurve, ENNReal.toReal_top]

/-- Machine-checked failure of the pointwise real-valued projection estimate
when no finiteness hypothesis is imposed. -/
theorem badCurve_real_projection_counterexample :
    ¬ volume.real (projCoeff badHorizontal '' badCurve) ≤ (H 2 1 badCurve).toReal := by
  rw [badHorizontalVolume, H_badCurve_toReal]
  norm_num

/-- Points of the hyperbola are uniquely determined by their horizontal
coordinate. -/
theorem badCurve_ext_of_fst_eq {x y : Space 2} (hx : x ∈ badCurve) (hy : y ∈ badCurve)
    (hxy : x 0 = y 0) : x = y := by
  funext i
  fin_cases i
  · exact hxy
  · apply mul_left_cancel₀ (ne_of_gt hx.1)
    calc
      x 0 * x 1 = 1 := hx.2.2
      _ = y 0 * y 1 := hy.2.2.symm
      _ = x 0 * y 1 := by rw [hxy]

/-- A graph contained in the identity-image of the curve and having the full
horizontal projection must be the whole curve.  Thus the Skolem step offers no
finite-measure representative in this example. -/
theorem badCurve_unique_graph_cover {G : Set (Space 2)}
    (hsub : G ⊆ badCurve)
    (hcover : projCoeff badHorizontal '' G = projCoeff badHorizontal '' badCurve) :
    G = badCurve := by
  apply Set.Subset.antisymm hsub
  intro x hx
  have hp : projCoeff badHorizontal x ∈ projCoeff badHorizontal '' badCurve :=
    ⟨x, hx, rfl⟩
  rw [← hcover] at hp
  rcases hp with ⟨g, hg, hpg⟩
  have hfst : g 0 = x 0 := by
    have h := congrFun hpg 0
    simpa using h
  have hgx : g = x := badCurve_ext_of_fst_eq (hsub hg) hx hfst
  rw [← hgx]
  exact hg

/-- Consequently the covering graph has the same infinite Hausdorff measure as
the curve. -/
theorem H_unique_badCurve_graph {G : Set (Space 2)}
    (hsub : G ⊆ badCurve)
    (hcover : projCoeff badHorizontal '' G = projCoeff badHorizontal '' badCurve) :
    H 2 1 G = ⊤ := by
  rw [badCurve_unique_graph_cover hsub hcover, H_badCurve]

/-- A convenient point of the hyperbola with prescribed positive first
coordinate. -/
def curvePoint (u : ℝ) : Space 2 := fun i => if i = 0 then u else u⁻¹

@[simp] theorem curvePoint_zero (u : ℝ) : curvePoint u 0 = u := by
  rfl

@[simp] theorem curvePoint_one (u : ℝ) : curvePoint u 1 = u⁻¹ := by
  rfl

 theorem curvePoint_mem {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : curvePoint u ∈ badCurve := by
  exact ⟨hu.1, hu.2, by rw [curvePoint_zero, curvePoint_one, mul_inv_cancel₀ (ne_of_gt hu.1)]⟩

@[simp] theorem projCoeff_two_apply (e : Fin 1 → Space 2) (x : Space 2) (k : Fin 1) :
    projCoeff e x k = e 0 0 * x 0 + e 0 1 * x 1 := by
  fin_cases k
  simp [projCoeff, Fin.sum_univ_two]

/-- The scalar expression of an arbitrary coefficient projection on the curve. -/
def badForm (a b u : ℝ) : ℝ := a * u + b / u

theorem curvePoint_mem_of_badForm {e : Fin 1 → Space 2} {u r : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hr : badForm (e 0 0) (e 0 1) u = r) :
    ∃ x ∈ badCurve, projCoeff e x 0 = r := by
  refine ⟨curvePoint u, curvePoint_mem hu, ?_⟩
  rw [projCoeff_two_apply, curvePoint_zero, curvePoint_one]
  change badForm (e 0 0) (e 0 1) u = r
  exact hr

/-- A one-dimensional measure-preserving coordinate preimage of `Ioi`. -/
private theorem funUnique_measure_Ioi (r : ℝ) :
    (volume : Measure (Space 1))
      ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioi r) = ⊤ := by
  have hm : (volume : Measure (Space 1))
      ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioi r) = volume (Set.Ioi r) :=
    (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
      (measurableSet_Ioi : MeasurableSet (Set.Ioi r)).nullMeasurableSet
  rw [hm, Real.volume_Ioi]

theorem orthonormalSystem_two_sq {e : Fin 1 → Space 2}
    (he : OrthonormalSystem 1 2 e) : e 0 0 ^ 2 + e 0 1 ^ 2 = 1 := by
  simpa [Fin.sum_univ_two, pow_two] using he 0 0

 theorem abs_le_one_of_orthonormalSystem_two_zero {e : Fin 1 → Space 2}
    (he : OrthonormalSystem 1 2 e) : |e 0 0| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [sq_nonneg (e 0 1), orthonormalSystem_two_sq he]

 theorem abs_le_one_of_orthonormalSystem_two_one {e : Fin 1 → Space 2}
    (he : OrthonormalSystem 1 2 e) : |e 0 1| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [sq_nonneg (e 0 0), orthonormalSystem_two_sq he]

private theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]
  calc
    |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg b) zero_le_one
    _ = 1 := one_mul 1

 theorem continuousOn_badForm {a b t : ℝ} (ht : 0 < t) :
    ContinuousOn (badForm a b) (Set.Icc t (1 / 2)) := by
  apply ContinuousOn.add
  · exact continuousOn_const.mul continuousOn_id
  · apply ContinuousOn.div continuousOn_const continuousOn_id
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le ht hx.1)

/-- The small positive parameters used to force large projected values. -/
theorem exists_badForm_gt {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hbpos : 0 < b) (r : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ r < badForm a b t := by
  let D : ℝ := 2 * (1 + |a| + |r|)
  let t : ℝ := b / D
  have hD2 : 2 ≤ D := by
    dsimp [D]
    nlinarith [abs_nonneg a, abs_nonneg r]
  have hD : 0 < D := zero_lt_two.trans_le hD2
  have ht : 0 < t := div_pos hbpos hD
  have hbt : b ≤ 1 := by simpa [abs_of_pos hbpos] using hb
  have ht12 : t ≤ 1 / 2 := by
    dsimp [t]
    rw [div_le_iff₀ hD]
    nlinarith
  have habneg : -1 ≤ a * b := by
    have h := neg_abs_le (a * b)
    have h' := abs_mul_le_one ha hb
    linarith
  have hterm : -(1 / 2 : ℝ) ≤ a * b / D := by
    rw [le_div_iff₀ hD]
    nlinarith
  have hv : badForm a b t = a * b / D + D := by
    dsimp [badForm, t]
    field_simp [hbpos.ne', hD.ne']
    <;> ring
  refine ⟨t, ht, ht12, ?_⟩
  rw [hv]
  dsimp [D]
  nlinarith [le_abs_self r, abs_nonneg a, abs_nonneg r]

/-- The negative-coefficient version. -/
theorem exists_badForm_lt {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hbneg : b < 0) (r : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ badForm a b t < -r := by
  let D : ℝ := 2 * (1 + |a| + |r|)
  let t : ℝ := (-b) / D
  have hD2 : 2 ≤ D := by
    dsimp [D]
    nlinarith [abs_nonneg a, abs_nonneg r]
  have hD : 0 < D := zero_lt_two.trans_le hD2
  have hbpos : 0 < -b := neg_pos.mpr hbneg
  have ht : 0 < t := div_pos hbpos hD
  have hbt : -b ≤ 1 := by
    have hb' : |-b| ≤ 1 := by simpa using hb
    simpa [abs_of_pos hbpos] using hb'
  have ht12 : t ≤ 1 / 2 := by
    dsimp [t]
    rw [div_le_iff₀ hD]
    nlinarith
  have hab : 0 < -b := hbpos
  have hablt : a * (-b) ≤ 1 := by
    have h := le_abs_self (a * (-b))
    have h' : |a * (-b)| ≤ 1 := by
      simpa only [mul_neg, abs_neg] using abs_mul_le_one ha hb
    linarith
  have hterm : a * (-b) / D ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hD]
    nlinarith
  have hv : badForm a b t = a * (-b) / D - D := by
    dsimp [badForm, t]
    field_simp [hbneg.ne, hD.ne']
    <;> ring
  refine ⟨t, ht, ht12, ?_⟩
  rw [hv]
  dsimp [D]
  nlinarith [le_abs_self r, abs_nonneg a, abs_nonneg r]

/-- A nonhorizontal positive-sloped projection contains a whole upper ray. -/
theorem badProjection_Ioi_subset {e : Fin 1 → Space 2}
    (he : OrthonormalSystem 1 2 e) (hb : 0 < e 0 1) :
    (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹'
        Set.Ioi (badForm (e 0 0) (e 0 1) (1 / 2)) ⊆
      projCoeff e '' badCurve := by
  intro y hy
  change badForm (e 0 0) (e 0 1) (1 / 2) < y 0 at hy
  obtain ⟨t, ht, ht12, hgt⟩ := exists_badForm_gt
    (abs_le_one_of_orthonormalSystem_two_zero he)
    (abs_le_one_of_orthonormalSystem_two_one he) hb (y 0)
  have hcont := continuousOn_badForm (a := e 0 0) (b := e 0 1) ht
  have hI := intermediate_value_Icc' ht12 hcont
  have hyI : y 0 ∈ Set.Icc (badForm (e 0 0) (e 0 1) (1 / 2))
      (badForm (e 0 0) (e 0 1) t) := ⟨hy.le, hgt.le⟩
  rcases hI hyI with ⟨u, hu, hfu⟩
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le ht hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩
  obtain ⟨x, hx, hpx⟩ := curvePoint_mem_of_badForm (e := e) hu01 hfu
  refine ⟨x, hx, ?_⟩
  funext k
  fin_cases k
  exact hpx

private theorem funUnique_measure_Iio (r : ℝ) :
    (volume : Measure (Space 1))
      ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Iio r) = ⊤ := by
  have hm : (volume : Measure (Space 1))
      ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Iio r) = volume (Set.Iio r) :=
    (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
      (measurableSet_Iio : MeasurableSet (Set.Iio r)).nullMeasurableSet
  rw [hm, Real.volume_Iio]

/-- A nonhorizontal negative-sloped projection contains a whole lower ray. -/
theorem badProjection_Iio_subset {e : Fin 1 → Space 2}
    (he : OrthonormalSystem 1 2 e) (hb : e 0 1 < 0) :
    (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹'
        Set.Iio (badForm (e 0 0) (e 0 1) (1 / 2)) ⊆
      projCoeff e '' badCurve := by
  intro y hy
  change y 0 < badForm (e 0 0) (e 0 1) (1 / 2) at hy
  obtain ⟨t, ht, ht12, hlt⟩ := exists_badForm_lt
    (abs_le_one_of_orthonormalSystem_two_zero he)
    (abs_le_one_of_orthonormalSystem_two_one he) hb (-y 0)
  have hcont := continuousOn_badForm (a := e 0 0) (b := e 0 1) ht
  have hI := intermediate_value_Icc ht12 hcont
  have hyI : y 0 ∈ Set.Icc (badForm (e 0 0) (e 0 1) t)
      (badForm (e 0 0) (e 0 1) (1 / 2)) := by
    exact ⟨(by simpa using hlt.le), hy.le⟩
  rcases hI hyI with ⟨u, hu, hfu⟩
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le ht hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩
  obtain ⟨x, hx, hpx⟩ := curvePoint_mem_of_badForm (e := e) hu01 hfu
  refine ⟨x, hx, ?_⟩
  funext k
  fin_cases k
  exact hpx

/-- Any genuinely slanted projection has infinite Lebesgue measure. -/
theorem volume_badProjection_of_ne_zero {e : Fin 1 → Space 2}
    (he : OrthonormalSystem 1 2 e) (hb : e 0 1 ≠ 0) :
    volume (projCoeff e '' badCurve) = ⊤ := by
  rcases lt_or_gt_of_ne hb with hbneg | hbpos
  · apply top_unique
    rw [← funUnique_measure_Iio (badForm (e 0 0) (e 0 1) (1 / 2))]
    exact measure_mono (badProjection_Iio_subset he hbneg)
  · apply top_unique
    rw [← funUnique_measure_Ioi (badForm (e 0 0) (e 0 1) (1 / 2))]
    exact measure_mono (badProjection_Ioi_subset he hbpos)

/-- Consequently its `Measure.real` value is zero. -/
theorem volume_real_badProjection_of_ne_zero {e : Fin 1 → Space 2}
    (he : OrthonormalSystem 1 2 e) (hb : e 0 1 ≠ 0) :
    volume.real (projCoeff e '' badCurve) = 0 := by
  rw [Measure.real, volume_badProjection_of_ne_zero he hb, ENNReal.toReal_top]

/-- Horizontal and reflected-horizontal projections both have volume one. -/
theorem volume_real_badProjection_of_vertical_zero {e : Fin 1 → Space 2}
    (he : OrthonormalSystem 1 2 e) (hb : e 0 1 = 0) :
    volume.real (projCoeff e '' badCurve) = 1 := by
  have ha2 : e 0 0 ^ 2 = 1 := by
    have h := orthonormalSystem_two_sq he
    rw [hb] at h
    nlinarith
  have haabs : |e 0 0| = 1 := by
    have h := (sq_eq_sq_iff_abs_eq_abs (a := e 0 0) (b := (1 : ℝ))).mp
      (by simpa using ha2)
    simpa using h
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp haabs with ha | ha
  · have heq : e = badHorizontal := by
      funext k i
      fin_cases k
      fin_cases i
      · simp [badHorizontal, ha]
      · simp [badHorizontal, hb]
    rw [heq, badHorizontalVolume]
  · have hproj : projCoeff e '' badCurve =
        (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 0 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change projCoeff e x 0 ∈ Set.Ioo (-1 : ℝ) 0
        rw [projCoeff_two_apply, ha, hb]
        constructor <;> nlinarith [hx.1, hx.2.1]
      · intro hy
        have hy' : (-1 : ℝ) < y 0 ∧ y 0 < 0 := by
          simpa [MeasurableEquiv.funUnique] using hy
        have hu : -y 0 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> nlinarith
        have hf : badForm (e 0 0) (e 0 1) (-y 0) = y 0 := by
          simp [badForm, ha, hb]
        obtain ⟨x, hx, hpx⟩ := curvePoint_mem_of_badForm (e := e) hu hf
        refine ⟨x, hx, ?_⟩
        funext k
        fin_cases k
        exact hpx
    rw [hproj]
    have hm : (volume : Measure (Space 1))
        ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 0) =
          volume (Set.Ioo (-1 : ℝ) 0) :=
      (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (-1 : ℝ) 0)).nullMeasurableSet
    change ((volume : Measure (Space 1))
      ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 0)).toReal = 1
    rw [hm]
    have h := Real.volume_real_Ioo_of_le (a := (-1 : ℝ)) (b := 0) (by norm_num)
    simpa using h

/-- Every coefficient projection has real volume at most one. -/
theorem volume_real_badProjection_le_one {e : Fin 1 → Space 2}
    (he : OrthonormalSystem 1 2 e) :
    volume.real (projCoeff e '' badCurve) ≤ 1 := by
  by_cases hb : e 0 1 = 0
  · exact (volume_real_badProjection_of_vertical_zero he hb).le
  · rw [volume_real_badProjection_of_ne_zero he hb]
    exact zero_le_one

/-- `V'` of the example is exactly one. -/
theorem V'_badCurve : V' 2 badCurve 1 = 1 := by
  rw [V', if_neg (by norm_num : (1 : ℕ) ≠ 0)]
  let Q : Set ℝ := {t : ℝ | ∃ e : Fin 1 → Space 2, OrthonormalSystem 1 2 e ∧
    t = volume.real (projCoeff e '' badCurve)}
  change sSup Q = 1
  have hQ : Q.Nonempty := by
    refine ⟨1, badHorizontal, badHorizontal_orthonormal, ?_⟩
    exact badHorizontalVolume.symm
  have hbound : ∀ t ∈ Q, t ≤ 1 := by
    rintro t ⟨e, he, rfl⟩
    exact volume_real_badProjection_le_one he
  have hbdd : BddAbove Q := ⟨1, hbound⟩
  apply le_antisymm
  · exact csSup_le hQ hbound
  · exact le_csSup hbdd (by
      refine ⟨badHorizontal, badHorizontal_orthonormal, ?_⟩
      exact badHorizontalVolume.symm)

/-- Positive `V'`, for convenient comparison with the failed real-valued fibre
estimate. -/
theorem V'_badCurve_pos : 0 < V' 2 badCurve 1 := by
  rw [V'_badCurve]
  norm_num

/-- The matrix action on the Euclidean copy of `Space 2`. -/
def endApplyE (φ : End 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (toMatrix φ |>.mulVec x.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    apply WithLp.ofLp_injective
    simp [Matrix.mulVec_smul]

/-- An orthogonal matrix preserves the Euclidean inner product. -/
theorem endApplyE_inner {φ : End 2} (hφ : φ ∈ orthogonalGroup 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (endApplyE φ x) (endApplyE φ y) = inner ℝ x y := by
  have hmat : (toMatrix φ).transpose * toMatrix φ = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hφ
  have h := Matrix.dotProduct_transpose_mulVec (A := toMatrix φ)
    x.ofLp ((toMatrix φ).mulVec y.ofLp)
  rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec] at h
  simpa [endApplyE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h.symm

/-- Orthogonal matrices give linear isometries. -/
def endApplyE_isometry {φ : End 2} (hφ : φ ∈ orthogonalGroup 2) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (endApplyE φ).isometryOfInner (endApplyE_inner hφ)

/-- `H` is preserved by every orthogonal matrix action. -/
theorem H_endApply_image {φ : End 2} (hφ : φ ∈ orthogonalGroup 2) (A : Set (Space 2)) :
    H 2 1 (endApply φ '' A) = H 2 1 A := by
  have hi := H_isometry_image_ce (j := 1) (s := A) (endApplyE_isometry hφ).isometry
  have heq : WithLp.ofLp '' (endApplyE_isometry hφ '' (WithLp.toLp 2 '' A)) =
      endApply φ '' A := by
    simp only [Set.image_image]
    apply Set.image_congr
    intro x hx
    rfl
  rw [heq] at hi
  exact hi

/-- The row of an orthogonal matrix, as an orthonormal system. -/
def firstRowSystem (φ : End 2) : Fin 1 → Space 2 := fun _ i => toMatrix φ 0 i

 theorem firstRowSystem_orthonormal {φ : End 2} (hφ : φ ∈ orthogonalGroup 2) :
    OrthonormalSystem 1 2 (firstRowSystem φ) := by
  have hm : toMatrix φ * (toMatrix φ).transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hφ
  have h00 := congrFun (congrFun hm 0) 0
  intro k l
  fin_cases k
  fin_cases l
  simpa [firstRowSystem, Matrix.mul_apply, Matrix.one_apply, pow_two] using h00

@[simp] theorem badFirstCoords_endApply (φ : End 2) (x : Space 2) :
    (fun _ : Fin 1 => endApply φ x 0) = projCoeff (firstRowSystem φ) x := by
  funext k
  rfl

/-- Plain first coordinates on `Space 2`. -/
def badFirstCoords (x : Space 2) : Space 1 := fun _ => x 0

 theorem badFirstCoords_endApply' (φ : End 2) (x : Space 2) :
    badFirstCoords (endApply φ x) = projCoeff (firstRowSystem φ) x :=
  badFirstCoords_endApply φ x

 theorem badFirstCoords_endApply_image (φ : End 2) (D : Set (Space 2)) :
    badFirstCoords '' (endApply φ '' D) = projCoeff (firstRowSystem φ) '' D := by
  rw [Set.image_image]
  exact Set.image_congr (fun x _ => badFirstCoords_endApply' φ x)

/-- Swapping the two coordinates. -/
def swapLinear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i => if i = 0 then x.ofLp 1 else x.ofLp 0)
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

 def swapE : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap := swapLinear
  norm_map' x := by
    change ‖swapLinear x‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [swapLinear, Fin.sum_univ_two, add_comm]

 def swapSpace (x : Space 2) : Space 2 := WithLp.ofLp (swapE (WithLp.toLp 2 x))

@[simp] theorem swapSpace_apply (x : Space 2) (i : Fin 2) :
    swapSpace x i = if i = 0 then x 1 else x 0 := by
  fin_cases i <;> simp [swapSpace, swapE, swapLinear]

/-- The swap preserves Hausdorff measure. -/
theorem H_swapSpace_image (A : Set (Space 2)) :
    H 2 1 (swapSpace '' A) = H 2 1 A := by
  have hi := H_isometry_image_ce (j := 1) (s := A) swapE.isometry
  have heq : WithLp.ofLp '' (swapE '' (WithLp.toLp 2 '' A)) = swapSpace '' A := by
    simp only [Set.image_image]
    apply Set.image_congr
    intro x hx
    rfl
  rw [heq] at hi
  exact hi

/-- Second-coordinate projection is measure-nonincreasing on every set. -/
theorem H_secondProj_le (A : Set (Space 2)) :
    H 2 1 (secondProj '' A) ≤ H 2 1 A := by
  rw [H_apply_toLp_ce, H_apply_toLp_ce]
  have heq : WithLp.toLp 2 '' (secondProj '' A) =
      secondProjE '' (WithLp.toLp 2 '' A) := by
    ext z
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 y, ⟨y, hy, rfl⟩, by
        apply WithLp.ofLp_injective
        rfl⟩
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨secondProj y, ⟨y, hy, rfl⟩, ?_⟩
      apply WithLp.ofLp_injective
      rfl
  rw [heq]
  exact euclideanHausdorffMeasure_image_le_of_lipschitz_ce lipschitz_secondProjE _

/-- The one-dimensional measure of the horizontal projection bounds `H` of
the original set after identifying it with the horizontal axis. -/
theorem H_badFirstCoords_le (A : Set (Space 2)) :
    H 1 1 (badFirstCoords '' A) ≤ H 2 1 A := by
  have hset : secondProj '' (swapSpace '' A) = secondAxis '' (badFirstCoords '' A) := by
    simp only [Set.image_image]
    apply Set.image_congr
    intro x hx
    funext i
    fin_cases i <;> simp [badFirstCoords]
  calc
    H 1 1 (badFirstCoords '' A) = H 2 1 (secondAxis '' (badFirstCoords '' A)) :=
      (H_secondAxis_image _).symm
    _ = H 2 1 (secondProj '' (swapSpace '' A)) := by rw [hset]
    _ ≤ H 2 1 (swapSpace '' A) := H_secondProj_le _
    _ = H 2 1 A := H_swapSpace_image A

/-- Any covering graph of a horizontally injective set is the whole set. -/
theorem graph_eq_of_injOn {D G : Set (Space 2)}
    (hsub : G ⊆ D) (hcover : badFirstCoords '' G = badFirstCoords '' D)
    (hinj : Set.InjOn badFirstCoords D) : G = D := by
  apply Set.Subset.antisymm hsub
  intro z hz
  have hp : badFirstCoords z ∈ badFirstCoords '' D := ⟨z, hz, rfl⟩
  rw [← hcover] at hp
  rcases hp with ⟨w, hw, hwz⟩
  have h := hinj (hsub hw) hz hwz
  rw [← h]
  exact hw

/-- Every covering graph of every orthogonal image of the curve has infinite
`H¹`.  These are exactly the graph fibres used in the paper's construction. -/
theorem H_orthogonal_badCurve_graph {φ : End 2} (hφ : φ ∈ orthogonalGroup 2)
    {G : Set (Space 2)} (hsub : G ⊆ endApply φ '' badCurve)
    (hcover : badFirstCoords '' G = badFirstCoords '' (endApply φ '' badCurve)) :
    H 2 1 G = ⊤ := by
  have hrow : OrthonormalSystem 1 2 (firstRowSystem φ) := firstRowSystem_orthonormal hφ
  by_cases hb : firstRowSystem φ 0 1 = 0
  · have hinj : Set.InjOn badFirstCoords (endApply φ '' badCurve) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rw [badFirstCoords_endApply', badFirstCoords_endApply'] at hxy
      have hz := congrFun hxy 0
      rw [projCoeff_two_apply, projCoeff_two_apply, hb] at hz
      simp only [zero_mul, add_zero] at hz
      have ha2 : firstRowSystem φ 0 0 ^ 2 = 1 := by
        have hs := orthonormalSystem_two_sq hrow
        rw [hb] at hs
        nlinarith
      have hane : firstRowSystem φ 0 0 ≠ 0 := by
        intro ha
        rw [ha] at ha2
        norm_num at ha2
      have hx0 : x 0 = y 0 := mul_left_cancel₀ hane hz
      have hxy' : x = y := badCurve_ext_of_fst_eq hx hy hx0
      rw [hxy']
    rw [graph_eq_of_injOn hsub hcover hinj, H_endApply_image hφ, H_badCurve]
  · have hfirst : projCoeff (firstRowSystem φ) '' badCurve = badFirstCoords '' G := by
      calc
        projCoeff (firstRowSystem φ) '' badCurve =
            badFirstCoords '' (endApply φ '' badCurve) :=
          (badFirstCoords_endApply_image φ badCurve).symm
        _ = badFirstCoords '' G := hcover.symm
    have hle := H_badFirstCoords_le G
    rw [← hfirst, H_eq_volume_ce, volume_badProjection_of_ne_zero hrow hb] at hle
    exact top_unique hle

/-- The paper's `orthSupH` of `CountingOMinimal/Section6.lean`, restated under a local name.

This is an `abbrev`, not a copy: the counterexample below therefore bites on the real
definition, and `orthSupHCE` is definitionally `orthSupH`. -/
abbrev orthSupHCE {m n : ℕ} (Z' : Set (Space (n * n + m + n))) (j : ℕ) (T : Space m) : ℝ :=
  orthSupH Z' j T

/-- The original family may be taken with zero parameters. -/
theorem badCurve_definableFamily (S : OMinStructure) :
    S.IsDefinableFamily (m := 0) (n := 2) badCurve := badCurve_definable S

/-- Infinite Hausdorff measure transfers from each transformed graph to the
corresponding fibre before applying the orthogonal matrix. -/
theorem H_badSkolem_fiber {m : ℕ} {Z' : Set (Space (2 * 2 + m + 2))} {T : Space m}
    (hgraph : ∀ φ : End 2, φ ∈ orthogonalGroup 2 →
      endApply φ '' (fiber Z' (pair φ T)) ⊆ endApply φ '' badCurve ∧
      badFirstCoords '' (endApply φ '' (fiber Z' (pair φ T))) =
        badFirstCoords '' (endApply φ '' badCurve))
    (φ : End 2) (hφ : φ ∈ orthogonalGroup 2) :
    H 2 1 (fiber Z' (pair φ T)) = ⊤ := by
  have hg := H_orthogonal_badCurve_graph hφ (hgraph φ hφ).1 (hgraph φ hφ).2
  rw [← H_endApply_image hφ]
  exact hg

 theorem H_badSkolem_fiber_toReal {m : ℕ} {Z' : Set (Space (2 * 2 + m + 2))} {T : Space m}
    (hgraph : ∀ φ : End 2, φ ∈ orthogonalGroup 2 →
      endApply φ '' (fiber Z' (pair φ T)) ⊆ endApply φ '' badCurve ∧
      badFirstCoords '' (endApply φ '' (fiber Z' (pair φ T))) =
        badFirstCoords '' (endApply φ '' badCurve))
    (φ : End 2) (hφ : φ ∈ orthogonalGroup 2) :
    (H 2 1 (fiber Z' (pair φ T))).toReal = 0 := by
  rw [H_badSkolem_fiber hgraph φ hφ, ENNReal.toReal_top]

/-- Identity matrices belong to the orthogonal group (a local proof avoiding
all statement-layer dependencies). -/
theorem ofMatrix_one_mem_orthogonalGroup_two :
    ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup 2 := by
  rw [orthogonalGroup]
  change toMatrix (ofMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
    Matrix.orthogonalGroup (Fin 2) ℝ
  rw [toMatrix_ofMatrix, Matrix.mem_orthogonalGroup_iff]
  simp

/-- For the paper's graph construction on this example, the whole real-valued
supremum collapses to zero. -/
theorem orthSupHCE_badSkolem_eq_zero {m : ℕ} {Z' : Set (Space (2 * 2 + m + 2))}
    (T : Space m)
    (hgraph : ∀ φ : End 2, φ ∈ orthogonalGroup 2 →
      endApply φ '' (fiber Z' (pair φ T)) ⊆ endApply φ '' badCurve ∧
      badFirstCoords '' (endApply φ '' (fiber Z' (pair φ T))) =
        badFirstCoords '' (endApply φ '' badCurve)) :
    orthSupHCE Z' 1 T = 0 := by
  let Q : Set ℝ := {t : ℝ | ∃ φ : End 2, φ ∈ orthogonalGroup 2 ∧
    t = (H 2 1 (fiber Z' (pair φ T))).toReal}
  have hQ : Q = {0} := by
    ext t
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      simp only [Set.mem_singleton_iff]
      exact H_badSkolem_fiber_toReal hgraph φ hφ
    · intro ht
      have ht0 : t = 0 := by simpa using ht
      subst t
      exact ⟨ofMatrix 1, ofMatrix_one_mem_orthogonalGroup_two,
        (H_badSkolem_fiber_toReal hgraph (ofMatrix 1)
          ofMatrix_one_mem_orthogonalGroup_two).symm⟩
  change sSup Q = 0
  simp [hQ]

/-- In particular, no family with the paper's covering-graph identities can
satisfy (6.3) for this semialgebraic `badCurve`. -/
theorem badSkolem_fails_6_3 {m : ℕ} {Z' : Set (Space (2 * 2 + m + 2))}
    (T : Space m)
    (hgraph : ∀ φ : End 2, φ ∈ orthogonalGroup 2 →
      endApply φ '' (fiber Z' (pair φ T)) ⊆ endApply φ '' badCurve ∧
      badFirstCoords '' (endApply φ '' (fiber Z' (pair φ T))) =
        badFirstCoords '' (endApply φ '' badCurve)) :
    ¬ V' 2 badCurve 1 ≤ orthSupHCE Z' 1 T := by
  rw [V'_badCurve, orthSupHCE_badSkolem_eq_zero T hgraph]
  norm_num

end
end CountingOMinimal

#print axioms CountingOMinimal.badCurve_semialgebraic
#print axioms CountingOMinimal.badHorizontalVolume
#print axioms CountingOMinimal.H_badCurve
#print axioms CountingOMinimal.badCurve_unique_graph_cover
#print axioms CountingOMinimal.V'_badCurve
#print axioms CountingOMinimal.H_orthogonal_badCurve_graph
#print axioms CountingOMinimal.H_badSkolem_fiber
#print axioms CountingOMinimal.orthSupHCE_badSkolem_eq_zero
#print axioms CountingOMinimal.badSkolem_fails_6_3
