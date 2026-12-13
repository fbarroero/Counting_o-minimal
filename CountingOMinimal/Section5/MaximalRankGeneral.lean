/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the maximal-rank locus in general dimension, and Proposition 5.6 from singular-locus nullity

Paper: Barroero–Widmer, IMRN 2014, §5, Proposition 5.6.

**The maximal-rank half, in arbitrary `d`.**  `H_image_ne_top_of_exists_minor_of_dmapOn`: a bounded
definable `C¹` map on an open definable `B ⊆ Space d` whose derivative has rank `d` at every point (a
non-zero selected `d × d` minor) has finite `H^d` image.  Mechanism: finitely many dominant-minor
regions (`definable_dominantMinorRegion`, definability of minors — `definable_graphOn_matrix_det`,
`definable_graphOn_scalarMinor`); each is peeled into **definable injective layers** by the landed
non-singular finite-fibre theorem; Cramér's rule gives an explicit inverse derivative bound
(`row_mul_adjugate_apply`, `norm_clmOfMatrix_mul_inv_le`, `norm_comp_symm_le_of_minor`), so each layer
is a bounded-derivative chart and `H_image_ne_top_of_coordinateSelection_inverse` applies.  No global
injectivity is used — only finiteness of the sheets, as the Joukowski obstruction requires.

**The reduction.**  `SingularVectorImageNullAt S d` is the remaining statement: for a full-index
`d`-cell `B` and a `C¹` definable `G` with bounded image, the image of the **non-regular part**
`B \ regularRegion G B` is `H^d`-null.  Then

* `c1FullCellVectorImageMeasureFiniteAt_of_singularNull`, `..._any` — the full-cell vector-image
  finiteness (the single input of `Section5/GeneralDimAssembly.lean`), by splitting `B` into the
  regular region and its complement;
* **`proposition_5_6_of_singularNull_all`** — `(∀ d, SingularVectorImageNullAt S d)` implies
  Proposition 5.6, verbatim, for every bounded definable `A` of dimension `d` and all `d ≤ j ≤ n`.

So Proposition 5.6 now rests on exactly one statement: the rank-drop nullity. Everything else —
rectification, the assembly, the maximal-rank charts, the band/permutation reductions, `d ≤ 2` — is
proved.  (`Extras/Supplements/Section5/SingularInductionGlue.lean` and `Extras/Supplements/Section5/LocalImageMeasure.lean` are the
measure-theoretic passage for that last step.)

Provenance: swarm `smxg5ig3i`, member m3; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.CompleteFinitenessTwo
import CountingOMinimal.Section5.GeneralDimAssembly

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

open MCellGeneral DefinableFDeriv

noncomputable section

/-- Cramer's rule for a row-vector times the adjugate. -/
lemma row_mul_adjugate_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (j : Fin d) :
    (∑ i, b i * A.adjugate i j) = (A.updateRow j b).det := by
  classical
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec A.transpose b) j
  rw [Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose] at h
  rw [h]
  simp only [Matrix.mulVec, dotProduct, ← Matrix.adjugate_transpose,
    Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

end
end CountingOMinimal.MaximalRank

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

noncomputable section

/-- Cramer's rule for a row-vector times the matrix inverse. -/
lemma row_mul_inv_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (j : Fin d) :
    (∑ i, b i * A⁻¹ i j) = A.det⁻¹ * (A.updateRow j b).det := by
  classical
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [show (∑ i, b i * (A.det⁻¹ * A.adjugate i j)) =
      A.det⁻¹ * ∑ i, b i * A.adjugate i j by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  rw [row_mul_adjugate_apply]

/-- Dominating the determinant bounds every entry after inversion. -/
lemma abs_row_mul_inv_le_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hδ : A.det ≠ 0) {b : Fin d → ℝ}
    (hminor : ∀ j, |(A.updateRow j b).det| ≤ |A.det|) (j : Fin d) :
    |∑ i, b i * A⁻¹ i j| ≤ 1 := by
  rw [row_mul_inv_apply, ← div_eq_inv_mul, abs_div]
  exact (div_le_one (abs_pos.mpr hδ)).mpr (hminor j)

/-- The continuous linear map of an explicit finite coordinate matrix. -/
def clmOfMatrix {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : Space b →L[ℝ] Space a :=
  LinearMap.toContinuousLinearMap M.mulVecLin

@[simp] lemma clmOfMatrix_apply {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (v : Space b) (i : Fin a) : clmOfMatrix M v i = ∑ j, M i j * v j := rfl

/-- In the supremum norm, entrywise bounds give a bound by the source dimension. -/
lemma norm_clmOfMatrix_mul_inv_le {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hδ : A.det ≠ 0) (B : Matrix (Fin m) (Fin d) ℝ)
    (hminor : ∀ k j, |(A.updateRow j (B k)).det| ≤ |A.det|) :
    ‖clmOfMatrix (B * A⁻¹)‖ ≤ (d : ℝ) := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg d)
  intro v
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg v))]
  intro k
  change |∑ j, (B * A⁻¹) k j * v j| ≤ (d : ℝ) * ‖v‖
  simp only [Matrix.mul_apply]
  calc
    |∑ j, (∑ i, B k i * A⁻¹ i j) * v j| ≤
        ∑ j, |(∑ i, B k i * A⁻¹ i j) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |∑ i, B k i * A⁻¹ i j| * |v j| := by
      apply Finset.sum_congr rfl
      intro j _
      exact abs_mul _ _
    _ ≤ ∑ _j : Fin d, (1 : ℝ) * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul (abs_row_mul_inv_le_one hδ (hminor k) j)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
        (abs_nonneg _) zero_le_one
    _ = (d : ℝ) * ‖v‖ := by simp

end
end CountingOMinimal.MaximalRank

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

noncomputable section

/-- The matrix of a continuous linear map in the standard coordinate bases. -/
def matrixOf {d m : ℕ} (L : Space d →L[ℝ] Space m) : Matrix (Fin m) (Fin d) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin m)) L.toLinearMap

lemma clmOfMatrix_eq_toLin {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    clmOfMatrix M = LinearMap.toContinuousLinearMap
      (Matrix.toLin (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin m)) M) := by
  unfold clmOfMatrix
  rw [← Matrix.toLin'_apply', ← Matrix.toLin_eq_toLin']

@[simp] lemma clmOfMatrix_matrixOf {d m : ℕ} (L : Space d →L[ℝ] Space m) :
    clmOfMatrix (matrixOf L) = L := by
  rw [clmOfMatrix_eq_toLin, matrixOf, Matrix.toLin_toMatrix]
  rfl

lemma matrixOf_comp {d m : ℕ} (F : Space d →L[ℝ] Space m)
    (L : Space d →L[ℝ] Space d) : matrixOf (F ∘L L) = matrixOf F * matrixOf L := by
  exact LinearMap.toMatrix_comp _ _ _ _ _

lemma matrixOf_id (d : ℕ) : matrixOf (ContinuousLinearMap.id ℝ (Space d)) = 1 := by
  exact LinearMap.toMatrix_id _

lemma matrixOf_det {d : ℕ} (L : Space d →L[ℝ] Space d) :
    (matrixOf L).det = L.det := by
  exact LinearMap.det_toMatrix _ _

lemma matrixOf_continuousLinearEquiv_symm {d : ℕ} (E : Space d ≃L[ℝ] Space d) :
    matrixOf (E.symm : Space d →L[ℝ] Space d) = (matrixOf (E : Space d →L[ℝ] Space d))⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← matrixOf_comp]
  have h : (E : Space d →L[ℝ] Space d) ∘L (E.symm : Space d →L[ℝ] Space d) =
      ContinuousLinearMap.id ℝ (Space d) := by
    ext v i
    exact congrFun (E.apply_symm_apply v) i
  rw [h, matrixOf_id]

/-- The Cramer/minor bound for the derivative of a chart after inversion. -/
lemma norm_comp_symm_le_of_minor {d m : ℕ} (F : Space d →L[ℝ] Space m)
    (E : Space d ≃L[ℝ] Space d)
    (hδ : (matrixOf (E : Space d →L[ℝ] Space d)).det ≠ 0)
    (hminor : ∀ k j, |((matrixOf (E : Space d →L[ℝ] Space d)).updateRow j
      (matrixOf F k)).det| ≤ |(matrixOf (E : Space d →L[ℝ] Space d)).det|) :
    ‖F ∘L (E.symm : Space d →L[ℝ] Space d)‖ ≤ (d : ℝ) := by
  rw [← clmOfMatrix_matrixOf (F ∘L (E.symm : Space d →L[ℝ] Space d)),
    matrixOf_comp, matrixOf_continuousLinearEquiv_symm]
  exact norm_clmOfMatrix_mul_inv_le hδ (matrixOf F) hminor

end
end CountingOMinimal.MaximalRank

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

open MCellGeneral DefinableFDeriv

noncomputable section

/-- Selection of `d` output coordinates, with repetitions allowed. -/
def coordinateSelection {d m : ℕ} (G : Space d → Space m) (e : Fin d → Fin m) :
    Space d → Space d := fun p i => G p (e i)

/-- The full matrix of coordinate partial derivatives. -/
def derivativeMatrix {d m : ℕ} (G : Space d → Space m) (p : Space d) :
    Matrix (Fin m) (Fin d) ℝ := fun k j => coordPartial (fun q => G q k) p j

/-- A `d × d` coordinate minor of the derivative. -/
def scalarMinor {d m : ℕ} (G : Space d → Space m) (e : Fin d → Fin m) (p : Space d) : ℝ :=
  ((derivativeMatrix G p).submatrix e id).det

lemma dmapOn_coordMap (S : OMinStructure) {d m : ℕ} (e : Fin d → Fin m) :
    DMapOn S Set.univ (coordMap e) := by
  classical
  apply dmapOn_univ_of_graphOf
  have hH : S.Definable (m + d)
      {p : Space (m + d) | snd (m := m) (n := d) p =
        coordMap e (fst (m := m) (n := d) p)} := by
    have hset : {p : Space (m + d) | snd (m := m) (n := d) p =
          coordMap e (fst (m := m) (n := d) p)} =
        ⋂ i ∈ (Finset.univ : Finset (Fin d)),
          {p : Space (m + d) | p (Fin.natAdd m i) = p (Fin.castAdd d (e i))} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_implies]
      constructor
      · intro hp i
        exact congr_fun hp i
      · intro hp
        funext i
        exact hp i
    rw [hset]
    exact definable_coordEqs S Finset.univ _ _
  convert hH using 1
  ext p
  simp [graphOf, eq_comm]

lemma dmapOn_coordinateSelection (S : OMinStructure) {d m : ℕ}
    {G : Space d → Space m} (hG : S.Definable (d + m) (graphOf G)) (e : Fin d → Fin m) :
    DMapOn S Set.univ (coordinateSelection G e) := by
  have h := definableMap_comp S (dmapOn_univ_of_graphOf hG) (dmapOn_coordMap S e)
    (fun _ _ => Set.mem_univ _)
  exact h

lemma contDiffOn_coordinateSelection {d m : ℕ} {G : Space d → Space m} {B : Set (Space d)}
    (hG : ContDiffOn ℝ 1 G B) (e : Fin d → Fin m) :
    ContDiffOn ℝ 1 (coordinateSelection G e) B := by
  apply contDiffOn_pi.mpr
  intro i
  exact contDiffOn_pi.mp hG (e i)

lemma lipschitzWith_coordMap {d m : ℕ} (e : Fin d → Fin m) :
    LipschitzWith 1 (coordMap e) := by
  apply LipschitzWith.mk_one
  intro p q
  rw [dist_pi_le_iff (by positivity : (0 : ℝ) ≤ dist p q)]
  intro i
  exact dist_le_pi_dist p q (e i)

lemma bounded_coordinateSelection_image {d m : ℕ} {G : Space d → Space m} {C : Set (Space d)}
    (e : Fin d → Fin m) (hbdd : Bornology.IsBounded (G '' C)) :
    Bornology.IsBounded (coordinateSelection G e '' C) := by
  have h := (lipschitzWith_coordMap e).isBounded_image hbdd
  convert h using 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨G p, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

lemma fderiv_coordinateSelection {d m : ℕ} {G : Space d → Space m} (e : Fin d → Fin m)
    {p : Space d} (hG : DifferentiableAt ℝ G p) :
    fderiv ℝ (coordinateSelection G e) p =
      ContinuousLinearMap.pi (fun i => fderiv ℝ (fun q => G q (e i)) p) := by
  exact fderiv_pi (fun i => differentiableAt_pi.mp hG (e i))

lemma matrixOf_fderiv {d m : ℕ} {G : Space d → Space m} {p : Space d}
    (hG : DifferentiableAt ℝ G p) : matrixOf (fderiv ℝ G p) = derivativeMatrix G p := by
  ext k j
  simp only [matrixOf, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    derivativeMatrix, coordPartial, coordDir]
  rw [fderiv_pi (differentiableAt_pi.mp hG)]
  rfl

lemma matrixOf_fderiv_coordinateSelection {d m : ℕ} {G : Space d → Space m}
    (e : Fin d → Fin m) {p : Space d} (hG : DifferentiableAt ℝ G p) :
    matrixOf (fderiv ℝ (coordinateSelection G e) p) =
      (derivativeMatrix G p).submatrix e id := by
  rw [fderiv_coordinateSelection e hG]
  ext i j
  simp only [matrixOf, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    Matrix.submatrix_apply, derivativeMatrix, coordPartial, coordDir, id_eq]
  exact ContinuousLinearMap.pi_apply _ _ _

lemma scalarMinor_eq_fderiv_det {d m : ℕ} {G : Space d → Space m} (e : Fin d → Fin m)
    {p : Space d} (hG : DifferentiableAt ℝ G p) :
    scalarMinor G e p = (fderiv ℝ (coordinateSelection G e) p).det := by
  rw [← matrixOf_det, matrixOf_fderiv_coordinateSelection e hG]
  rfl

lemma continuousOn_scalarMinor {d m : ℕ} {G : Space d → Space m} {B : Set (Space d)}
    (hB : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (e : Fin d → Fin m) :
    ContinuousOn (scalarMinor G e) B := by
  have hP := contDiffOn_coordinateSelection hG e
  have hderiv : ContinuousOn (fderiv ℝ (coordinateSelection G e)) B :=
    hP.continuousOn_fderiv_of_isOpen hB le_rfl
  have hdet : ContinuousOn (fun p => (fderiv ℝ (coordinateSelection G e) p).det) B :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hderiv
  apply hdet.congr
  intro p hp
  have hGat : DifferentiableAt ℝ G p :=
    (hG.contDiffAt (hB.mem_nhds hp)).differentiableAt one_ne_zero
  exact scalarMinor_eq_fderiv_det e hGat

end
end CountingOMinimal.MaximalRank

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

noncomputable section

/-- A nonzero selected minor makes the selected projection an open map. -/
lemma isOpen_image_coordinateSelection {d m : ℕ} {G : Space d → Space m}
    {U : Set (Space d)} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) (e : Fin d → Fin m)
    (hδ : ∀ p ∈ U, scalarMinor G e p ≠ 0) :
    IsOpen (coordinateSelection G e '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨p, hp, rfl⟩
  have hGat : DifferentiableAt ℝ G p :=
    (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hPcont : ContDiffAt ℝ 1 (coordinateSelection G e) p :=
    (contDiffOn_coordinateSelection hG e).contDiffAt (hU.mem_nhds hp)
  let L := fderiv ℝ (coordinateSelection G e) p
  have hL : L.det ≠ 0 := by
    rw [← scalarMinor_eq_fderiv_det e hGat]
    exact hδ p hp
  let E : Space d ≃L[ℝ] Space d := L.toContinuousLinearEquivOfDetNeZero hL
  have hs : HasStrictFDerivAt (coordinateSelection G e) L p := by
    apply hPcont.hasStrictFDerivAt _ one_ne_zero
    exact (hPcont.differentiableAt one_ne_zero).hasFDerivAt
  have hs' : HasStrictFDerivAt (coordinateSelection G e) (E : Space d →L[ℝ] Space d) p := by
    simpa only [E, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using hs
  rw [← hs'.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hU.mem_nhds hp)

/-- Derivative of the selected inverse on an injective open chart. -/
lemma hasFDerivAt_preimageOn_coordinateSelection {d m : ℕ} {G : Space d → Space m}
    {U : Set (Space d)} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) (e : Fin d → Fin m)
    (hF : InjOn (coordinateSelection G e) U) {p : Space d} (hp : p ∈ U)
    (hδ : (fderiv ℝ (coordinateSelection G e) p).det ≠ 0) :
    HasFDerivAt (Function.invFunOn (coordinateSelection G e) U)
      (((fderiv ℝ (coordinateSelection G e) p).toContinuousLinearEquivOfDetNeZero hδ).symm :
        Space d →L[ℝ] Space d) (coordinateSelection G e p) := by
  have hPcont : ContDiffAt ℝ 1 (coordinateSelection G e) p :=
    (contDiffOn_coordinateSelection hG e).contDiffAt (hU.mem_nhds hp)
  let L := fderiv ℝ (coordinateSelection G e) p
  have hL : L.det ≠ 0 := hδ
  let E : Space d ≃L[ℝ] Space d := L.toContinuousLinearEquivOfDetNeZero hL
  have hs : HasStrictFDerivAt (coordinateSelection G e) L p := by
    apply hPcont.hasStrictFDerivAt _ one_ne_zero
    exact (hPcont.differentiableAt one_ne_zero).hasFDerivAt
  have hs' : HasStrictFDerivAt (coordinateSelection G e) (E : Space d →L[ℝ] Space d) p := by
    simpa only [E, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using hs
  apply HasStrictFDerivAt.hasFDerivAt
  apply hs'.to_local_left_inverse
  filter_upwards [hU.mem_nhds hp] with q hq
  exact hF.leftInvOn_invFunOn hq

/-- The inverse selected chart recovers the original vector image. -/
lemma comp_preimageOn_coordinateSelection_image {d m : ℕ} (G : Space d → Space m)
    (e : Fin d → Fin m) (U : Set (Space d)) (hF : InjOn (coordinateSelection G e) U) :
    (G ∘ Function.invFunOn (coordinateSelection G e) U) ''
      (coordinateSelection G e '' U) = G '' U := by
  ext y
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, by rw [Function.comp_apply, hF.leftInvOn_invFunOn hp]⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨coordinateSelection G e p, ⟨p, hp, rfl⟩, ?_⟩
    simp only [Function.comp_apply]
    rw [hF.leftInvOn_invFunOn hp]

/-- Replacing one selected output reindexes the selected minor matrix. -/
lemma updateRow_matrixOf_fderiv {d m : ℕ} {G : Space d → Space m} (e : Fin d → Fin m)
    {p : Space d} (hG : DifferentiableAt ℝ G p) (k : Fin m) (j : Fin d) :
    (matrixOf (fderiv ℝ (coordinateSelection G e) p)).updateRow j
        (matrixOf (fderiv ℝ G p) k) =
      (derivativeMatrix G p).submatrix (Function.update e j k) id := by
  rw [matrixOf_fderiv_coordinateSelection e hG, matrixOf_fderiv hG]
  ext a b
  by_cases ha : a = j
  · subst a
    simp [derivativeMatrix]
  · simp [Matrix.updateRow_ne ha, Function.update_of_ne ha, derivativeMatrix]

end
end CountingOMinimal.MaximalRank

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

noncomputable section

/-- Finite `H^d` on one injective selected chart, from the dominant-minor bound. -/
theorem H_image_ne_top_of_coordinateSelection_inverse {d m : ℕ} {G : Space d → Space m}
    {U : Set (Space d)} {e : Fin d → Fin m}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
    (hVbdd : Bornology.IsBounded (coordinateSelection G e '' U))
    (hF : InjOn (coordinateSelection G e) U)
    (hδ : ∀ p ∈ U, scalarMinor G e p ≠ 0)
    (hminor : ∀ p ∈ U, ∀ e' : Fin d → Fin m,
      |scalarMinor G e' p| ≤ |scalarMinor G e p|) :
    H m d (G '' U) ≠ ⊤ := by
  let P : Space d → Space d := coordinateSelection G e
  let g : Space d → Space d := Function.invFunOn P U
  have hVopen : IsOpen (P '' U) := isOpen_image_coordinateSelection hU hG e hδ
  have hGat (p : Space d) (hp : p ∈ U) : DifferentiableAt ℝ G p :=
    (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hdet (p : Space d) (hp : p ∈ U) : (fderiv ℝ P p).det ≠ 0 := by
    change (fderiv ℝ (coordinateSelection G e) p).det ≠ 0
    rw [← scalarMinor_eq_fderiv_det e (hGat p hp)]
    exact hδ p hp
  have hder (p : Space d) (hp : p ∈ U) : HasFDerivAt g
      (((fderiv ℝ P p).toContinuousLinearEquivOfDetNeZero (hdet p hp)).symm :
        Space d →L[ℝ] Space d) (P p) := by
    exact hasFDerivAt_preimageOn_coordinateSelection hU hG e hF hp (hdet p hp)
  have hcomp (p : Space d) (hp : p ∈ U) : HasFDerivAt (G ∘ g)
      (fderiv ℝ G (g (P p)) ∘L
        (((fderiv ℝ P p).toContinuousLinearEquivOfDetNeZero (hdet p hp)).symm :
          Space d →L[ℝ] Space d)) (P p) := by
    have hg : g (P p) = p := hF.leftInvOn_invFunOn hp
    have hout : HasFDerivAt G (fderiv ℝ G (g (P p))) (g (P p)) := by
      rw [hg]
      exact (hGat p hp).hasFDerivAt
    exact hout.comp (P p) (hder p hp)
  have hnorm (p : Space d) (hp : p ∈ U) :
      ‖fderiv ℝ G p ∘L
        (((fderiv ℝ P p).toContinuousLinearEquivOfDetNeZero (hdet p hp)).symm :
          Space d →L[ℝ] Space d)‖ ≤ (d : ℝ) := by
    apply norm_comp_symm_le_of_minor
    · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, matrixOf_det]
      exact hdet p hp
    · intro k j
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      change |((matrixOf (fderiv ℝ (coordinateSelection G e) p)).updateRow j
        (matrixOf (fderiv ℝ G p) k)).det| ≤ |(matrixOf (fderiv ℝ P p)).det|
      rw [updateRow_matrixOf_fderiv e (hGat p hp) k j, matrixOf_det]
      change |scalarMinor G (Function.update e j k) p| ≤
        |(fderiv ℝ (coordinateSelection G e) p).det|
      rw [← scalarMinor_eq_fderiv_det e (hGat p hp)]
      exact hminor p hp (Function.update e j k)
  rw [← comp_preimageOn_coordinateSelection_image G e U hF]
  apply H_image_ne_top_of_bounded_fderivWithin (K := (d : NNReal))
    hVopen.measurableSet hVbdd
  · rintro q ⟨p, hp, rfl⟩
    exact (hcomp p hp).differentiableAt.differentiableWithinAt
  · rintro q ⟨p, hp, rfl⟩
    have hd := hcomp p hp
    rw [hd.differentiableAt.fderivWithin (hVopen.uniqueDiffWithinAt ⟨p, hp, rfl⟩), hd.fderiv]
    have hg : g (P p) = p := hF.leftInvOn_invFunOn hp
    rw [hg]
    rw [← NNReal.coe_le_coe]
    push_cast
    exact hnorm p hp

end
end CountingOMinimal.MaximalRank

#print axioms CountingOMinimal.MaximalRank.row_mul_adjugate_apply
#print axioms CountingOMinimal.MaximalRank.norm_clmOfMatrix_mul_inv_le
#print axioms CountingOMinimal.MaximalRank.norm_comp_symm_le_of_minor
#print axioms CountingOMinimal.MaximalRank.H_image_ne_top_of_coordinateSelection_inverse

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

open MCellGeneral DefinableFDeriv

noncomputable section

/-- Finite products of definable scalar functions have definable graphs. -/
lemma definable_graphOn_finset_prod {S : OMinStructure} {n : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → Space n → ℝ)
    (hg : ∀ i ∈ s, S.Definable (n + 1) (graphOn (g i))) :
    S.Definable (n + 1) (graphOn (fun x => ∏ i ∈ s, g i x)) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa using (definable_graphOn_const (S := S) (m := n) (1 : ℝ))
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact ImmersionFiniteness.definable_graphOn_mul'
        (hg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

/-- A determinant whose entries have definable graphs has a definable graph. -/
lemma definable_graphOn_matrix_det {S : OMinStructure} {n d : ℕ}
    (M : Fin d → Fin d → Space n → ℝ)
    (hM : ∀ i j, S.Definable (n + 1) (graphOn (M i j))) :
    S.Definable (n + 1) (graphOn (fun x => (Matrix.of fun i j => M i j x).det)) := by
  classical
  simp only [Matrix.det_apply']
  apply definable_graphOn_finset_sum
  intro σ _
  apply definable_graphOn_const_mul
  apply definable_graphOn_finset_prod
  intro i _
  exact hM _ _

/-- Every coordinate minor has a definable graph. -/
lemma definable_graphOn_scalarMinor (S : OMinStructure) {d m : ℕ}
    {G : Space d → Space m} (hG : S.Definable (d + m) (graphOf G)) (e : Fin d → Fin m) :
    S.Definable (d + 1) (graphOn (scalarMinor G e)) := by
  unfold scalarMinor derivativeMatrix
  apply definable_graphOn_matrix_det
  intro i j
  simpa only [fderivCoord_eq_coordPartial, id_eq] using
    definable_fderivCoord_apply_graph S (definable_graphOn_coordinate S hG (e i)) j

end
end CountingOMinimal.MaximalRank

#print axioms CountingOMinimal.MaximalRank.definable_graphOn_matrix_det
#print axioms CountingOMinimal.MaximalRank.definable_graphOn_scalarMinor

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

noncomputable section

/-- The open subset on which one coordinate minor is nonsingular. -/
def nonsingularRegion {d m : ℕ} (G : Space d → Space m) (B : Set (Space d))
    (e : Fin d → Fin m) : Set (Space d) := B ∩ {p | 0 < scalarMinor G e p ^ 2}

lemma mem_nonsingularRegion {d m : ℕ} {G : Space d → Space m} {B : Set (Space d)}
    {e : Fin d → Fin m} {p : Space d} :
    p ∈ nonsingularRegion G B e ↔ p ∈ B ∧ scalarMinor G e p ≠ 0 := by
  simp only [nonsingularRegion, Set.mem_inter_iff, Set.mem_ofPred_eq, sq_pos_iff]

lemma isOpen_nonsingularRegion {d m : ℕ} {G : Space d → Space m} {B : Set (Space d)}
    (hB : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (e : Fin d → Fin m) :
    IsOpen (nonsingularRegion G B e) := by
  exact MCellGeneral.isOpen_inter_const_lt hB ((continuousOn_scalarMinor hB hG e).pow 2) 0

/-- A patch on which one nonzero minor majorizes every minor. -/
def dominantMinorRegion {d m : ℕ} (G : Space d → Space m) (B : Set (Space d))
    (e : Fin d → Fin m) : Set (Space d) :=
  nonsingularRegion G B e ∩
    {p | ∀ e' : Fin d → Fin m, scalarMinor G e' p ^ 2 ≤ scalarMinor G e p ^ 2}

lemma mem_dominantMinorRegion {d m : ℕ} {G : Space d → Space m} {B : Set (Space d)}
    {e : Fin d → Fin m} {p : Space d} :
    p ∈ dominantMinorRegion G B e ↔
      p ∈ B ∧ scalarMinor G e p ≠ 0 ∧
        ∀ e' : Fin d → Fin m, |scalarMinor G e' p| ≤ |scalarMinor G e p| := by
  change ((p ∈ B ∧ 0 < scalarMinor G e p ^ 2) ∧
      ∀ e' : Fin d → Fin m, scalarMinor G e' p ^ 2 ≤ scalarMinor G e p ^ 2) ↔ _
  rw [sq_pos_iff]
  constructor
  · rintro ⟨⟨hpB, hne⟩, hmax⟩
    exact ⟨hpB, hne, fun e' => sq_le_sq.mp (hmax e')⟩
  · rintro ⟨hpB, hne, hmax⟩
    exact ⟨⟨hpB, hne⟩, fun e' => sq_le_sq.mpr (hmax e')⟩

lemma subset_nonsingular_of_dominant {d m : ℕ} {G : Space d → Space m} {B : Set (Space d)}
    (e : Fin d → Fin m) : dominantMinorRegion G B e ⊆ nonsingularRegion G B e :=
  Set.inter_subset_left

lemma exists_mem_dominantMinorRegion {d m : ℕ} {G : Space d → Space m} {B : Set (Space d)}
    {p : Space d} (hp : p ∈ B) (hrank : ∃ e : Fin d → Fin m, scalarMinor G e p ≠ 0) :
    ∃ e : Fin d → Fin m, p ∈ dominantMinorRegion G B e := by
  classical
  obtain ⟨e₀, he₀⟩ := hrank
  have huniv : (Finset.univ : Finset (Fin d → Fin m)).Nonempty :=
    ⟨e₀, Finset.mem_univ _⟩
  obtain ⟨e, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun e : Fin d → Fin m => scalarMinor G e p ^ 2) huniv
  have hmax' (e' : Fin d → Fin m) : scalarMinor G e' p ^ 2 ≤ scalarMinor G e p ^ 2 :=
    hmax e' (Finset.mem_univ _)
  have hpos : 0 < scalarMinor G e p ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero he₀) (hmax' e₀)
  exact ⟨e, mem_dominantMinorRegion.mpr
    ⟨hp, sq_pos_iff.mp hpos, fun e' => sq_le_sq.mp (hmax' e')⟩⟩

lemma definable_nonsingularRegion (S : OMinStructure) {d m : ℕ}
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hG : S.Definable (d + m) (graphOf G)) (e : Fin d → Fin m) :
    S.Definable d (nonsingularRegion G B e) := by
  apply lemma_3_1_i_proof S hB
  apply PlanarGraphAssembly.definable_zero_lt_of_graphOn
  have hsq := ImmersionFiniteness.definable_graphOn_mul'
    (definable_graphOn_scalarMinor S hG e) (definable_graphOn_scalarMinor S hG e)
  simpa only [pow_two] using hsq

lemma definable_dominantMinorRegion (S : OMinStructure) {d m : ℕ}
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hG : S.Definable (d + m) (graphOf G)) (e : Fin d → Fin m) :
    S.Definable d (dominantMinorRegion G B e) := by
  classical
  have hsq (e' : Fin d → Fin m) :
      S.Definable (d + 1) (graphOn (fun p => scalarMinor G e' p ^ 2)) := by
    simpa only [pow_two] using ImmersionFiniteness.definable_graphOn_mul'
      (definable_graphOn_scalarMinor S hG e') (definable_graphOn_scalarMinor S hG e')
  have hnonreg : S.Definable d (nonsingularRegion G B e) :=
    definable_nonsingularRegion S hB hG e
  apply lemma_3_1_i_proof S hnonreg
  rw [show {p | ∀ e' : Fin d → Fin m, scalarMinor G e' p ^ 2 ≤ scalarMinor G e p ^ 2} =
    ⋂ e', {p | scalarMinor G e' p ^ 2 ≤ scalarMinor G e p ^ 2} from by
      ext p
      change (∀ e', scalarMinor G e' p ^ 2 ≤ scalarMinor G e p ^ 2) ↔ _
      constructor
      · intro h
        exact Set.mem_iInter.mpr h
      · intro h e'
        exact Set.mem_iInter.mp h e']
  apply definable_setOf_forall S
  intro e'
  have hdiff : S.Definable (d + 1) (graphOn (fun p =>
      scalarMinor G e p ^ 2 - scalarMinor G e' p ^ 2)) :=
    ImmersionFiniteness.definable_graphOn_sub' (hsq e) (hsq e')
  have hneg := S.definable_compl d (PlanarGraphAssembly.definable_lt_zero_of_graphOn hdiff)
  convert hneg using 1
  ext p
  change scalarMinor G e' p ^ 2 ≤ scalarMinor G e p ^ 2 ↔
    ¬(scalarMinor G e p ^ 2 - scalarMinor G e' p ^ 2 < 0)
  constructor <;> intro h
  · linarith
  · have h' : 0 ≤ scalarMinor G e p ^ 2 - scalarMinor G e' p ^ 2 := not_lt.mp h
    linarith

end
end CountingOMinimal.MaximalRank

#print axioms CountingOMinimal.MaximalRank.definable_dominantMinorRegion

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

noncomputable section

/-- Finite definable peeling of a dominant-minor patch into selected-injective layers. -/
lemma exists_layers_dominantMinorRegion (S : OMinStructure) {d m : ℕ} (hd : 0 < d)
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hGdef : S.Definable (d + m) (graphOf G)) (hBopen : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (e : Fin d → Fin m) :
    ∃ (N : ℕ) (L : Fin N → Set (Space d)),
      (∀ i, S.Definable d (L i)) ∧
      (∀ i, L i ⊆ dominantMinorRegion G B e) ∧
      (∀ i, InjOn (coordinateSelection G e) (L i)) ∧
      dominantMinorRegion G B e ⊆ ⋃ i, L i := by
  apply CoveringInduction.exists_definable_injective_layers_of_det_ne_zero S hd
    (definable_dominantMinorRegion S hB hGdef e)
    (dmapOn_coordinateSelection S hGdef e) (subset_nonsingular_of_dominant e)
    (isOpen_nonsingularRegion hBopen hG e)
  · exact (contDiffOn_coordinateSelection hG e).mono Set.inter_subset_left
  · intro p hp
    have hpB : p ∈ B := hp.1
    have hGat : DifferentiableAt ℝ G p :=
      (hG.contDiffAt (hBopen.mem_nhds hpB)).differentiableAt one_ne_zero
    rw [← scalarMinor_eq_fderiv_det e hGat]
    exact (mem_nonsingularRegion.mp hp).2

/-- One open cell inside an injective layer of a dominant-minor patch. -/
lemma H_image_open_subset_dominant_of_injOn {d m : ℕ} {G : Space d → Space m}
    {B C L : Set (Space d)} {e : Fin d → Fin m} (hCopen : IsOpen C)
    (hG : ContDiffOn ℝ 1 G B) (hbdd : Bornology.IsBounded (G '' B))
    (hCL : C ⊆ L) (hLR : L ⊆ dominantMinorRegion G B e)
    (hinj : InjOn (coordinateSelection G e) L) :
    H m d (G '' C) ≠ ⊤ := by
  have hCB : C ⊆ B := fun p hp => (mem_dominantMinorRegion.mp (hLR (hCL hp))).1
  apply H_image_ne_top_of_coordinateSelection_inverse hCopen (hG.mono hCB)
    (bounded_coordinateSelection_image e (hbdd.subset (Set.image_mono hCB))) (hinj.mono hCL)
  · intro p hp
    exact (mem_dominantMinorRegion.mp (hLR (hCL hp))).2.1
  · intro p hp e'
    exact (mem_dominantMinorRegion.mp (hLR (hCL hp))).2.2 e'

/-- A definable injective layer of a dominant-minor patch has finite image. -/
lemma H_image_injective_layer_dominant_ne_top (S : OMinStructure) {d m : ℕ} (hd : 0 < d)
    {G : Space d → Space m} {B L : Set (Space d)} {e : Fin d → Fin m}
    (hL : S.Definable d L) (hLR : L ⊆ dominantMinorRegion G B e)
    (hinj : InjOn (coordinateSelection G e) L)
    (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (d + m) (graphOf G))
    (hbdd : Bornology.IsBounded (G '' B)) :
    H m d (G '' L) ≠ ⊤ := by
  classical
  obtain ⟨D, hDcell, -, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) d hd L hL
  let E : Finset (Set (Space d)) := D.filter (fun C => C ⊆ L)
  have hfin : H m d (⋃ C ∈ (E : Set (Set (Space d))), G '' C) ≠ ⊤ := by
    apply measure_biUnion_ne_top E.finite_toSet
    intro C hCE
    have hdata : C ∈ D ∧ C ⊆ L := Finset.mem_filter.mp hCE
    obtain ⟨k, hC⟩ := hDcell C hdata.1
    by_cases hk : k = d
    · subst k
      exact H_image_open_subset_dominant_of_injOn
        (hC.isOpen_of_index_eq rfl) hG hbdd hdata.2 hLR hinj
    · have hlt : k < d := lt_of_le_of_ne hC.index_le hk
      have hrect := ImmersionFiniteness.isJRectifiableModuloNull_definable_image_cell_noContinuity
        S k (fun l hl _ => BandStep.c1RefinedBase_pos_all_proved S l hl) hC G hGdef
      rw [hrect.higher_measure_eq_zero hlt]
      simp
  apply ne_top_of_le_ne_top hfin (measure_mono ?_)
  rintro q ⟨p, hpL, rfl⟩
  obtain ⟨C, hCD, hpC⟩ := hDcover p
  have hCL : C ⊆ L := by
    rcases hDadapted C hCD with hCL | hdisj
    · exact hCL
    · exact False.elim (Set.disjoint_left.mp hdisj hpC hpL)
  simp only [Set.mem_iUnion]
  exact ⟨C, Finset.mem_filter.mpr ⟨hCD, hCL⟩, p, hpC, rfl⟩

end
end CountingOMinimal.MaximalRank

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

noncomputable section

/-- Every dominant-minor patch has finite image. -/
lemma H_image_dominantMinorRegion_ne_top (S : OMinStructure) {d m : ℕ} (hd : 0 < d)
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (d + m) (graphOf G))
    (hbdd : Bornology.IsBounded (G '' B)) (e : Fin d → Fin m) :
    H m d (G '' dominantMinorRegion G B e) ≠ ⊤ := by
  classical
  obtain ⟨N, L, hLdef, hLR, hinj, hcover⟩ :=
    exists_layers_dominantMinorRegion S hd hB hGdef hBopen hG e
  have hfin : H m d (⋃ i, G '' L i) ≠ ⊤ := by
    have h := measure_biUnion_ne_top
      (s := (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)))
      (f := fun i => G '' L i) (Finset.univ.finite_toSet)
      (fun i _ => H_image_injective_layer_dominant_ne_top S hd (hLdef i) (hLR i) (hinj i)
        hG hGdef hbdd)
    simpa using h
  apply ne_top_of_le_ne_top hfin (measure_mono ?_)
  rintro q ⟨p, hp, rfl⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hp)
  exact Set.mem_iUnion.mpr ⟨i, p, hi, rfl⟩

/-- Bounded definable C¹ maps of everywhere maximal coordinate rank have finite `H^d`. -/
theorem H_image_ne_top_of_exists_minor (S : OMinStructure) {d m : ℕ} (hd : 0 < d)
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (d + m) (graphOf G))
    (hbdd : Bornology.IsBounded (G '' B))
    (hrank : ∀ p ∈ B, ∃ e : Fin d → Fin m, scalarMinor G e p ≠ 0) :
    H m d (G '' B) ≠ ⊤ := by
  classical
  have hfin : H m d (⋃ e : Fin d → Fin m, G '' dominantMinorRegion G B e) ≠ ⊤ := by
    have h := measure_biUnion_ne_top
      (s := (↑(Finset.univ : Finset (Fin d → Fin m)) : Set (Fin d → Fin m)))
      (f := fun e => G '' dominantMinorRegion G B e)
      (Finset.univ.finite_toSet)
      (fun e _ => H_image_dominantMinorRegion_ne_top S hd hB hBopen hG hGdef hbdd e)
    simpa using h
  apply ne_top_of_le_ne_top hfin (measure_mono ?_)
  rintro q ⟨p, hp, rfl⟩
  obtain ⟨e, hpR⟩ := exists_mem_dominantMinorRegion hp (hrank p hp)
  exact Set.mem_iUnion.mpr ⟨e, p, hpR, rfl⟩

/-- The maximal-coordinate-rank locus. -/
def regularRegion {d m : ℕ} (G : Space d → Space m) (B : Set (Space d)) : Set (Space d) :=
  ⋃ e : Fin d → Fin m, nonsingularRegion G B e

lemma mem_regularRegion {d m : ℕ} {G : Space d → Space m} {B : Set (Space d)} {p : Space d} :
    p ∈ regularRegion G B ↔ p ∈ B ∧ ∃ e : Fin d → Fin m, scalarMinor G e p ≠ 0 := by
  constructor
  · intro hp
    obtain ⟨e, hp⟩ := Set.mem_iUnion.mp hp
    exact ⟨(mem_nonsingularRegion.mp hp).1, e, (mem_nonsingularRegion.mp hp).2⟩
  · rintro ⟨hpB, e, he⟩
    exact Set.mem_iUnion.mpr ⟨e, mem_nonsingularRegion.mpr ⟨hpB, he⟩⟩

lemma regularRegion_subset {d m : ℕ} (G : Space d → Space m) (B : Set (Space d)) :
    regularRegion G B ⊆ B := by
  intro p hp
  exact (mem_regularRegion.mp hp).1

lemma isOpen_regularRegion {d m : ℕ} {G : Space d → Space m} {B : Set (Space d)}
    (hB : IsOpen B) (hG : ContDiffOn ℝ 1 G B) : IsOpen (regularRegion G B) := by
  apply isOpen_iUnion
  intro e
  exact isOpen_nonsingularRegion hB hG e

lemma definable_regularRegion (S : OMinStructure) {d m : ℕ}
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hG : S.Definable (d + m) (graphOf G)) : S.Definable d (regularRegion G B) := by
  classical
  apply definable_iUnion_fintype S
  intro e
  exact definable_nonsingularRegion S hB hG e

/-- Full C¹ finiteness reduced exactly to nullity of the singular image. -/
theorem H_image_ne_top_of_singular_null (S : OMinStructure) {d m : ℕ} (hd : 0 < d)
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (d + m) (graphOf G))
    (hbdd : Bornology.IsBounded (G '' B))
    (hsing : H m d (G '' (B \ regularRegion G B)) = 0) :
    H m d (G '' B) ≠ ⊤ := by
  have hreg : H m d (G '' regularRegion G B) ≠ ⊤ := by
    apply H_image_ne_top_of_exists_minor S hd (definable_regularRegion S hB hGdef)
      (isOpen_regularRegion hBopen hG) (hG.mono (regularRegion_subset G B)) hGdef
      (hbdd.subset (Set.image_mono (regularRegion_subset G B)))
    intro p hp
    exact (mem_regularRegion.mp hp).2
  apply ne_top_of_le_ne_top (measure_union_ne_top hreg (by rw [hsing]; simp)) (measure_mono ?_)
  rintro q ⟨p, hp, rfl⟩
  by_cases hpR : p ∈ regularRegion G B
  · exact Or.inl ⟨p, hpR, rfl⟩
  · exact Or.inr ⟨p, ⟨hp, hpR⟩, rfl⟩

end
end CountingOMinimal.MaximalRank

#print axioms CountingOMinimal.MaximalRank.H_image_injective_layer_dominant_ne_top
#print axioms CountingOMinimal.MaximalRank.H_image_dominantMinorRegion_ne_top
#print axioms CountingOMinimal.MaximalRank.H_image_ne_top_of_exists_minor
#print axioms CountingOMinimal.MaximalRank.H_image_ne_top_of_singular_null

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

open MCellGeneral DefinableFDeriv

noncomputable section

/-- Zero extension of a map defined on `B`. -/
def zeroExtend {d m : ℕ} (B : Set (Space d)) (G : Space d → Space m) : Space d → Space m :=
  piecewiseMap B G 0

lemma zeroExtend_of_mem {d m : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    {p : Space d} (hp : p ∈ B) : zeroExtend B G p = G p := piecewiseMap_of_mem hp

lemma dmapOn_zeroExtend (S : OMinStructure) {d m : ℕ} {B : Set (Space d)}
    {G : Space d → Space m} (hB : S.Definable d B) (hG : DMapOn S B G) :
    DMapOn S Set.univ (zeroExtend B G) := by
  exact definableMap_piecewise S hG (dmapOn_const S (S.definable_compl d hB) 0)

lemma contDiffOn_zeroExtend {d m : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    (hG : ContDiffOn ℝ 1 G B) : ContDiffOn ℝ 1 (zeroExtend B G) B := by
  exact hG.congr (fun _ hp => zeroExtend_of_mem hp)

lemma zeroExtend_image {d m : ℕ} (B : Set (Space d)) (G : Space d → Space m) :
    zeroExtend B G '' B = G '' B := by
  apply image_congr
  intro p hp
  exact zeroExtend_of_mem hp

lemma scalarMinor_zeroExtend {d m : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    (hBopen : IsOpen B) {p : Space d} (hp : p ∈ B) (e : Fin d → Fin m) :
    scalarMinor (zeroExtend B G) e p = scalarMinor G e p := by
  have he (k : Fin m) : (fun q => zeroExtend B G q k) =ᶠ[nhds p] (fun q => G q k) := by
    filter_upwards [hBopen.mem_nhds hp] with q hq
    rw [zeroExtend_of_mem hq]
  have hd (k : Fin m) : fderiv ℝ (fun q => zeroExtend B G q k) p =
      fderiv ℝ (fun q => G q k) p := (he k).fderiv_eq
  have hM : derivativeMatrix (zeroExtend B G) p = derivativeMatrix G p := by
    ext k j
    change (fderiv ℝ (fun q => zeroExtend B G q k) p) (coordDir j) =
      (fderiv ℝ (fun q => G q k) p) (coordDir j)
    rw [hd]
  unfold scalarMinor
  rw [hM]

/-- Restricted-map form of the maximal-rank theorem. -/
theorem H_image_ne_top_of_exists_minor_of_dmapOn (S : OMinStructure) {d m : ℕ} (hd : 0 < d)
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (hGdef : DMapOn S B G)
    (hbdd : Bornology.IsBounded (G '' B))
    (hrank : ∀ p ∈ B, ∃ e : Fin d → Fin m, scalarMinor G e p ≠ 0) :
    H m d (G '' B) ≠ ⊤ := by
  rw [← zeroExtend_image B G]
  apply H_image_ne_top_of_exists_minor S hd hB hBopen (contDiffOn_zeroExtend hG)
    (graphOf_of_dmapOn_univ (dmapOn_zeroExtend S hB hGdef))
  · simpa only [zeroExtend_image] using hbdd
  · intro p hp
    obtain ⟨e, he⟩ := hrank p hp
    exact ⟨e, by rwa [scalarMinor_zeroExtend hBopen hp]⟩

lemma regularRegion_zeroExtend {d m : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    (hBopen : IsOpen B) : regularRegion (zeroExtend B G) B = regularRegion G B := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpB, e, he⟩ := mem_regularRegion.mp hp
    rw [scalarMinor_zeroExtend hBopen hpB] at he
    exact mem_regularRegion.mpr ⟨hpB, e, he⟩
  · intro hp
    obtain ⟨hpB, e, he⟩ := mem_regularRegion.mp hp
    exact mem_regularRegion.mpr ⟨hpB, e, by rwa [scalarMinor_zeroExtend hBopen hpB]⟩

/-- Singular-null reduction with only on-base definability. -/
theorem H_image_ne_top_of_singular_null_of_dmapOn (S : OMinStructure) {d m : ℕ} (hd : 0 < d)
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (hGdef : DMapOn S B G)
    (hbdd : Bornology.IsBounded (G '' B))
    (hsing : H m d (G '' (B \ regularRegion G B)) = 0) :
    H m d (G '' B) ≠ ⊤ := by
  rw [← zeroExtend_image B G]
  apply H_image_ne_top_of_singular_null S hd hB hBopen (contDiffOn_zeroExtend hG)
    (graphOf_of_dmapOn_univ (dmapOn_zeroExtend S hB hGdef))
  · simpa only [zeroExtend_image] using hbdd
  · rw [regularRegion_zeroExtend hBopen]
    have himage : zeroExtend B G '' (B \ regularRegion G B) =
        G '' (B \ regularRegion G B) := by
      apply image_congr
      intro p hp
      exact zeroExtend_of_mem hp.1
    rwa [himage]

/-- The remaining singular-locus input at one dimension. -/
def SingularVectorImageNullAt (S : OMinStructure) (d : ℕ) : Prop :=
  ∀ {m : ℕ} {B : Set (Space d)} {G : Space d → Space m}, IsCell S d B d →
    ContDiffOn ℝ 1 G B → DMapOn S B G → Bornology.IsBounded (G '' B) →
      H m d (G '' (B \ regularRegion G B)) = 0

/-- The full-cell C¹ vector-image input follows from singular-locus nullity. -/
theorem c1FullCellVectorImageMeasureFiniteAt_of_singularNull
    (S : OMinStructure) {d : ℕ} (hd : 0 < d) (hsing : SingularVectorImageNullAt S d) :
    C1FullCellVectorImageMeasureFiniteAt S d := by
  intro m B G hB hG hGdef hbdd
  exact H_image_ne_top_of_singular_null_of_dmapOn S hd (IsCell.definable S hB)
    (hB.isOpen_of_index_eq rfl) hG hGdef hbdd (hsing hB hG hGdef hbdd)

end
end CountingOMinimal.MaximalRank

#print axioms CountingOMinimal.MaximalRank.H_image_ne_top_of_exists_minor_of_dmapOn
#print axioms CountingOMinimal.MaximalRank.H_image_ne_top_of_singular_null_of_dmapOn
#print axioms CountingOMinimal.MaximalRank.c1FullCellVectorImageMeasureFiniteAt_of_singularNull

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

noncomputable section

/-- The singular-null reduction in every dimension, including the vacuous zero case. -/
theorem c1FullCellVectorImageMeasureFiniteAt_of_singularNull_any
    (S : OMinStructure) {d : ℕ} (hsing : SingularVectorImageNullAt S d) :
    C1FullCellVectorImageMeasureFiniteAt S d := by
  cases d with
  | zero => exact c1FullCellVectorImageMeasureFiniteAt_zero S
  | succ d => exact c1FullCellVectorImageMeasureFiniteAt_of_singularNull S (Nat.succ_pos _) hsing

end
end CountingOMinimal.MaximalRank

#print axioms CountingOMinimal.MaximalRank.c1FullCellVectorImageMeasureFiniteAt_of_singularNull_any

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

noncomputable section

/-- Full Proposition 5.6, conditionally on the remaining singular-null input. -/
theorem proposition_5_6_of_singularNull_all (S : OMinStructure)
    (hsing : ∀ d, SingularVectorImageNullAt S d)
    {n d : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j := by
  apply proposition_5_6_of_cellMeasureFiniteAt_all S
    (fun r => boundedCellMeasureFiniteAt_of_c1FullCell S
      (c1FullCellVectorImageMeasureFiniteAt_of_singularNull_any S (hsing r)))
    hdef hbdd hdim

end
end CountingOMinimal.MaximalRank

#print axioms CountingOMinimal.MaximalRank.proposition_5_6_of_singularNull_all
