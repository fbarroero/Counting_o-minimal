/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.OriginalGraph
import CountingOMinimal.Section6.Defs

/-!
# The geometric core of (6.3): `H^j` against Lebesgue measure (`H_eq_volume`), invariance of `H^j` under isometries for *arbitrary* sets, non-increase under coordinate projections, and the

bridge from an orthonormal system to an orthogonal endomorphism (`exists_orthogonal_projCoeff`).
`V'_le_orthSupH_of_projection_bound` is (6.3) modulo the cover identity, finiteness and
boundedness of the supremum; the cover identity itself is `firstCoords_twisted_cover` in `Core.lean`.
-/

/-!
Analytic facts used in section 6.  These are proved here instead of invoking
the unproved Lemma 5.1 in the paper.
-/

namespace CountingOMinimal
namespace Section6Geometry

open MeasureTheory Set Function
open scoped ENNReal
noncomputable section

/-- Evaluate `H` after passing to the Euclidean (`L²`) copy of `Space n`.
No measurability hypothesis is needed. -/
theorem H_apply_toLp {n j : ℕ} (s : Set (Space n)) :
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

/-- The top-dimensional Euclidean Hausdorff measure is Lebesgue measure. -/
theorem H_eq_volume (n : ℕ) : H n n = (volume : Measure (Space n)) := by
  rw [H, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact (PiLp.volume_preserving_ofLp (Fin n)).map_eq

/-- `H` is invariant under every Euclidean isometry, also between different
ambient dimensions. -/
theorem H_isometry_image {p q j : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)} (hf : Isometry f)
    (s : Set (Space p)) :
    H q j (WithLp.ofLp '' (f '' (WithLp.toLp 2 '' s))) = H p j s := by
  rw [H_apply_toLp, H_apply_toLp]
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

/-- A `1`-Lipschitz map of a Euclidean space into itself does not increase
Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_image_le_of_lipschitz {n j : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith 1 f) (s : Set (EuclideanSpace ℝ (Fin n))) :
    Measure.euclideanHausdorffMeasure j (f '' s) ≤
      Measure.euclideanHausdorffMeasure j s := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
    Measure.nnreal_smul_coe_apply]
  exact mul_le_mul_of_nonneg_left
    (by simpa using hf.hausdorffMeasure_image_le (d := (j : ℝ)) (by positivity) s)
    zero_le

/-- Restriction to the first `j` coordinates, as a linear map between
Euclidean spaces. -/
def coordRestrE {j n : ℕ} (h : j ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin j) where
  toFun x := WithLp.toLp 2 (fun k => x.ofLp (Fin.castLE h k))
  map_add' x y := rfl
  map_smul' c x := rfl

/-- The first-coordinate restriction is `1`-Lipschitz. -/
theorem lipschitz_coordRestrE {j n : ℕ} (h : j ≤ n) :
    LipschitzWith 1 (coordRestrE h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← LinearMap.map_sub]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum_of_injOn (fun k : Fin j => Fin.castLE h k)
    (s := Finset.univ) (t := Finset.univ)
    (f := fun k : Fin j => ‖((coordRestrE h) (x - y)).ofLp k‖ ^ 2)
    (g := fun i : Fin n => ‖(x - y).ofLp i‖ ^ 2)
  · exact (Fin.castLE_injective h).injOn
  · simp
  · intro k hk
    rfl
  · intro i hi hi'
    positivity

/-- Isometric inclusion of the first `j` coordinate axes. -/
def coordInclE {j n : ℕ} (h : j ≤ n) :
    EuclideanSpace ℝ (Fin j) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb h)

/-- Projection onto the first `j` coordinate axes. -/
def coordProjE {j n : ℕ} (h : j ≤ n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (coordInclE h).toLinearMap.comp (coordRestrE h)

theorem lipschitz_coordProjE {j n : ℕ} (h : j ≤ n) :
    LipschitzWith 1 (coordProjE h) := by
  have hc := (coordInclE h).isometry.lipschitz.comp (lipschitz_coordRestrE h)
  simpa only [one_mul, coordProjE, LinearMap.coe_comp, LinearIsometry.coe_toLinearMap,
    Function.comp_def] using hc

/-- First coordinates on `Space n`. -/
def firstCoords {j n : ℕ} (h : j ≤ n) (x : Space n) : Space j :=
  fun k => x (Fin.castLE h k)

/-- Inclusion of the first `j` coordinate axes on `Space`. -/
def coordIncl {j n : ℕ} (h : j ≤ n) (x : Space j) : Space n :=
  WithLp.ofLp (coordInclE h (WithLp.toLp 2 x))

/-- Coordinate projection on `Space`. -/
def coordProj {j n : ℕ} (h : j ≤ n) (x : Space n) : Space n :=
  coordIncl h (firstCoords h x)

/-- The coordinate inclusion relates `H^j` in the ambient space to `H^j` in
`Space j`. -/
theorem H_coordIncl_image {j n : ℕ} (h : j ≤ n) (s : Set (Space j)) :
    H n j (coordIncl h '' s) = H j j s := by
  have hi := H_isometry_image (j := j) (s := s) (coordInclE h).isometry
  have heq : WithLp.ofLp '' (coordInclE h '' (WithLp.toLp 2 '' s)) =
      coordIncl h '' s := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨coordInclE h (WithLp.toLp 2 x),
        ⟨WithLp.toLp 2 x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  rw [heq] at hi
  exact hi

/-- A coordinate projection does not increase `H`. -/
theorem H_coordProj_image_le {j n : ℕ} (h : j ≤ n) (s : Set (Space n)) :
    H n j (coordProj h '' s) ≤ H n j s := by
  rw [H_apply_toLp, H_apply_toLp]
  have heq : WithLp.toLp 2 '' (coordProj h '' s) =
      coordProjE h '' (WithLp.toLp 2 '' s) := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 z, ⟨z, hz, rfl⟩, by
        apply WithLp.ofLp_injective
        rfl⟩
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨coordProj h z, ⟨z, hz, rfl⟩, ?_⟩
      apply WithLp.ofLp_injective
      rfl
  rw [heq]
  exact euclideanHausdorffMeasure_image_le_of_lipschitz (lipschitz_coordProjE h) _

/-- The paper's projection/volume comparison, expressed directly with the
`OrthonormalSystem` coefficients. -/
theorem volume_projection_le_H {j n : ℕ} (h : j ≤ n)
    (D G : Set (Space n)) (e : Fin j → Space n)
    (hproj : projCoeff e '' D = firstCoords h '' G) :
    volume (projCoeff e '' D) ≤ H n j G := by
  rw [← H_eq_volume, hproj, ← H_coordIncl_image h]
  have hset : coordIncl h '' (firstCoords h '' G) = coordProj h '' G := by
    rw [Set.image_image]
    rfl
  rw [hset]
  exact H_coordProj_image_le h G

/-- Real-valued form of the projection comparison.  Finiteness is essential,
since `ENNReal.toReal ⊤ = 0`. -/
theorem volume_real_projection_le_H {j n : ℕ} (h : j ≤ n)
    (D G : Set (Space n)) (e : Fin j → Space n)
    (hproj : projCoeff e '' D = firstCoords h '' G) (hfin : H n j G ≠ ⊤) :
    volume.real (projCoeff e '' D) ≤ (H n j G).toReal :=
  ENNReal.toReal_mono hfin (volume_projection_le_H h D G e hproj)

/-- The vectors of an `OrthonormalSystem`, viewed in Euclidean space. -/
def systemE {j n : ℕ} (e : Fin j → Space n) : Fin j → EuclideanSpace ℝ (Fin n) :=
  fun k => WithLp.toLp 2 (e k)

theorem orthonormal_systemE {j n : ℕ} {e : Fin j → Space n}
    (he : OrthonormalSystem j n e) : Orthonormal ℝ (systemE e) := by
  rw [orthonormal_iff_ite]
  intro k l
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simpa [dotProduct, systemE, mul_comm] using he k l

/-- Extend a system along the inclusion of the first `j` indices. -/
def extendedSystemE {j n : ℕ} (h : j ≤ n) (e : Fin j → Space n) :
    Fin n → EuclideanSpace ℝ (Fin n) :=
  Function.extend (Fin.castLE h) (systemE e) 0

theorem extendedSystemE_apply {j n : ℕ} (h : j ≤ n) (e : Fin j → Space n)
    (k : Fin j) : extendedSystemE h e (Fin.castLE h k) = systemE e k :=
  (Fin.castLE_injective h).extend_apply (systemE e) 0 k

/-- The fundamental bridge from `projCoeff` to an orthogonal matrix. -/
theorem exists_orthogonal_projCoeff {j n : ℕ} (h : j ≤ n) (e : Fin j → Space n)
    (he : OrthonormalSystem j n e) :
    ∃ φ : End n, φ ∈ orthogonalGroup n ∧
      ∃ f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        (∀ x : Space n, endApply φ x = WithLp.ofLp (f (WithLp.toLp 2 x))) ∧
        (∀ x : Space n, firstCoords h (endApply φ x) = projCoeff e x) := by
  classical
  let s : Set (Fin n) := Set.range (Fin.castLE h)
  have hs : Orthonormal ℝ (s.domRestrict (extendedSystemE h e)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨i', hi'⟩
    rcases hi with ⟨k, rfl⟩
    rcases hi' with ⟨k', rfl⟩
    have hinner := orthonormal_iff_ite.mp (orthonormal_systemE he) k k'
    simpa [Set.domRestrict, extendedSystemE_apply, Subtype.ext_iff,
      Fin.castLE_inj] using hinner
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hbe (k : Fin j) : b (Fin.castLE h k) = systemE e k := by
    rw [hb (Fin.castLE h k) ⟨k, rfl⟩]
    exact extendedSystemE_apply h e k
  let f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr
  let std := EuclideanSpace.basisFun (Fin n) ℝ
  let A : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix std.toBasis std.toBasis f.toLinearEquiv.toLinearMap
  let φ : End n := ofMatrix A
  have hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    exact f.toMatrix_mem_unitaryGroup std std
  have hφ : φ ∈ orthogonalGroup n := by
    change toMatrix φ ∈ Matrix.orthogonalGroup (Fin n) ℝ
    simpa [φ] using hA
  have haction (x : Space n) :
      endApply φ x = WithLp.ofLp (f (WithLp.toLp 2 x)) := by
    have hm := LinearMap.toMatrix_mulVec_repr std.toBasis std.toBasis
      f.toLinearEquiv.toLinearMap (WithLp.toLp 2 x)
    funext k
    have hk := congrFun hm k
    have hx : (std.toBasis.repr (WithLp.toLp 2 x) : Fin n → ℝ) = x := by
      funext i
      simp [std, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr]
    rw [hx] at hk
    simpa [endApply, φ, A, std] using hk
  refine ⟨φ, hφ, f, haction, ?_⟩
  intro x
  funext k
  rw [show firstCoords h (endApply φ x) k = (endApply φ x) (Fin.castLE h k) by rfl]
  rw [haction]
  change (f (WithLp.toLp 2 x)).ofLp (Fin.castLE h k) = projCoeff e x k
  rw [show (f (WithLp.toLp 2 x)).ofLp (Fin.castLE h k) =
    inner ℝ (b (Fin.castLE h k)) (WithLp.toLp 2 x) by
      exact b.repr_apply_apply (WithLp.toLp 2 x) (Fin.castLE h k)]
  rw [hbe]
  simp [systemE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    projCoeff, mul_comm]

/-- An orthogonal matrix represented by a Euclidean linear isometry preserves
`H` on arbitrary subsets. -/
theorem H_endApply_image_of_isometry {n j : ℕ} {φ : End n}
    {f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (haction : ∀ x : Space n, endApply φ x = WithLp.ofLp (f (WithLp.toLp 2 x)))
    (A : Set (Space n)) : H n j (endApply φ '' A) = H n j A := by
  rw [← H_isometry_image f.isometry A]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f (WithLp.toLp 2 x), ⟨WithLp.toLp 2 x, ⟨x, hx, rfl⟩, rfl⟩,
      (haction x).symm⟩
  · rintro ⟨z, ⟨x, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    exact ⟨w, hw, haction w⟩

/-- One orthonormal system is controlled by one orthogonal fibre of `Z'`.
The projection hypothesis is exactly the graph-covering identity in the proof
of Lemma 6.2. -/
theorem exists_orthogonal_fiber_projection_bound {m n j : ℕ}
    (Z' : Set (Space (n * n + m + n))) (T : Space m) (D : Set (Space n))
    (h : j ≤ n) (e : Fin j → Space n) (he : OrthonormalSystem j n e)
    (hcover : ∀ φ : End n, φ ∈ orthogonalGroup n →
      firstCoords h '' (endApply φ '' (fiber Z' (pair φ T))) =
        firstCoords h '' (endApply φ '' D))
    (hfin : ∀ φ : End n, φ ∈ orthogonalGroup n →
      H n j (fiber Z' (pair φ T)) ≠ ⊤) :
    ∃ φ : End n, φ ∈ orthogonalGroup n ∧
      volume.real (projCoeff e '' D) ≤ (H n j (fiber Z' (pair φ T))).toReal := by
  obtain ⟨φ, hφ, f, haction, hfirst⟩ := exists_orthogonal_projCoeff h e he
  refine ⟨φ, hφ, ?_⟩
  have hset : projCoeff e '' D =
      firstCoords h '' (endApply φ '' (fiber Z' (pair φ T))) := by
    calc
      projCoeff e '' D = firstCoords h '' (endApply φ '' D) := by
        rw [Set.image_image]
        exact Set.image_congr (fun x _ => (hfirst x).symm)
      _ = _ := (hcover φ hφ).symm
  have hvol := volume_projection_le_H h D (endApply φ '' (fiber Z' (pair φ T))) e hset
  rw [H_endApply_image_of_isometry haction] at hvol
  exact ENNReal.toReal_mono (hfin φ hφ) hvol

/-- The supremum form of the preceding estimate, yielding the geometric
inequality (6.3). -/
theorem V'_le_orthSupH_of_projection_bound {m n j : ℕ}
    (Z' : Set (Space (n * n + m + n))) (T : Space m) (D : Set (Space n))
    (hj : 1 ≤ j) (h : j ≤ n)
    (hcover : ∀ φ : End n, φ ∈ orthogonalGroup n →
      firstCoords h '' (endApply φ '' (fiber Z' (pair φ T))) =
        firstCoords h '' (endApply φ '' D))
    (hfin : ∀ φ : End n, φ ∈ orthogonalGroup n →
      H n j (fiber Z' (pair φ T)) ≠ ⊤)
    (hbdd : BddAbove {t : ℝ | ∃ φ : End n, φ ∈ orthogonalGroup n ∧
      t = (H n j (fiber Z' (pair φ T))).toReal}) :
    V' n D j ≤ orthSupH Z' j T := by
  rw [V', if_neg (Nat.ne_of_gt hj)]
  let S : Set ℝ := {t : ℝ | ∃ e : Fin j → Space n, OrthonormalSystem j n e ∧
    t = volume.real (projCoeff e '' D)}
  change sSup S ≤ orthSupH Z' j T
  have hpoint : ∀ t ∈ S, t ≤ orthSupH Z' j T := by
    rintro t ⟨e, he, rfl⟩
    obtain ⟨φ, hφ, ht⟩ := exists_orthogonal_fiber_projection_bound Z' T D h e he
      hcover hfin
    exact ht.trans (le_csSup hbdd ⟨φ, hφ, rfl⟩)
  by_cases hS : S.Nonempty
  · exact csSup_le hS hpoint
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    let Q : Set ℝ := {t : ℝ | ∃ φ : End n, φ ∈ orthogonalGroup n ∧
      t = (H n j (fiber Z' (pair φ T))).toReal}
    change 0 ≤ sSup Q
    by_cases hQ : Q.Nonempty
    · obtain ⟨t, φ, hφ, rfl⟩ := hQ
      exact ENNReal.toReal_nonneg.trans (le_csSup hbdd ⟨φ, hφ, rfl⟩)
    · simp [Set.not_nonempty_iff_eq_empty.mp hQ]

end
end Section6Geometry
end CountingOMinimal

#print axioms CountingOMinimal.Section6Geometry.H_eq_volume
#print axioms CountingOMinimal.Section6Geometry.H_isometry_image
#print axioms CountingOMinimal.Section6Geometry.H_coordProj_image_le
#print axioms CountingOMinimal.Section6Geometry.volume_projection_le_H
#print axioms CountingOMinimal.Section6Geometry.volume_real_projection_le_H
#print axioms CountingOMinimal.Section6Geometry.exists_orthogonal_projCoeff
#print axioms CountingOMinimal.Section6Geometry.exists_orthogonal_fiber_projection_bound
#print axioms CountingOMinimal.Section6Geometry.V'_le_orthSupH_of_projection_bound
