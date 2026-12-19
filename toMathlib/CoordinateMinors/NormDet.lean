/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.ExteriorPower

/-!
# Cauchy–Binet for the Euclidean volume factor

The squared norm determinant is the sum of the squares of all maximal
coordinate minors. This bounds the Hausdorff measure of a linear image
by the sum of the volumes of its coordinate projections.
-/

namespace CountingOMinimal

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- The `j × j` minor of a linear map associated with a `j`-element set of
coordinates of the codomain.  The rows use the increasing enumeration of `s`. -/
def linearCoordinateMinor {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (s : Set.powersetCard (Fin n) j) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of fun a b =>
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord
      (Set.powersetCard.ofFinEmbEquiv.symm s b)
      (f (EuclideanSpace.basisFun (Fin j) ℝ a))

/-- Cauchy--Binet, stated for the norm-determinant (the `j`-dimensional
volume factor) of a linear map between Euclidean coordinate spaces. -/
theorem normDet_sq_eq_sum_linearCoordinateMinor_sq {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    f.normDet ^ 2 = ∑ s : Set.powersetCard (Fin n) j,
      (linearCoordinateMinor f s).det ^ 2 := by
  let bj := EuclideanSpace.basisFun (Fin j) ℝ
  let bn := EuclideanSpace.basisFun (Fin n) ℝ
  let w : (⋀[ℝ]^j (EuclideanSpace ℝ (Fin n))) :=
    exteriorPower.ιMulti ℝ j (fun a => f (bj a))
  have hw : w = exteriorPower.map j f (exteriorPower.ιMulti ℝ j bj) := by
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  have hcoord (s : Set.powersetCard (Fin n) j) :
      ⟪(bn.exteriorPower j) s, w⟫ = (linearCoordinateMinor f s).det := by
    rw [← OrthonormalBasis.repr_apply_apply]
    change ((bn.exteriorPower j).repr w).ofLp s = _
    rw [← OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.toBasis_exteriorPower]
    change (bn.toBasis.exteriorPower j).repr w s = _
    rw [exteriorPower.basis_repr_apply]
    rw [show w = exteriorPower.ιMulti ℝ j (fun a => f (bj a)) from rfl,
      exteriorPower.ιMultiDual_apply_ιMulti]
    rfl
  calc
    f.normDet ^ 2 = (Matrix.gram ℝ (fun a => f (bj a))).det := by
      exact_mod_cast f.normDet_sq_eq_det_gram bj
    _ = ⟪w, w⟫ := (exteriorPower.inner_ιMulti_self _).symm
    _ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    _ = ∑ s : Set.powersetCard (Fin n) j, ⟪(bn.exteriorPower j) s, w⟫ ^ 2 :=
      ((bn.exteriorPower j).sum_sq_inner_right w).symm
    _ = ∑ s : Set.powersetCard (Fin n) j, (linearCoordinateMinor f s).det ^ 2 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hcoord]

end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function Module
open scoped BigOperators
noncomputable section

/-- The norm-determinant is at most the sum of the absolute coordinate
minors (the coordinate form of the Cauchy--Binet upper bound). -/
theorem normDet_le_sum_abs_det_linearCoordinateMinor {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    f.normDet ≤ ∑ s : Set.powersetCard (Fin n) j,
      |(linearCoordinateMinor f s).det| := by
  have hs : (∑ s : Set.powersetCard (Fin n) j,
        (linearCoordinateMinor f s).det ^ 2) ≤
      (∑ s : Set.powersetCard (Fin n) j, |(linearCoordinateMinor f s).det|) ^ 2 := by
    simpa only [sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg
        (s := Finset.univ)
        (f := fun s : Set.powersetCard (Fin n) j => |(linearCoordinateMinor f s).det|)
        (fun _ _ => abs_nonneg _))
  have hb : 0 ≤ ∑ s : Set.powersetCard (Fin n) j,
      |(linearCoordinateMinor f s).det| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have heq := normDet_sq_eq_sum_linearCoordinateMinor_sq f
  nlinarith [f.normDet_nonneg]

end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function Module
open scoped BigOperators
noncomputable section

/-- Orthogonal projection onto a `j`-element set of coordinates, with its
increasing enumeration as the codomain coordinates. -/
def orderedCoordProj {j n : ℕ} (s : Set.powersetCard (Fin n) j) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin j) where
  toFun x := WithLp.toLp 2 (fun a => x (Set.powersetCard.ofFinEmbEquiv.symm s a))
  map_add' x y := by ext a; rfl
  map_smul' c x := by ext a; rfl

@[simp] theorem orderedCoordProj_apply {j n : ℕ} (s : Set.powersetCard (Fin n) j)
    (x : EuclideanSpace ℝ (Fin n)) (a : Fin j) :
    orderedCoordProj s x a = x (Set.powersetCard.ofFinEmbEquiv.symm s a) := rfl

/-- The absolute determinant of a coordinate minor is the norm-determinant
of the corresponding coordinate projection composed with the map. -/
theorem normDet_orderedCoordProj_comp {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (s : Set.powersetCard (Fin n) j) :
    (orderedCoordProj s ∘ₗ f).normDet = |(linearCoordinateMinor f s).det| := by
  let bj := EuclideanSpace.basisFun (Fin j) ℝ
  have hmat : (LinearMap.toMatrix bj.toBasis bj.toBasis) (orderedCoordProj s ∘ₗ f) =
      (linearCoordinateMinor f s).transpose := by
    ext a b
    rw [LinearMap.toMatrix_apply]
    change bj.toBasis.repr (orderedCoordProj s (f (bj b))) a = _
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rfl
  rw [(orderedCoordProj s ∘ₗ f).normDet_eq_abs_det,
    ← LinearMap.det_toMatrix bj.toBasis, hmat, Matrix.det_transpose]

end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators
noncomputable section

/-- Coordinate Crofton for the image of an arbitrary set under one linear map.
No measurability or finiteness hypothesis on the source set is needed. -/
theorem euclideanH_linear_image_le_sum_coordProj_volume {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin j))) :
    μHE[j] (f '' B) ≤ ∑ s : Set.powersetCard (Fin n) j,
      volume (orderedCoordProj s '' (f '' B)) := by
  have hproj (s : Set.powersetCard (Fin n) j) :
      volume (orderedCoordProj s '' (f '' B)) =
        ENNReal.ofReal (orderedCoordProj s ∘ₗ f).normDet * volume B := by
    rw [show orderedCoordProj s '' (f '' B) = (orderedCoordProj s ∘ₗ f) '' B by
      ext y; constructor
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩]
    conv_lhs => rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      (V := EuclideanSpace ℝ (Fin j))]
    simpa using (orderedCoordProj s ∘ₗ f).euclideanHausdorffMeasure_image_eq_normDet_mul_volume B
  calc
    μHE[j] (f '' B) = ENNReal.ofReal f.normDet * volume B := by
      simpa using f.euclideanHausdorffMeasure_image_eq_normDet_mul_volume B
    _ ≤ ENNReal.ofReal (∑ s : Set.powersetCard (Fin n) j,
        |(linearCoordinateMinor f s).det|) * volume B := by
      gcongr
      exact normDet_le_sum_abs_det_linearCoordinateMinor f
    _ = (∑ s : Set.powersetCard (Fin n) j,
        ENNReal.ofReal |(linearCoordinateMinor f s).det|) * volume B := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun _ _ => abs_nonneg _
    _ = ∑ s : Set.powersetCard (Fin n) j,
        ENNReal.ofReal (orderedCoordProj s ∘ₗ f).normDet * volume B := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [normDet_orderedCoordProj_comp]
    _ = ∑ s : Set.powersetCard (Fin n) j,
        volume (orderedCoordProj s '' (f '' B)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hproj]

end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators
noncomputable section

/-- The increasing enumeration of a combination as an equivalence onto its
underlying subtype. -/
def orderedCoordEquiv {j n : ℕ} (s : Set.powersetCard (Fin n) j) :
    Fin j ≃ (s : Finset (Fin n)) := by
  let F : Fin j → (s : Finset (Fin n)) := fun a =>
    ⟨Set.powersetCard.ofFinEmbEquiv.symm s a, by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      exact Finset.orderEmbOfFin_mem (s : Finset (Fin n)) s.prop a⟩
  apply Equiv.ofBijective F
  constructor
  · intro a b hab
    apply Set.powersetCard.ofFinEmbEquiv.symm s |>.injective
    exact congrArg Subtype.val hab
  · intro i
    have hi : (i : Fin n) ∈ ((s : Finset (Fin n)) : Set (Fin n)) := i.property
    rw [← Finset.range_orderEmbOfFin (s : Finset (Fin n))
      (show (s : Finset (Fin n)).card = j from s.prop)] at hi
    obtain ⟨a, ha⟩ := hi
    refine ⟨a, Subtype.ext ?_⟩
    exact ha

@[simp] theorem orderedCoordEquiv_apply_val {j n : ℕ} (s : Set.powersetCard (Fin n) j)
    (a : Fin j) : ((orderedCoordEquiv s a : (s : Finset (Fin n))) : Fin n) =
      Set.powersetCard.ofFinEmbEquiv.symm s a := by
  rfl

/-- Transfer an ordered coordinate projection to the subtype-indexed
restriction used by Davenport's `V`. -/
theorem restrict_ofLp_eq_reindex_orderedCoordProj {j n : ℕ}
    (s : Set.powersetCard (Fin n) j) (x : EuclideanSpace ℝ (Fin n)) :
    (s : Finset (Fin n)).restrict (WithLp.ofLp x) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (orderedCoordEquiv s))
        (orderedCoordProj s x) := by
  funext i
  obtain ⟨a, rfl⟩ := (orderedCoordEquiv s).surjective i
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
    orderedCoordProj, Finset.restrict]

end
end CountingOMinimal
