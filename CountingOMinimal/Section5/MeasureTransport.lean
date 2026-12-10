/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Hausdorff-measure transport under coordinate permutations and reflections

Paper context: §5, Proposition 5.6, and the `d = 2` finiteness plan (`docs/plan.md` §5w).  The
inverse-chart argument for `H²`-finiteness works only where a *ratio* of the two partials is
controlled (`|f_y| ≤ 2|f_x|` or symmetrically), so the argument must be able to move between a piece
and the same piece with its coordinates swapped or reflected.  This file supplies that transport,
exactly (not up to constants):

* `permSpaceLinear`, `permSpaceIsometry` — the linear isometry of `Space n` induced by a permutation
  of the coordinates, and `H_permSpaceLinear_image`, `H_permSpaceLinear_preimage`,
  `H_permSpaceLinear_image_ne_top_iff` — the transported Hausdorff measure is *equal*, so finiteness
  and nullity transfer both ways;
* `H_surfaceParam_swap` — swapping the plane's two coordinates and the first two coordinates of the
  graph space carries `surfaceParam f '' B` exactly to `surfaceParam (swappedFun f) '' B`, hence an
  exact equality of `H²` (`H_surfaceParam_swap_ne_top_iff`);
* the calculus for the swapped function: `contDiffOn_swappedFun`, `hasFDerivAt_swappedFun`,
  `fderiv_swappedFun_apply_e0/e1` (the partials `Dx` and `Dy` are exchanged exactly) and
  `swappedFun_image`;
* `reflectSpaceLinear`, `H_reflectSpaceLinear_image`/`_preimage`/`_image_ne_top_iff` and
  `H_surfaceParam_reflectX` — the same for single-coordinate reflections (needed because a partial
  may be negative where the argument wants it positive).

Not proved here: the finite suitable-cell cover, `BoundedGraphCellTwoExactMeasureFinite`, and hence
Proposition 5.6 at `d = 2`.

Provenance: swarm `smxena9sl`, member m2; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.FinitenessTwo

namespace CountingOMinimal

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- The repository's permutation map `permSpace e x i = x (e i)` as an
isometry of the supremum-normed space. -/
def permSpaceIsometry {n : ℕ} (e : Fin n ≃ Fin n) : Space n ≃ᵢ Space n :=
  IsometryEquiv.piCongrLeft (Y := fun _ : Fin n => ℝ) e.symm

@[simp] lemma permSpaceIsometry_apply {n : ℕ} (e : Fin n ≃ Fin n)
    (x : Space n) : permSpaceIsometry e x = permSpace e x := by
  ext i
  simp [permSpaceIsometry, permSpace]

/-- A permutation of coordinates as a linear isometry of the Euclidean space,
with the same orientation as `permSpace`. -/
def permEuclidean {n : ℕ} (e : Fin n ≃ Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm

/-- A permutation of coordinates as a linear isometry of the original space. -/
def permSpaceLinear {n : ℕ} (e : Fin n ≃ Fin n) : Space n ≃ₗᵢ[ℝ] Space n where
  toLinearEquiv :=
    { toFun := permSpace e
      invFun := permSpace e.symm
      map_add' := by intros; funext i; rfl
      map_smul' := by intros; funext i; rfl
      left_inv := by intro x; funext i; simp [permSpace]
      right_inv := by intro x; funext i; simp [permSpace] }
  norm_map' x := by
    have hzero : permSpaceIsometry e 0 = 0 := by
      ext i
      simp [permSpaceIsometry, permSpace]
    calc
      ‖permSpace e x‖ = dist (permSpaceIsometry e x) (permSpaceIsometry e 0) := by
        rw [permSpaceIsometry_apply, hzero, dist_zero_right]
      _ = dist x 0 := (permSpaceIsometry e).isometry.dist_eq x 0
      _ = ‖x‖ := dist_zero_right x

@[simp] lemma permSpaceLinear_apply {n : ℕ} (e : Fin n ≃ Fin n)
    (x : Space n) (i : Fin n) : permSpaceLinear e x i = x (e i) := by
  rfl

@[simp] lemma permSpaceLinear_symm_apply {n : ℕ} (e : Fin n ≃ Fin n)
    (x : Space n) (i : Fin n) : (permSpaceLinear e).symm x i = x (e.symm i) := by
  rfl

/-- Coordinate permutations preserve every Section-5 Hausdorff measure exactly. -/
theorem H_permSpaceLinear_image {n j : ℕ} (e : Fin n ≃ Fin n) (A : Set (Space n)) :
    H n j (permSpaceLinear e '' A) = H n j A := by
  rw [H_apply, H_apply]
  have himage : (WithLp.toLp 2 '' (permSpaceLinear e '' A) :
      Set (EuclideanSpace ℝ (Fin n))) =
      permEuclidean e '' (WithLp.toLp 2 '' A) := by
    rw [image_image, image_image]
    congr 1
  rw [himage]
  exact (permEuclidean e).isometry.euclideanHausdorffMeasure_image _

/-- Coordinate permutations also preserve the measure of preimages. -/
theorem H_permSpaceLinear_preimage {n j : ℕ} (e : Fin n ≃ Fin n) (A : Set (Space n)) :
    H n j ((permSpaceLinear e) ⁻¹' A) = H n j A := by
  calc
    H n j ((permSpaceLinear e) ⁻¹' A) =
        H n j (permSpaceLinear e '' ((permSpaceLinear e) ⁻¹' A)) :=
      (H_permSpaceLinear_image e _).symm
    _ = H n j A := by rw [(permSpaceLinear e).surjective.image_preimage]

@[simp] theorem H_permSpaceLinear_image_eq_zero_iff {n j : ℕ}
    (e : Fin n ≃ Fin n) (A : Set (Space n)) :
    H n j (permSpaceLinear e '' A) = 0 ↔ H n j A = 0 := by
  rw [H_permSpaceLinear_image]

@[simp] theorem H_permSpaceLinear_image_ne_top_iff {n j : ℕ}
    (e : Fin n ≃ Fin n) (A : Set (Space n)) :
    H n j (permSpaceLinear e '' A) ≠ ⊤ ↔ H n j A ≠ ⊤ := by
  rw [H_permSpaceLinear_image]

#print axioms CountingOMinimal.H_permSpaceLinear_image
#print axioms CountingOMinimal.H_permSpaceLinear_preimage
#print axioms CountingOMinimal.H_permSpaceLinear_image_ne_top_iff

end
end CountingOMinimal

namespace CountingOMinimal.FinitenessTwo

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Swap the two planar coordinates. -/
def swapPlane : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

/-- Swap the first two coordinates of a point in `Space 3`, leaving height fixed. -/
def swapSpace3 : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

@[simp] lemma permSpaceLinear_swapPlane_apply (p : Plane) :
    permSpaceLinear swapPlane p = ![p 1, p 0] := by
  funext i
  fin_cases i <;> simp [permSpaceLinear_apply, swapPlane]

@[simp] lemma permSpaceLinear_swapPlane_invol (p : Plane) :
    permSpaceLinear swapPlane (permSpaceLinear swapPlane p) = p := by
  funext i
  fin_cases i <;> simp [swapPlane, Equiv.swap_apply_def]

/-- The scalar function on the swapped base. -/
def swappedFun (f : Plane → ℝ) (p : Plane) : ℝ := f (permSpaceLinear swapPlane p)

/-- Swapping base coordinates transports the surface parametrization to the
surface parametrization of `swappedFun`. -/
lemma permSpaceLinear_swap_surfaceParam (f : Plane → ℝ) (p : Plane) :
    permSpaceLinear swapSpace3 (surfaceParam f (permSpaceLinear swapPlane p)) =
      surfaceParam (swappedFun f) p := by
  funext i
  fin_cases i <;> simp [surfaceParam, swappedFun, permSpaceLinear_apply,
    swapPlane, swapSpace3, Equiv.swap_apply_def]

/-- Image form of the swapped surface-parametrization identity. -/
theorem permSpaceLinear_swap_surfaceParam_image (f : Plane → ℝ) (B : Set Plane) :
    permSpaceLinear swapSpace3 ''
        (surfaceParam f '' (permSpaceLinear swapPlane '' B)) =
      surfaceParam (swappedFun f) '' B := by
  rw [image_image, image_image]
  apply congrArg (fun k : Plane → Space 3 => k '' B)
  funext p
  exact permSpaceLinear_swap_surfaceParam f p

/-- `H²` of a surface over a coordinate-permuted base is exactly `H²` of the
transported surface over the original base. -/
theorem H_surfaceParam_swap (f : Plane → ℝ) (B : Set Plane) :
    H 3 2 (surfaceParam f '' (permSpaceLinear swapPlane '' B)) =
      H 3 2 (surfaceParam (swappedFun f) '' B) := by
  calc
    H 3 2 (surfaceParam f '' (permSpaceLinear swapPlane '' B)) =
        H 3 2 (permSpaceLinear swapSpace3 ''
          (surfaceParam f '' (permSpaceLinear swapPlane '' B))) :=
      (H_permSpaceLinear_image swapSpace3 _).symm
    _ = H 3 2 (surfaceParam (swappedFun f) '' B) := by
      rw [permSpaceLinear_swap_surfaceParam_image]

@[simp] theorem H_surfaceParam_swap_ne_top_iff (f : Plane → ℝ) (B : Set Plane) :
    H 3 2 (surfaceParam f '' (permSpaceLinear swapPlane '' B)) ≠ ⊤ ↔
      H 3 2 (surfaceParam (swappedFun f) '' B) ≠ ⊤ := by
  rw [H_surfaceParam_swap]

#print axioms CountingOMinimal.FinitenessTwo.permSpaceLinear_swap_surfaceParam
#print axioms CountingOMinimal.FinitenessTwo.permSpaceLinear_swap_surfaceParam_image
#print axioms CountingOMinimal.FinitenessTwo.H_surfaceParam_swap
#print axioms CountingOMinimal.FinitenessTwo.H_surfaceParam_swap_ne_top_iff

end
end CountingOMinimal.FinitenessTwo

namespace CountingOMinimal.FinitenessTwo

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- The ambient spatial map underlying `swappedFun` is C¹. -/
lemma contDiffOn_swappedFun {f : Plane → ℝ} {B C : Set Plane}
    (hf : ContDiffOn ℝ 1 f C) (hBC : MapsTo (permSpaceLinear swapPlane) B C) :
    ContDiffOn ℝ 1 (swappedFun f) B := by
  exact hf.comp (permSpaceLinear swapPlane).toContinuousLinearEquiv.contDiff.contDiffOn hBC

/-- Chain rule for a function transported by the planar coordinate swap. -/
lemma hasFDerivAt_swappedFun {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f (permSpaceLinear swapPlane p)) :
    HasFDerivAt (fun x : Plane => f (permSpaceLinear swapPlane x))
      ((fderiv ℝ f (permSpaceLinear swapPlane p)).comp
        (permSpaceLinear swapPlane).toContinuousLinearEquiv.toContinuousLinearMap) p := by
  exact hf.hasFDerivAt.comp p
    (permSpaceLinear swapPlane).toContinuousLinearEquiv.hasFDerivAt

lemma fderiv_swappedFun {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f (permSpaceLinear swapPlane p)) :
    fderiv ℝ (swappedFun f) p =
      (fderiv ℝ f (permSpaceLinear swapPlane p)).comp
        (permSpaceLinear swapPlane).toContinuousLinearEquiv.toContinuousLinearMap :=
  (hasFDerivAt_swappedFun hf).fderiv

@[simp] lemma fderiv_swappedFun_apply_e0 {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f (permSpaceLinear swapPlane p)) :
    (fderiv ℝ (swappedFun f) p) ![1, 0] =
      (fderiv ℝ f (permSpaceLinear swapPlane p)) ![0, 1] := by
  rw [fderiv_swappedFun hf]
  change (fderiv ℝ f (permSpaceLinear swapPlane p))
    (permSpaceLinear swapPlane ![1, 0]) = _
  rw [permSpaceLinear_swapPlane_apply]
  simp

@[simp] lemma fderiv_swappedFun_apply_e1 {f : Plane → ℝ} {p : Plane}
    (hf : DifferentiableAt ℝ f (permSpaceLinear swapPlane p)) :
    (fderiv ℝ (swappedFun f) p) ![0, 1] =
      (fderiv ℝ f (permSpaceLinear swapPlane p)) ![1, 0] := by
  rw [fderiv_swappedFun hf]
  change (fderiv ℝ f (permSpaceLinear swapPlane p))
    (permSpaceLinear swapPlane ![0, 1]) = _
  rw [permSpaceLinear_swapPlane_apply]
  simp

/-- Exact image equality for the transported scalar function. -/
theorem swappedFun_image (f : Plane → ℝ) (B : Set Plane) :
    swappedFun f '' B = f '' (permSpaceLinear swapPlane '' B) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨permSpaceLinear swapPlane p, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨r, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

#print axioms CountingOMinimal.FinitenessTwo.contDiffOn_swappedFun
#print axioms CountingOMinimal.FinitenessTwo.hasFDerivAt_swappedFun
#print axioms CountingOMinimal.FinitenessTwo.fderiv_swappedFun_apply_e0
#print axioms CountingOMinimal.FinitenessTwo.fderiv_swappedFun_apply_e1
#print axioms CountingOMinimal.FinitenessTwo.swappedFun_image

end
end CountingOMinimal.FinitenessTwo

namespace CountingOMinimal

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Reflection in one coordinate, with the repository's ordinary function-space
norm (the finite supremum norm). -/
def reflectSpace {n : ℕ} (k : Fin n) (x : Space n) : Space n :=
  fun i => if i = k then -x i else x i

/-- One-coordinate reflection as a linear isometry. -/
def reflectSpaceLinear {n : ℕ} (k : Fin n) : Space n ≃ₗᵢ[ℝ] Space n where
  toLinearEquiv :=
    { toFun := reflectSpace k
      invFun := reflectSpace k
      map_add' := by
        intro x y
        funext i
        by_cases hi : i = k <;> simp [reflectSpace, hi, add_comm]
      map_smul' := by
        intro c x
        funext i
        by_cases hi : i = k <;> simp [reflectSpace, hi]
      left_inv := by
        intro x
        funext i
        by_cases hi : i = k <;> simp [reflectSpace, hi]
      right_inv := by
        intro x
        funext i
        by_cases hi : i = k <;> simp [reflectSpace, hi] }
  norm_map' x := by
    change ‖reflectSpace k x‖ = ‖x‖
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
      intro i
      by_cases hi : i = k
      · subst i
        simpa [reflectSpace] using norm_le_pi_norm x k
      · simpa [reflectSpace, hi] using norm_le_pi_norm x i
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (reflectSpace k x))]
      intro i
      by_cases hi : i = k
      · subst i
        simpa [reflectSpace] using norm_le_pi_norm (reflectSpace k x) k
      · simpa [reflectSpace, hi] using norm_le_pi_norm (reflectSpace k x) i

@[simp] lemma reflectSpaceLinear_apply {n : ℕ} (k : Fin n) (x : Space n) (i : Fin n) :
    reflectSpaceLinear k x i = if i = k then -x i else x i := by
  rfl

/-- The corresponding coordinate reflection on Euclidean space. -/
def reflectEuclidean {n : ℕ} (k : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => if i = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

@[simp] lemma reflectEuclidean_apply {n : ℕ} (k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reflectEuclidean k x i = if i = k then -x i else x i := by
  by_cases hi : i = k <;> simp [reflectEuclidean, hi]

/-- One-coordinate reflections preserve every Section-5 Hausdorff measure exactly. -/
theorem H_reflectSpaceLinear_image {n j : ℕ} (k : Fin n) (A : Set (Space n)) :
    H n j (reflectSpaceLinear k '' A) = H n j A := by
  rw [H_apply, H_apply]
  have himage : (WithLp.toLp 2 '' (reflectSpaceLinear k '' A) :
      Set (EuclideanSpace ℝ (Fin n))) =
      reflectEuclidean k '' (WithLp.toLp 2 '' A) := by
    rw [image_image, image_image]
    apply congrArg (fun g : Space n → EuclideanSpace ℝ (Fin n) => g '' A)
    funext x
    ext i
    by_cases hi : i = k <;> simp [hi]
  rw [himage]
  exact (reflectEuclidean k).isometry.euclideanHausdorffMeasure_image _

/-- One-coordinate reflections preserve measures of preimages. -/
theorem H_reflectSpaceLinear_preimage {n j : ℕ} (k : Fin n) (A : Set (Space n)) :
    H n j ((reflectSpaceLinear k) ⁻¹' A) = H n j A := by
  calc
    H n j ((reflectSpaceLinear k) ⁻¹' A) =
        H n j (reflectSpaceLinear k '' ((reflectSpaceLinear k) ⁻¹' A)) :=
      (H_reflectSpaceLinear_image k _).symm
    _ = H n j A := by rw [(reflectSpaceLinear k).surjective.image_preimage]

@[simp] theorem H_reflectSpaceLinear_image_ne_top_iff {n j : ℕ}
    (k : Fin n) (A : Set (Space n)) :
    H n j (reflectSpaceLinear k '' A) ≠ ⊤ ↔ H n j A ≠ ⊤ := by
  rw [H_reflectSpaceLinear_image]

#print axioms CountingOMinimal.reflectSpaceLinear
#print axioms CountingOMinimal.H_reflectSpaceLinear_image
#print axioms CountingOMinimal.H_reflectSpaceLinear_preimage
#print axioms CountingOMinimal.H_reflectSpaceLinear_image_ne_top_iff

end
end CountingOMinimal

namespace CountingOMinimal.FinitenessTwo

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

@[simp] lemma reflectSpaceLinear_plane_zero (p : Plane) :
    reflectSpaceLinear (0 : Fin 2) p = ![-p 0, p 1] := by
  funext i
  fin_cases i <;> simp

@[simp] lemma reflectSpaceLinear_space3_zero (p : Space 3) :
    reflectSpaceLinear (0 : Fin 3) p = ![-p 0, p 1, p 2] := by
  funext i
  fin_cases i <;> simp

/-- The scalar function obtained by reflecting its first base coordinate. -/
def reflectedXFun (f : Plane → ℝ) (p : Plane) : ℝ := f (reflectSpaceLinear 0 p)

/-- Reflecting the first coordinate transports a graph to the graph of
`reflectedXFun`, without changing its height. -/
lemma reflectSpaceLinear_reflectX_surfaceParam (f : Plane → ℝ) (p : Plane) :
    reflectSpaceLinear (0 : Fin 3) (surfaceParam f (reflectSpaceLinear 0 p)) =
      surfaceParam (reflectedXFun f) p := by
  funext i
  fin_cases i <;> simp [surfaceParam, reflectedXFun]

/-- Image form of the first-coordinate reflection identity. -/
theorem reflectSpaceLinear_reflectX_surfaceParam_image (f : Plane → ℝ) (B : Set Plane) :
    reflectSpaceLinear (0 : Fin 3) ''
        (surfaceParam f '' (reflectSpaceLinear 0 '' B)) =
      surfaceParam (reflectedXFun f) '' B := by
  rw [image_image, image_image]
  apply congrArg (fun k : Plane → Space 3 => k '' B)
  funext p
  exact reflectSpaceLinear_reflectX_surfaceParam f p

/-- Exact `H²`-transport for reflection of the first base coordinate. -/
theorem H_surfaceParam_reflectX (f : Plane → ℝ) (B : Set Plane) :
    H 3 2 (surfaceParam f '' (reflectSpaceLinear 0 '' B)) =
      H 3 2 (surfaceParam (reflectedXFun f) '' B) := by
  calc
    H 3 2 (surfaceParam f '' (reflectSpaceLinear 0 '' B)) =
        H 3 2 (reflectSpaceLinear (0 : Fin 3) ''
          (surfaceParam f '' (reflectSpaceLinear 0 '' B))) :=
      (H_reflectSpaceLinear_image 0 _).symm
    _ = H 3 2 (surfaceParam (reflectedXFun f) '' B) := by
      rw [reflectSpaceLinear_reflectX_surfaceParam_image]

@[simp] theorem H_surfaceParam_reflectX_ne_top_iff (f : Plane → ℝ) (B : Set Plane) :
    H 3 2 (surfaceParam f '' (reflectSpaceLinear 0 '' B)) ≠ ⊤ ↔
      H 3 2 (surfaceParam (reflectedXFun f) '' B) ≠ ⊤ := by
  rw [H_surfaceParam_reflectX]

#print axioms CountingOMinimal.FinitenessTwo.reflectSpaceLinear_reflectX_surfaceParam
#print axioms CountingOMinimal.FinitenessTwo.reflectSpaceLinear_reflectX_surfaceParam_image
#print axioms CountingOMinimal.FinitenessTwo.H_surfaceParam_reflectX
#print axioms CountingOMinimal.FinitenessTwo.H_surfaceParam_reflectX_ne_top_iff

end
end CountingOMinimal.FinitenessTwo
