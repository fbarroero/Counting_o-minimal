/-
# Discreteness of the orthogonal projection of a lattice

`CountingOMinimal/Section2/ProjLat.lean` reduces Minkowski's second theorem to two statements
about the orthogonal projection `projLat L y ⊆ y^⊥` of a `ℤ`-lattice `L`, for `y` a shortest
non-zero vector of `L`: that the projection is discrete, and the covolume identity.

This file discharges the first one, `hdiscP`, with no hypothesis beyond `y ≠ 0` being a shortest
non-zero vector of `L` — in particular neither `[DiscreteTopology L]` nor `IsZLattice ℝ L` is
needed.

The argument is the rounding argument, in the form that avoids every inner-product computation:
for `w ∈ L` write `p = w - π w ∈ span{y}`, so `p = a • y` for a *real* number `a` that we never
need to identify; round `a` to the nearest integer `m` and put `g = w - m • y ∈ L`.  Then
`π g = π w` (the projection kills `y`) and `g - π g = (a - m) • y` has norm `≤ ‖y‖/2`.
Pythagoras across the projection (`norm_sq_decomp`) gives

  `‖g‖² = ‖π w‖² + ‖g - π g‖² ≤ ‖π w‖² + ‖y‖²/4`,

while `‖y‖ ≤ ‖g‖` because `g ∈ L` is non-zero and `y` is a shortest vector.  Hence
`‖π w‖ ≥ (√3/2)‖y‖`, and two distinct points of the projection are at least `(√3/2)‖y‖ > 0`
apart, which is discreteness via `DiscreteTopology.of_forall_le_dist`.
-/
import CountingOMinimal.Section2.ProjLat

open Submodule

namespace CountingOMinimal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The rounding lemma, in a form that needs no inner product.**  For any `w : E` there is an
integer `m` such that the "vertical" part of `w - m • y` (its component along `y`) has norm at
most `‖y‖/2`. -/
theorem exists_int_norm_sub_proj_le_half (y : E) (w : E) :
    ∃ m : ℤ, ‖w - (m : ℝ) • y -
        ((orthLat y).orthogonalProjectionOnto (w - (m : ℝ) • y) : E)‖ ≤ ‖y‖ / 2 := by
  -- `w - π w` is a multiple of `y`; round its coefficient
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (sub_proj_mem_span (y := y) (w := w))
  refine ⟨round a, ?_⟩
  -- the projection kills the `y`-component
  have hπy : (orthLat y).orthogonalProjectionOnto ((round a : ℝ) • y) = 0 := by
    rw [map_smul]
    rw [orthogonalProjectionOnto_apply_of_mem_orthogonal (K := orthLat y) mem_orthogonal_orthLat]
    simp
  have hπ : (orthLat y).orthogonalProjectionOnto (w - (round a : ℝ) • y)
      = (orthLat y).orthogonalProjectionOnto w := by
    rw [map_sub, hπy, sub_zero]
  -- the vertical part is `(a - round a) • y`
  have hsub : w - (round a : ℝ) • y -
      ((orthLat y).orthogonalProjectionOnto (w - (round a : ℝ) • y) : E)
      = (a - (round a : ℝ)) • y := by
    have e : w - (round a : ℝ) • y - ((orthLat y).orthogonalProjectionOnto w : E)
        = (w - ((orthLat y).orthogonalProjectionOnto w : E)) - (round a : ℝ) • y := by
      abel
    rw [hπ, e, ← ha, sub_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have hround := abs_sub_round a
  nlinarith [hround, abs_nonneg (a - (round a : ℝ)), norm_nonneg y]

/-- **The gap at zero in the projected lattice.**  If `y ≠ 0` is a shortest non-zero vector of
`L`, then every non-zero element of the orthogonal projection of `L` onto `y^⊥` has norm at
least `(√3/2)·‖y‖`. -/
theorem sqrt_three_div_two_mul_norm_le_of_mem_projLat {L : Submodule ℤ E} {y : E}
    (hy : y ∈ L) (hy0 : y ≠ 0) (hshort : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖)
    {v : orthLat y} (hv : v ∈ projLat L y) (hv0 : v ≠ 0) :
    (Real.sqrt 3 / 2) * ‖y‖ ≤ ‖v‖ := by
  obtain ⟨w, hwL, hwv⟩ := mem_projLat.mp hv
  obtain ⟨m, hm⟩ := exists_int_norm_sub_proj_le_half y w
  -- the rounded-down lattice vector
  set g : E := w - (m : ℝ) • y with hgE
  have hgz : g = w - (m : ℤ) • y := by rw [hgE, Int.cast_smul_eq_zsmul]
  have hgL : g ∈ L := by
    rw [hgz]; exact L.sub_mem hwL (L.smul_mem m hy)
  have hπg : (orthLat y).orthogonalProjectionOnto g = v := by
    rw [hgE, map_sub, map_smul,
      orthogonalProjectionOnto_apply_of_mem_orthogonal (K := orthLat y) mem_orthogonal_orthLat,
      smul_zero, sub_zero, ← hwv]
  have hg0 : g ≠ 0 := by
    intro h0
    refine hv0 ?_
    rw [← hπg, h0, map_zero]
  -- Pythagoras plus minimality of `y`
  have hpyth := norm_sq_decomp (y := y) (w := g)
  have hvc : ‖(v : E)‖ = ‖v‖ := (Submodule.norm_coe v).symm
  rw [hπg, hvc] at hpyth
  have hshortg : ‖y‖ ≤ ‖g‖ := hshort g hgL hg0
  have hg2b : ‖y‖ ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hshortg 2
  have hcomp2 : ‖g - (v : E)‖ ^ 2 ≤ (‖y‖ / 2) ^ 2 := by
    have hm' : ‖g - (v : E)‖ ≤ ‖y‖ / 2 := by rw [← hπg]; exact hm
    exact pow_le_pow_left₀ (norm_nonneg _) hm' 2
  have hquarter : (‖y‖ / 2) ^ 2 = ‖y‖ ^ 2 / 4 := by ring
  have hv2 : (3 / 4) * ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [hpyth, hg2b, hcomp2, hquarter]
  -- take square roots
  have hsq : (Real.sqrt 3 / 2 * ‖y‖) ^ 2 ≤ ‖v‖ ^ 2 := by
    have e : (Real.sqrt 3 / 2 * ‖y‖) ^ 2 = (3 / 4) * ‖y‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [e]; exact hv2
  have hnn : 0 ≤ Real.sqrt 3 / 2 * ‖y‖ := by positivity
  have habs : |Real.sqrt 3 / 2 * ‖y‖| ≤ |‖v‖| := sq_le_sq.mp hsq
  simpa [abs_of_nonneg hnn, abs_of_nonneg (norm_nonneg v)] using habs

/-- **The projection of a lattice onto the orthogonal complement of a shortest vector is
discrete.**  No discreteness of `L` is needed: the shortest vector `y` is a hypothesis. -/
theorem discreteTopology_projLat {L : Submodule ℤ E} {y : E}
    (hy : y ∈ L) (hy0 : y ≠ 0) (hshort : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) :
    DiscreteTopology (projLat L y) := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  refine DiscreteTopology.of_forall_le_dist (r := Real.sqrt 3 / 4 * ‖y‖) (by positivity) ?_
  intro x1 x2 hne
  have hsub : ((x1 : orthLat y) - (x2 : orthLat y)) ∈ projLat L y :=
    (projLat L y).sub_mem x1.2 x2.2
  have hne0 : ((x1 : orthLat y) - (x2 : orthLat y)) ≠ 0 := by
    intro h
    exact hne (Subtype.ext (sub_eq_zero.mp h))
  have h1 : (Real.sqrt 3 / 2) * ‖y‖ ≤ ‖(x1 : orthLat y) - (x2 : orthLat y)‖ :=
    sqrt_three_div_two_mul_norm_le_of_mem_projLat hy hy0 hshort hsub hne0
  have hdist : dist x1 x2 = ‖(x1 : orthLat y) - (x2 : orthLat y)‖ := by
    rw [dist_eq_norm]
    exact norm_coe (s := projLat L y) (x1 - x2)
  rw [hdist]
  nlinarith [h1, hyn, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- **`hdiscP`.**  The discreteness hypothesis of
`CountingOMinimal.exists_minkowski_second_of_disc_covol`, discharged. -/
theorem hdiscP :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L], IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 →
      (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) → DiscreteTopology (projLat L y) := by
  intro E _ _ _ L _ _ y hy hy0 hshort
  exact discreteTopology_projLat hy hy0 hshort

/-- **Minkowski's second theorem with the discreteness of the projection discharged.**  Compared
with `exists_minkowski_second_of_disc_covol`, `hdiscP` is gone: exactly one hypothesis is left,
the covolume identity `covol L = ‖y‖ · covol (π L)`. -/
theorem exists_minkowski_second_of_covol
    (hcovol : ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 → (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) →
      ∀ (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)),
      ZLattice.covolume L
        = ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap))
    (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol :=
  exists_minkowski_second_of_disc_covol hdiscP hcovol n hn

end CountingOMinimal
