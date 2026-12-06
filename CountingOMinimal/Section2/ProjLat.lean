/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# The projected lattice `π(L)`: span, and the geometry of the projection

`Section2/MinkowskiTransport.lean` reduces Minkowski's second theorem to three hypotheses about
the orthogonal projection `projLat L y` of a lattice `L` onto `y^⊥` (for `y` a shortest vector of
`L`): that it is discrete, that it spans `y^⊥`, and the covolume identity
`covol L = ‖y‖ · covol (π L)`.

This file discharges the second of the three — `span_projLat`, which needs no hypothesis at all —
and proves the two pieces of projection geometry that the discreteness proof needs:
`sub_proj_mem_span` (`w - π w` lies in `ℝ • y`) and `norm_sq_decomp` (Pythagoras across the
decomposition `w = π w + (w - π w)`), both with no hypothesis on `L`.

The discreteness itself (`hdiscP`) is not proved here. The plan, with the constant
`(√3/2)·‖y‖` that the rounding argument yields, is in `docs/minkowski-blueprint.md`.
-/
import CountingOMinimal.Section2.MinkowskiTransport

open Submodule

namespace CountingOMinimal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The projection spans.** For any `ℤ`-submodule `L` of `E` that spans `E` over `ℝ`, the
orthogonal projection of `L` onto `y^⊥` spans `y^⊥` over `ℝ`. No hypothesis on `y`, and none on
discreteness: it is `span_ℝ (π '' L) = π '' span_ℝ L = π '' E = y^⊥`. -/
theorem span_projLat (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (y : E) :
    Submodule.span ℝ (projLat L y : Set (orthLat y)) = ⊤ := by
  have hset : (projLat L y : Set (orthLat y))
      = (orthLat y).orthogonalProjectionOnto '' (L : Set E) := rfl
  rw [hset]
  change Submodule.span ℝ (((orthLat y).orthogonalProjectionOnto : E →ₗ[ℝ] orthLat y)
    '' (L : Set E)) = ⊤
  rw [← Submodule.map_span ((orthLat y).orthogonalProjectionOnto : E →ₗ[ℝ] orthLat y)
    (L : Set E), IsZLattice.span_top, Submodule.map_top]
  refine LinearMap.range_eq_top.mpr fun w => ⟨(w : E), ?_⟩
  exact (orthLat y).orthogonalProjectionOnto_mem_subspace_eq_self w

/-- The orthogonal complement of the hyperplane `y^⊥` is the line `ℝ • y`, so `y` itself is
orthogonal to `orthLat y`. -/
theorem mem_orthogonal_orthLat {y : E} : y ∈ (orthLat y)ᗮ := by
  show y ∈ ((Submodule.span ℝ {y})ᗮ)ᗮ
  rw [Submodule.orthogonal_orthogonal]
  exact Submodule.mem_span_singleton_self y

/-- `w - π w` lies on the line `ℝ • y`: the complement of the projection is the line. -/
theorem sub_proj_mem_span {y : E} {w : E} :
    w - ((orthLat y).orthogonalProjectionOnto w : E) ∈ Submodule.span ℝ {y} := by
  have h := (orthLat y).sub_starProjection_mem_orthogonal w
  change w - ((orthLat y).orthogonalProjectionOnto w : E) ∈ ((Submodule.span ℝ {y})ᗮ)ᗮ at h
  rwa [Submodule.orthogonal_orthogonal] at h

/-- **Pythagoras across the projection**: `‖w‖² = ‖π w‖² + ‖w - π w‖²`. -/
theorem norm_sq_decomp {y : E} {w : E} :
    ‖w‖ ^ 2 = ‖(((orthLat y).orthogonalProjectionOnto w : orthLat y) : E)‖ ^ 2 +
      ‖w - ((orthLat y).orthogonalProjectionOnto w : E)‖ ^ 2 := by
  have hv : (((orthLat y).orthogonalProjectionOnto w : orthLat y) : E) ∈ orthLat y :=
    ((orthLat y).orthogonalProjectionOnto w).2
  have hz : w - ((orthLat y).orthogonalProjectionOnto w : E) ∈ (orthLat y)ᗮ :=
    (orthLat y).sub_starProjection_mem_orthogonal w
  have horth : inner ℝ (((orthLat y).orthogonalProjectionOnto w : orthLat y) : E)
      (w - ((orthLat y).orthogonalProjectionOnto w : E)) = 0 :=
    Submodule.inner_right_of_mem_orthogonal hv hz
  have hdecomp : w = (((orthLat y).orthogonalProjectionOnto w : orthLat y) : E) +
      (w - ((orthLat y).orthogonalProjectionOnto w : E)) := by abel
  calc ‖w‖ ^ 2 = ‖(((orthLat y).orthogonalProjectionOnto w : orthLat y) : E) +
        (w - ((orthLat y).orthogonalProjectionOnto w : E))‖ ^ 2 := by rw [← hdecomp]
    _ = _ := by rw [norm_add_sq_real, horth]; ring

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Minkowski's second theorem with the span hypothesis discharged.** What remains is exactly
two statements about the projected lattice: that it is discrete, and the covolume identity. -/
theorem exists_minkowski_second_of_disc_covol
    (hdiscP : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L], IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 →
      (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) → DiscreteTopology (projLat L y))
    (hcovol : ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 → (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) →
      ∀ (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)),
      ZLattice.covolume L
        = ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap))
    (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol :=
  exists_minkowski_second hdiscP (fun L hL _ y => span_projLat L y) hcovol n hn

end Assembly

end CountingOMinimal

