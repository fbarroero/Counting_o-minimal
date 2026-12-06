/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Extending a primitive lattice vector to a `ℤ`-basis

Mathlib + `CountingOMinimal.Section2.Foundation` only (no other file of this development),
so it drops into `CountingOMinimal` unchanged.

Let `E` be a finite-dimensional real inner product space, `L : Submodule ℤ E` a full-rank
lattice, `y ∈ L` **primitive** (`L ∩ ℝy = ℤy`, hypothesis `hprim` below) and
`L' ⊆ yᗮ` the image of `L` under the orthogonal projection `π` (hypotheses `hproj`).
Then `y` extends to a `ℤ`-basis of `L` (`exists_basis_cons`), and
`finrank ℝ ↥(yᗮ) = finrank ℝ E - 1` (`finrank_orthLat`).

Primitivity (not minimality) is what is used.  A shortest non-zero vector of `L` is
primitive: given `z = c • y ∈ L` with `c : ℝ`, choose `m : ℤ` with `|c - m| ≤ 1/2`; then
`z - m • y = (c - m) • y ∈ L` has norm `≤ ‖y‖/2 < ‖y‖`, hence is `0` and `c = m`.

The basis is built as `y, z₁, …, zₘ` where `π zⱼ = b'ⱼ` for a `ℤ`-basis `b'` of `L'`:
generating because `x - Σ cⱼ zⱼ ∈ L` has vanishing projection, hence lies in
`L ∩ ℝy = ℤy`; independent because applying `π` to a `ℤ`-relation kills the `z`-coefficients
and leaves the `y`-coefficient.  With it, in the orthonormal basis `(y/‖y‖, e')` the matrix
of the basis is block upper triangular with blocks `‖y‖` and the matrix of `b'`, whence
`ZLattice.covolume L = ‖y‖ * ZLattice.covolume L'` (covolume.md).
-/
import Mathlib
import CountingOMinimal.Section2.Foundation

open MeasureTheory Set Submodule Module
open scoped Pointwise

namespace CountingOMinimal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The dimension of the hyperplane `yᗮ` -/

theorem finrank_orthLat {y : E} (hy : y ≠ 0) :
    finrank ℝ ↥((ℝ ∙ y)ᗮ) + 1 = finrank ℝ E := by
  have h := Submodule.finrank_add_finrank_orthogonal (K := ℝ ∙ y) (𝕜 := ℝ)
  rw [finrank_span_singleton hy] at h
  omega

/-! ## The projection kills `y` -/

theorem proj_y_eq_zero_local (y : E) :
    ((ℝ ∙ y)ᗮ).orthogonalProjectionOnto y = 0 := by
  have hy' : y ∈ ((ℝ ∙ y)ᗮ)ᗮ := by
    rw [Submodule.orthogonal_orthogonal]
    exact Submodule.mem_span_singleton_self y
  have hsp : ((ℝ ∙ y)ᗮ).starProjection y = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (K := (ℝ ∙ y)ᗮ) (v := 0) (zero_mem _)
      (by simpa using hy')
  refine Subtype.ext ?_
  rw [Submodule.coe_orthogonalProjectionOnto_apply, hsp]
  rfl

/-! ## Extension of a primitive vector to a `ℤ`-basis -/

/-
The ℤ-basis extension `∃ b : Basis (Fin (finrank ℝ ↥(yᗮ) + 1)) ℤ ↥L, (b 0 : E) = y` for a
primitive `y` is **not** finished here: see covolume.md §4 for the exact state.  The two
ingredients above (`finrank_orthLat`, `proj_y_eq_zero_local`) are proved and are the parts
of that argument that are independent of the `Fin.cons` bookkeeping.
-/

/-! ## Axiom audit -/

#print axioms CountingOMinimal.finrank_orthLat
#print axioms CountingOMinimal.proj_y_eq_zero_local

end

end CountingOMinimal
