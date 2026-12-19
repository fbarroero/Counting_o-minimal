/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section2.Foundation
import toMathlib.AdaptedBasis.Flag

/-! # Flag-adapted bases for the bundled lattices of §2 -/

noncomputable section

namespace CountingOMinimal

open Module Submodule ZSpan Set

namespace AdaptedBasis

variable {n : ℕ}

/-! ## The adapted basis of a bundled lattice -/

variable (Λ : Lattice n)

/-- **An adapted basis of the paper's lattice.** For `Λ : Lattice n` there is a `ℤ`-basis `b` of
`Λ` whose flag agrees with the flag of the `ℝ`-basis `latticeBasis Λ` of lattice vectors: the
first `k` vectors of `b` span over `ℝ` the same space as the first `k` vectors of
`latticeBasis Λ`. -/
theorem exists_adapted_basis_of_lattice :
    ∃ b : Basis (Fin n) ℤ Λ.toSubmodule, ∀ k : Fin (n + 1),
      span ℝ ((fun j => (b j : Space n)) '' {j : Fin n | j.castSucc < k})
        = span ℝ (latticeBasis Λ '' {j : Fin n | j.castSucc < k}) := by
  obtain ⟨b, hb⟩ :=
    exists_basis_span_image_eq_flag (latticeBasis Λ) (latticeBasis_mem Λ)
  exact ⟨b, fun k => by rw [hb k, Basis.flag]⟩

/-- The same, with the flag written out over `ℕ`: for every `k ≤ n` the first `k` vectors of `b`
span over `ℝ` the same space as the first `k` vectors of `latticeBasis Λ`. -/
theorem exists_adapted_basis_span_image_eq :
    ∃ b : Basis (Fin n) ℤ Λ.toSubmodule, ∀ k : ℕ, k ≤ n →
      span ℝ ((fun j => (b j : Space n)) '' {j : Fin n | j.val < k})
        = span ℝ (latticeBasis Λ '' {j : Fin n | j.val < k}) :=
  exists_basis_span_image_eq (latticeBasis Λ) (latticeBasis_mem Λ)

/-- **The covolume is the determinant of an adapted basis**: `det Λ = |det(b 0, …, b (n-1))|`
for any `ℤ`-basis `b` of `Λ`. -/
theorem covol_eq_abs_det_zBasis (b : Basis (Fin n) ℤ Λ.toSubmodule) :
    Λ.covol = |(Matrix.of (fun i => (b i : Space n))).det| := by
  rw [Lattice.covol]
  have h : (Subtype.val ∘ ⇑b) = (fun i => (b i : Space n)) := rfl
  rw [ZLattice.covolume_eq_det Λ.toSubmodule b, h]

end AdaptedBasis

end CountingOMinimal

#print axioms CountingOMinimal.AdaptedBasis.le_span_of_triangular
#print axioms CountingOMinimal.AdaptedBasis.exists_repr_generator
#print axioms CountingOMinimal.AdaptedBasis.exists_basis_triangular
#print axioms CountingOMinimal.AdaptedBasis.finrank_flag
#print axioms CountingOMinimal.AdaptedBasis.flag_eq_of_triangular
#print axioms CountingOMinimal.AdaptedBasis.exists_basis_span_image_eq_flag
#print axioms CountingOMinimal.AdaptedBasis.exists_basis_span_image_eq
#print axioms CountingOMinimal.AdaptedBasis.equivFun_apply_eq_zero
#print axioms CountingOMinimal.AdaptedBasis.exists_adapted_basis_of_lattice
#print axioms CountingOMinimal.AdaptedBasis.exists_adapted_basis_span_image_eq
#print axioms CountingOMinimal.AdaptedBasis.covol_eq_abs_det_zBasis
