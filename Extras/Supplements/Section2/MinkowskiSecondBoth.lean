/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Minkowski's second theorem, both bounds, for an arbitrary convex body

The referee's integration check for the consolidated §2: TauCeti's
`prod_mul_measure_le_two_pow_mul_covolume` and
`two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measure`, for the same arbitrary
convex symmetric body `K` with `0` in its interior, with the successive minima measured by the
gauge, assembled from the three files of the new §2:

* `Section2/SuccMinGen.lean` — the basis `b` attaining the minima, `gauge K (b i) =
  successiveMinGen Λ K i`, and their positivity;
* `Section2/MinkowskiSecondUpper.lean` — the upper bound in the slot-vector form;
* `Extras/Supplements/Section2/MinkowskiSecondLower.lean` — the lower bound in the gauge form.

If this file compiles, the two halves meet at the same statement, and the ball case is the
specialisation that §2 consumes.  Nothing here is new mathematics: the file is the certificate that
the three parts fit together at the statements they claim.
-/
import CountingOMinimal.Section2.SuccMinGen
import CountingOMinimal.Section2.MinkowskiSecondUpper
import Extras.Supplements.Section2.MinkowskiSecondLower
import CountingOMinimal.Section2.MinkowskiSharp

open MeasureTheory Set Module

namespace CountingOMinimal

/-- **Minkowski's second theorem, both bounds** (TauCeti's shape): for a convex, symmetric,
bounded body `K` with `0` in its interior and any lattice `Λ`,

  `2ⁿ/n! · det Λ ≤ (λ₀ ⋯ λₙ₋₁) · vol K ≤ 2ⁿ · det Λ`,

where `λᵢ` are the successive minima of `Λ` with respect to the gauge of `K`. -/
theorem minkowski_second_both_bounds {n : ℕ} (Λ : Lattice n) {K : Set (Space n)}
    (hK : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) (hK0 : (0 : Space n) ∈ interior K)
    (hKb : Bornology.IsBounded K) :
    2 ^ n / (n.factorial : ℝ) * Λ.covol ≤
        (∏ i, Lattice.successiveMinGen Λ K i) * volume.real K ∧
      (∏ i, Lattice.successiveMinGen Λ K i) * volume.real K ≤ 2 ^ n * Λ.covol := by
  have hfin : volume K ≠ ⊤ := hKb.measure_lt_top.ne
  have habs : Absorbent ℝ K := absorbent_of_zero_mem_interior hK0
  obtain ⟨b, hbL, hbval, hbgap⟩ := Lattice.exists_basis_gauge_eq_successiveMinGen Λ hK hK0 hKb
  have hprod : (∏ i, Lattice.successiveMinGen Λ K i) = ∏ i, gauge K (b i) :=
    Finset.prod_congr rfl fun i _ => (hbval i).symm
  refine ⟨?_, ?_⟩
  · -- lower bound: the gauge form at the basis attaining the minima
    refine MinkowskiSecondLower.two_pow_div_factorial_mul_covol_le_prod_gauge_le_mul_volumeReal
      Λ hK (interior_subset hK0) hKs habs hfin b hbL (fun i => ?_) (fun i => ?_)
    · exact Lattice.successiveMinGen_pos Λ hK hK0 hKb i
    · rw [hbval i]
  · -- upper bound: the slot form at the same basis
    rw [hprod]
    refine MinkowskiSecondUpper.prod_mul_volumeReal_le_two_pow_mul_covolume_lattice n Λ hK hKs hbL
      b.linearIndependent (fun i => ?_) (fun j v hv hlt => ?_)
    · rw [hbval i]
      exact Lattice.successiveMinGen_nonneg Λ K i
    · have hflag : b.flag j.castSucc = Submodule.span ℝ (b '' Set.Iio j) := by
        simp only [Basis.flag, Fin.castSucc_lt_castSucc_iff, Set.Iio_def]
      rw [hbval j] at hlt
      rw [← hflag]
      exact hbgap j v hv hlt

/-- The ball case of the same theorem, in the paper's `Lattice.successiveMin`: both bounds of
Minkowski's second theorem for `K = {x | eucNorm x ≤ 1}`, i.e. `MinkowskiSharp` together with its
lower counterpart.  Stated for `0 < n`, the shape in which §2 uses it. -/
theorem minkowski_second_both_bounds_ball {n : ℕ} (hn : 0 < n) (Λ : Lattice n) :
    2 ^ n / (n.factorial : ℝ) * Λ.covol ≤
        (∏ i, Lattice.successiveMin Λ i) * unitBallVolume n ∧
      (∏ i, Lattice.successiveMin Λ i) * unitBallVolume n ≤ 2 ^ n * Λ.covol := by
  have hB : (0 : ℝ) < unitBallVolume n := unitBallVolume_pos n
  refine ⟨?_, ?_⟩
  · simpa only [Lattice.successiveMinGen_unitBall] using
      MinkowskiSecondLower.two_pow_div_factorial_mul_covol_le_prod_successiveMin_mul_unitBallVolume Λ
  · have h := minkowskiSharp n hn Λ
    calc (∏ i : Fin n, Λ.successiveMin i) * unitBallVolume n
        ≤ (((2 : ℝ) ^ n / unitBallVolume n) * Λ.covol) * unitBallVolume n :=
          mul_le_mul_of_nonneg_right h hB.le
      _ = (2 : ℝ) ^ n * Λ.covol := by
          field_simp

end CountingOMinimal

#print axioms CountingOMinimal.minkowski_second_both_bounds
#print axioms CountingOMinimal.minkowski_second_both_bounds_ball
