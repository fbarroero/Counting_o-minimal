/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Portions of this file are adapted from the Tau Ceti library
(https://github.com/TauCetiProject/TauCeti, commit fe8dc1699e1f6211a389ed63ec82ce109065427c,
2026-12-06), released under the Apache License, Version 2.0. The upstream files carry the notice

  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: The Tau Ceti contributors

From `TauCeti/NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean`:
`prod_mul_volumeReal_le_two_pow_mul_covolume_lattice` specializes the version of
`ZLattice.prod_mul_measure_le_two_pow_mul_covolume` in `toMathlib.MinkowskiSecond.Upper`.
These declarations were modified for this repository: they were placed in its namespaces, renamed
where an upstream name is given in parentheses, and edited, to a degree that varies from one
declaration to the next. See NOTICE.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section2.FoldingCore
import CountingOMinimal.Section2.AdaptedBasis
import CountingOMinimal.Section2.SuccMinGen
import toMathlib.MinkowskiSecond.Upper

/-!
# Upper bound in Minkowski's second theorem for the bundled lattice

The general result in `toMathlib.MinkowskiSecond.Upper` uses Mathlib's
`IsZLattice`. Here we use the instance on `Lattice.toSubmodule`.
-/

noncomputable section

open MeasureTheory Set Module
open scoped ENNReal Pointwise

namespace CountingOMinimal.MinkowskiSecondUpper

/-- **Minkowski's second theorem, upper bound, for the bundled lattice `Lattice n`** (the form in
which §2 consumes it): the product of the slot values times the volume of `K` is at most
`2 ^ n * Λ.covol`. -/
theorem prod_mul_volumeReal_le_two_pow_mul_covolume_lattice (n : ℕ) (Λ : Lattice n)
    {K : Set (Space n)} (hK : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) {a : Fin n → Space n}
    (haL : ∀ i, a i ∈ Λ.toSubmodule) (ha : LinearIndependent ℝ a) {g : Fin n → ℝ}
    (hg0 : ∀ i, 0 ≤ g i)
    (hgap : ∀ j, ∀ v ∈ Λ.toSubmodule, gauge K v < g j →
      v ∈ Submodule.span ℝ (a '' Set.Iio j)) :
    (∏ i, g i) * volume.real K ≤ 2 ^ n * Λ.covol :=
  prod_mul_volumeReal_le_two_pow_mul_covolume n Λ.toSubmodule hK hKs haL ha hg0 hgap

/-! ## Axiom checks -/

#print axioms CountingOMinimal.MinkowskiSecondUpper.covolume_nonneg
#print axioms CountingOMinimal.MinkowskiSecondUpper.zero_mem_interior
#print axioms CountingOMinimal.MinkowskiSecondUpper.absorbent_of_zero_mem_interior
#print axioms CountingOMinimal.MinkowskiSecondUpper.eq_of_mem_smul_image
#print axioms CountingOMinimal.MinkowskiSecondUpper.gauge_image_linearEquiv
#print axioms CountingOMinimal.MinkowskiSecondUpper.prod_mul_measure_interior_le
#print axioms CountingOMinimal.MinkowskiSecondUpper.prod_mul_measure_le_two_pow_mul_covolume
#print axioms CountingOMinimal.MinkowskiSecondUpper.prod_mul_volumeReal_le_two_pow_mul_covolume
#print axioms CountingOMinimal.MinkowskiSecondUpper.prod_mul_volumeReal_le_two_pow_mul_covolume_lattice

end CountingOMinimal.MinkowskiSecondUpper
