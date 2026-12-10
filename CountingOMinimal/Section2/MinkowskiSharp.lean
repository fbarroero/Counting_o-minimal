/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section2.MinkowskiGeneralCorollaries

/-!
# Minkowski's second theorem with the sharp constant

`minkowskiSharp` is `Statement.MinkowskiSharp` — `λ₀ ⋯ λₙ₋₁ ≤ (2ⁿ/Bₙ) · det Λ` — proved as the
case `K = unitBall` of the general convex-body theorem
(`Section2/MinkowskiSecondUpper.lean`), where `gauge (unitBall n) = eucNorm` and the
gauge-based successive minima are the paper's (`Lattice.successiveMinGen_unitBall`).

It used to be proved here directly, by an assembly of the folding core with a ball-specific
successive-minima bridge (919 lines).  That assembly is now a corollary of the general theorem —
`CorollaryGen.minkowskiSharp_of_generalBody` — so this file is the three lines that name it, and
the ball-specific bridge declarations it carried are in `Section2/SuccMinGen.lean` in the general
form.
-/

open MeasureTheory Set Module

namespace CountingOMinimal

noncomputable section

/-- **Minkowski's second theorem with the sharp constant**, unconditionally. -/
theorem minkowskiSharp : Statement.MinkowskiSharp :=
  CorollaryGen.minkowskiSharp_of_generalBody

end

end CountingOMinimal

#print axioms CountingOMinimal.minkowskiSharp
