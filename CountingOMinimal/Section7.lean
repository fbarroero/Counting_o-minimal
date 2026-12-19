/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section7.ClosedFibres
import CountingOMinimal.Section7.Reduction

/-!
# The two steps of §7

1. `exists_countingBound_compact` combines the uniform estimates of §§2, 4 and 6.
2. `exists_countingBound_of_compact` applies the compact case to the families of
   closures and frontiers. Their constants add, by Lemmas 3.15, 5.3 and 5.4.

`Theorem13.OMinimal` composes these steps. The names below retain the original
closed-and-bounded formulation of the two steps.
-/

noncomputable section

open MeasureTheory Set

namespace CountingOMinimal

/-- Theorem 1.3 for closed bounded fibres. -/
alias theorem_1_3_closed_fibres := theorem_1_3_closed_fibres_ominimal

/-- Reduction of Theorem 1.3 to closed bounded fibres in the same structure. -/
alias theorem_1_3_of_closed_fibres := theorem_1_3_of_closed_fibres_ominimal

end CountingOMinimal
