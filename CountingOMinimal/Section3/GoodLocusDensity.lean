/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section3.GoodLocusDensity.GoodLocus

/-!
# The good locus is dense at every base dimension

lean-OMIN's `OMinStructure.dense_goodFiberLocus` (`Chapter2/GoodFiberDensity.lean` and its five
dependencies) re-proved in this tree's interface, as `GFD.dense_goodFiberLocus`. The argument is a
chain of ten modules in `GoodLocusDensity/`, each importing the previous one:

* `Geo` — boxes and slabs on `Space n`: the coordinate ball, openness, nesting;
* `NormalPoint` — the normal-point predicate `EmptySlab ∨ GraphSlab`, first-order, and its openness;
* `NormalGap` — a normal point from a continuous gap;
* `Definable` — definability of the normal-point predicate at every base dimension;
* `Density` — the non-normal heights and the bad locus;
* `Interior` — the interior of the bad locus and the least non-normal height;
* `Assembly` — `beta` and the good-height set;
* `Chi` — the indicator of the bad locus, and its definability;
* `Main` — the good-height density theorem;
* `GoodLocus` — `dense_goodFiberLocus`.

Until 2026-12-15 the ten parts were one module, `GoodDenseMerged.lean`, because as a chain
`lake build` aborted at an earlier Mathlib commit; at the current pin the chain builds.
-/
