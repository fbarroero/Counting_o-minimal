import CountingOMinimal.Davenport.Convex
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Davenport.Main
import CountingOMinimal.Davenport.Mixed
import CountingOMinimal.Davenport.OneDim

/-!
# Counting lattice points in definable families

Lean 4 formalization of F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal
Structures*, International Mathematics Research Notices 2014 (18), 4932–4957.

## Contents

* `CountingOMinimal.Davenport.Defs` — `IsUnionOfIntervals`, the cylinder `cyl`, `lineSection`,
  `Conditions` (Davenport's two conditions merged into one), `latticeCount`, `projVolume`.
* `CountingOMinimal.Davenport.OneDim` — the counting measure `intCount` of `ℤ` inside `ℝ`
  and its comparison with Lebesgue measure on unions of at most `h` intervals.
* `CountingOMinimal.Davenport.Mixed` — the mixed measures `mixed A L` (counting in the
  coordinates of `A`, Lebesgue in those of `L`) and the one-coordinate estimates.
* `CountingOMinimal.Davenport.Main` — Davenport's counting theorem (paper, Theorem 1.1).
* `CountingOMinimal.Davenport.Convex` — the convex case as a sanity check.
-/
