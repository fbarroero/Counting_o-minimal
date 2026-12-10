/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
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

## Layout

The directory mirrors the paper: `SectionN.lean` carries §N's paper-literal statements and
`SectionN/` their proofs, with `Basic.lean` as the single definition layer (Definition 1.2 and
everything else §§1–7 need).  `Section2.lean` and `Section4.lean` are proved end to end and
therefore import their own proofs. `Section3.lean` is proved except for the paper-literal
`theorem_3_6` (the tree proves the adapted `IsCellPartitionAdapted` form, which is what Corollary
3.13 consumes), Proposition 3.12's second claim, Lemma 3.8 (iv) and the un-formalized
Pila–Wilkie items.

Only `Davenport/` is imported here.  The statement layer imports Mathlib and still carries
`sorry`s, so importing it from the root module would put `sorryAx` into the import cone of
`import CountingOMinimal`; the library's glob covers the whole directory, so `lake build`
compiles every module regardless.
-/
