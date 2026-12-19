/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Davenport.Convex
import CountingOMinimal.Basic
import CountingOMinimal.Section2
import CountingOMinimal.Section3
import CountingOMinimal.Section4
import CountingOMinimal.Section5
import CountingOMinimal.Section6
import CountingOMinimal.Section7
import CountingOMinimal.Theorem13

/-!
# Counting lattice points in definable families

Lean formalization of F. Barroero and M. Widmer, *Counting Lattice Points and
O-Minimal Structures*, International Mathematics Research Notices 2014 (18), 4932–4957.

## Entry points

* `CountingOMinimal.Theorem13.OMinimal` proves the general theorem
  (`theorem_1_3_unconditional`) and a version with a nonnegative constant
  (`exists_countingBound`).
* `CountingOMinimal.Theorem13` adds the semialgebraic specialization (`theorem_1_3`).
* `CountingOMinimal.Basic` collects definitions from `Basic/`.
* `CountingOMinimal.Section2` through `CountingOMinimal.Section7` follow the paper.
  `Section5` collects `Section5Sets` and `Section5Area`.
* `toMathlib.Davenport.Main` proves Theorem 1.1. `toMathlib.Davenport.Convex` adds
  the convex case. The modules under `CountingOMinimal.Davenport` re-export them.
* `toMathlib/` also collects reusable results in topology, geometry of numbers and
  geometric measure theory. Its README lists the proposed contributions to Mathlib.

The unproved Pila–Wilkie statements in `CountingOMinimal.PilaWilkie` are outside
the import graph of this module and of Theorem 1.3.
-/
