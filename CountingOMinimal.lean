/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Davenport.Convex
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Davenport.Main
import CountingOMinimal.Davenport.Mixed
import CountingOMinimal.Davenport.OneDim
import CountingOMinimal.Basic
import CountingOMinimal.Section2
import CountingOMinimal.Section3
import CountingOMinimal.Section4
import CountingOMinimal.Section5Sets
import CountingOMinimal.Section5Area
import CountingOMinimal.Section6
import CountingOMinimal.Section7
import CountingOMinimal.Theorem13

/-!
# Counting lattice points in definable families

Lean 4 formalization of F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal
Structures*, International Mathematics Research Notices 2014 (18), 4932–4957.

`import CountingOMinimal` gives every proved paper item, Theorem 1.3 included, and nothing
`sorry`-ed: every module imported here, and everything they import, prints only
`[propext, Classical.choice, Quot.sound]`.

## Contents

* `CountingOMinimal.Theorem13` — **Theorem 1.3**: `theorem_1_3_unconditional` (a family definable
  in an arbitrary o-minimal structure) and `theorem_1_3` (the purely semialgebraic form).
* `CountingOMinimal.Basic` — the definition layer: Definition 1.2 (`OMinStructure`) and every
  object §§1–7 share (`Space`, `fiber`, `Lattice`, `V`, `V'`, `mainSum`, `IsCell`, `dim`, …).
* `CountingOMinimal.Section2` … `CountingOMinimal.Section7` — the paper's numbered items of
  §§2–7, with the paper's numbering opening each docstring and the proofs imported from
  `SectionN/`.  §5 is split in two: `Section5Sets` (Lemmas 5.1, 5.3, 5.4, Propositions 5.2, 5.6)
  and `Section5Area` (Definition 5.5, Theorem 5.7, (5.2), Lemma 5.8).
* `CountingOMinimal.Davenport.Main` — Davenport's counting theorem (paper, Theorem 1.1), with
  `Davenport.Defs`, `OneDim`, `Mixed` and `Convex` (the convex case as a sanity check).

## What is not imported here

`CountingOMinimal.PilaWilkie` states Theorem 3.10 and Corollary 3.11 (Pila–Wilkie) with `sorry`.
They are deliberately not formalized and nothing cites them; that module must stay outside this
one's import cone.  The library's glob covers the whole directory, so `lake build` compiles it, and
every proof file under `SectionN/`, regardless.
-/
