/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Proofs for §3 of Barroero--Widmer

The statement layer for §3 is `CountingOMinimal/Statement/Section3.lean`, which is
`sorry`-ed; this library holds the proofs of its items and of the lemmas they rest on, one
file per group, so that the statement layer stays free of proof dependencies and the root
library's axiom audit stays clean.

## Proved outright

* `CountingOMinimal.Section3.Cells` — Lemma 3.4: every cell (Definition 3.3) is connected.
* `CountingOMinimal.Section3.Elementary` — Lemma 3.1 (i)--(vi), display (3.1) and Lemma 3.8
  (i)--(iii): the closure properties of definable sets, from the axioms alone.
* `CountingOMinimal.Section3.Lemma315` — Lemma 3.15: the fibre-wise interior, closure and
  boundary of a definable family are definable.
* `CountingOMinimal.Section3.CellsDefinable` — every cell is definable, and definable
  substitution (the composition of definable maps stays definable).
* `CountingOMinimal.Section3.Ominimal1D`, `FibreCard`, `Continuity` — the one-dimensional
  o-minimal toolkit, and the first half of the monotonicity theorem of van den Dries 3.1.2:
  a definable `f : ℝ → ℝ` has only finitely many discontinuities, and no interval of local
  extrema.

## Proved from Theorem 3.6 (cell decomposition), which is the one open input

* `CountingOMinimal.Section3.Corollary313` — Corollary 3.13 in all fibre dimensions, both
  clauses, from `Theorem36Hypothesis`; and the paper's Lemma 4.1 with Theorem 3.6 as its only
  §3 input.

## What is left of §3

Lemma 3.8 (iv), Theorem 3.6 (cell decomposition), Proposition 3.12 and Proposition 3.14 in
general, and Theorem 3.10 / Corollary 3.11 (Pila--Wilkie). Uniform finiteness of finite fibres
is *equivalent* to the component bound of Corollary 3.13, so Theorem 3.6 is the whole of the
remaining difficulty.
-/
import CountingOMinimal.Section3.Cells
import CountingOMinimal.Section3.Elementary
import CountingOMinimal.Section3.Ominimal1D
import CountingOMinimal.Section3.FibreCard
import CountingOMinimal.Section3.Continuity
import CountingOMinimal.Section3.Lemma315
import CountingOMinimal.Section3.CellsDefinable
import CountingOMinimal.Section3.Corollary313
import CountingOMinimal.Section3.Frontier
import CountingOMinimal.Section3.Boundary
import CountingOMinimal.Section3.FrontierReduction
import CountingOMinimal.Section3.BaseCase
import CountingOMinimal.Section3.FiniteBoundary
import CountingOMinimal.Section3.Derived
import CountingOMinimal.Section3.LeftComp
import CountingOMinimal.Section3.Section6Definability
import CountingOMinimal.Section3.Obstructions
import CountingOMinimal.Section3.Monotonicity
import CountingOMinimal.Section3.Bridge
import CountingOMinimal.Section3.BaseCase36
import CountingOMinimal.Section3.CellFibre
import CountingOMinimal.Section3.Theorem36Induction
import CountingOMinimal.Section3.Planar
import CountingOMinimal.Section3.Core
import CountingOMinimal.Section3.Peak
import CountingOMinimal.Section3.Normal
import CountingOMinimal.Section3.GoodDense
import CountingOMinimal.Section3.UniformFiniteness
import CountingOMinimal.Section3.FamilyContinuity
import CountingOMinimal.Section3.WindowLocus
import CountingOMinimal.Section3.MapCalculus
import CountingOMinimal.Section3.LevelStep
import CountingOMinimal.Section3.CellDecomp3
import CountingOMinimal.Section3.U2LowDim
import CountingOMinimal.Section3.ChartFree
import CountingOMinimal.Section3.OpenContinuity
import CountingOMinimal.Section3.VertSup
import CountingOMinimal.Section3.VerticalEndpoints
import CountingOMinimal.Section3.Capstone
import CountingOMinimal.Section3.OCHpc
import CountingOMinimal.Section3.FibreExtremaK
import CountingOMinimal.Section3.CubeImage
import CountingOMinimal.Section3.NormalWindow
import CountingOMinimal.Section3.GoodLocus2
import CountingOMinimal.Section3.LocBoundedOneSided
import CountingOMinimal.Section3.LocBoundedSeparation
import CountingOMinimal.Section3.LocBoundedStripTransport
import CountingOMinimal.Section3.NoPeak
import CountingOMinimal.Section3.LayerConst
import CountingOMinimal.Section3.Step36
import CountingOMinimal.Section3.DimCell
import CountingOMinimal.Section3.Prop312
import CountingOMinimal.Section3.CellIntersect
import CountingOMinimal.Section3.Prop314
import CountingOMinimal.Section3.CellProd
import CountingOMinimal.Section3.Param
import CountingOMinimal.Section3.Discrete
import CountingOMinimal.Section3.GoodDenseMerged
import CountingOMinimal.Section3.FamAdapt
import CountingOMinimal.Section3.LevelZero
import CountingOMinimal.Section3.ContinuityDim
import CountingOMinimal.Section3.CellChart
import CountingOMinimal.Section3.CellGeometry
import CountingOMinimal.Section3.CellChartDefinable
import CountingOMinimal.Section3.CR.Main
import CountingOMinimal.Section3.CR.Compose
