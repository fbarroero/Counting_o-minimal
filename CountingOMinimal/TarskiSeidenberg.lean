/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.TarskiSeidenberg.Semialg
import CountingOMinimal.TarskiSeidenberg.PseudoDiv
import CountingOMinimal.TarskiSeidenberg.RealPoly
import CountingOMinimal.TarskiSeidenberg.Cells
import CountingOMinimal.TarskiSeidenberg.Neighbors
import CountingOMinimal.TarskiSeidenberg.Step
import CountingOMinimal.TarskiSeidenberg.Closure
import CountingOMinimal.TarskiSeidenberg.Param
import CountingOMinimal.TarskiSeidenberg.Induction
import CountingOMinimal.TarskiSeidenberg.Main

/-!
# Tarski--Seidenberg over `ℝ`: a port used only for `Theorem13/SemialgebraicStructure.lean`

This directory is a port of the Mathlib-only formalisation of Tarski--Seidenberg in

* https://github.com/jbaelaw/tarski-seidenberg-lean-20261011  (Lean 4.34.1, Mathlib `d13f23b`)

which proves, for `s ⊆ (ι → ℝ)`, that the image of a semialgebraic set under the projection
forgetting one coordinate is semialgebraic (`TS.IsSemialgebraic.image_proj`), together with
invariance under renaming coordinates (`reindex`) and elimination of finitely many coordinates
(`image_projInl`).  The proof is the elementary one of Cohen and Hörmander: every semialgebraic
set is a finite union of sign cells of finitely many polynomials (`TS.Semialg.exists_cells`), and
an induction on degree and on the number of polynomials — the "Hörmander step" in `TS/Step.lean` —
shows that the set of parameters for which a sign condition is satisfiable is again a Boolean
combination of sign conditions.

The port is verbatim except for four library-level adaptations listed at the top of each file.
Nothing in the port is specific to this paper: it is used exactly once, to prove
`CountingOMinimal.isSemialgebraic_proj` in `CountingOMinimal/TarskiSeidenberg/Bridge.lean`, which
is the `OMinStructure.definable_proj` obligation for `Definable := IsSemialgebraic`, and hence the
Tarski--Seidenberg input to `CountingOMinimal.semialgebraicStructure`
(`CountingOMinimal/Theorem13/SemialgebraicStructure.lean`).

**Licensing.**  The upstream repository carries no `LICENSE` file, so this port is not covered by
the repository's Apache 2.0 licence: before any release it needs the upstream author's permission
or an independent replacement.  See `NOTICE`.
-/
