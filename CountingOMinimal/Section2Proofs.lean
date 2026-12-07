/-
Copyright: TBD (the repository has no licence or copyright holder yet).
-/
import CountingOMinimal.Section2.Foundation
import CountingOMinimal.Section2.Lemma24
import CountingOMinimal.Section2.Cassels
import CountingOMinimal.Section2.CasselsOrbit
import CountingOMinimal.Section2.CasselsInduction
import CountingOMinimal.Section2.CasselsStatement
import CountingOMinimal.Section2.MinkowskiTransport
import CountingOMinimal.Section2.ProjLat
import CountingOMinimal.Section2.Primitive
import CountingOMinimal.Section2.ProjDisc
import CountingOMinimal.Section2.Shortest
import CountingOMinimal.Section2.Boundary
import CountingOMinimal.Section2.MinkowskiFinal
import CountingOMinimal.Section2.Unconditional
import CountingOMinimal.Section2.MinkowskiAlternate
import CountingOMinimal.Section2.PrimitiveOrbit
import CountingOMinimal.Section2.CovolumePartial
import CountingOMinimal.Section2.Glue
import CountingOMinimal.Section2.Lemma22Reduction
import CountingOMinimal.Section2.BallVolume
import CountingOMinimal.Section2.FoldingCore
import CountingOMinimal.Section2.AdaptedBasis
import CountingOMinimal.Section2.MinkowskiSharp
import CountingOMinimal.Section2.Blichfeldt
import CountingOMinimal.Section2.MinkowskiGeneralBody
import CountingOMinimal.Section2.Lemma22LowDimension
import CountingOMinimal.Section2.Chain
import CountingOMinimal.Section2.ChainNoCassels
import CountingOMinimal.Section4

/-!
# §2 of Barroero–Widmer: the proof library

Everything §2 needs, and the reason `Statement/Section2.lean` is the one statement file that
imports its own proofs.  Roughly in dependency order:

* `Foundation` — the `V_j` bookkeeping: covolume, the successive minima, `V_eq_sum_coordProjection`;
* `Lemma24` — Hadamard, Gram–Hadamard, Cramer, the `G1/G2/G3` determinant identities, and
  `lemma_2_4_proof`;
* `Cassels`, `CasselsOrbit`, `CasselsInduction` — three independent proofs of Cassels' Lemma 8
  (`|v_i| ≤ i·λ_i`), with `CasselsStatement` as the referee record that the statement layer's form
  agrees verbatim;
* `MinkowskiTransport`, `ProjLat`, `Primitive`, `ProjDisc`, `Shortest`, `Boundary` — the geometry of
  numbers the two Minkowski proofs rest on, including the rounding lemma
  `succMin_projLat_le` and the primitive-vector extension;
* `MinkowskiFinal` — Minkowski's second theorem in the `∃ N₀` form, by the rounding induction, and
  unconditionally (`hcovol_unconditional`);
* `MinkowskiAlternate`, `PrimitiveOrbit`, `CovolumePartial` — independent second copies kept as
  cross-checks;
* `Glue` — the §2 glue that reduces Lemma 2.2 to a Minkowski bound on the sublattice `Λ_I`;
* `Lemma22Reduction`, `BallVolume`, `FoldingCore`, `AdaptedBasis`, `MinkowskiSharp`,
  `MinkowskiGeneralBody`, `Blichfeldt` — Minkowski's second theorem with the **sharp** constant, by
  Davenport's folding argument, and what follows from it: `minkowskiSharp`, the general-body form,
  Blichfeldt and Minkowski's first theorem, and the equivalence between Lemma 2.2 and the sharp
  product bound;
* `Lemma22LowDimension` — the unconditional cases Lemma 2.2 for `j ≤ 4` and in full for `n ≤ 5`,
  from a sharpened rounding constant;
* `Chain`, `ChainNoCassels`, `Unconditional` — the numerical chain to the paper's error term;
* `Section4` — Lemma 4.1, whose only input beyond §2 is the component clause of Corollary 3.13.
-/
