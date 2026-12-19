# Proposed Mathlib contributions

Each directory groups the Lean files for **one possible pull request**. All modules
build from the repository's Mathlib pin and the prerequisites listed below. No file
here imports the paper, its supplements, or the vendored Tau Ceti library.

Build and audit the collection independently of the paper.

```sh
lake build toMathlib
lake env lean --run scripts/CheckAxioms.lean --toMathlib
```

The audit checks all declarations for direct uses of nonstandard axioms and
follows the dependencies of a main result from each proposal. It also checks
that no candidate imports `CountingOMinimal`, `Extras` or `TauCeti`.

To work on one proposal, build its module, for example `lake build toMathlib.FiniteFibers.Lipschitz`.
For a proposal with several files, the links below follow the import order.
The two files in IntegralEuclideanNorm can be built independently.

## Geometry of numbers and topology

| Proposal | Mathematical content | Other proposals needed |
| --- | --- | --- |
| [ConnectedComponents](ConnectedComponents/Card.lean) | Bound the number of components of a union of preconnected sets by the cardinality of its index type. Count components of totally disconnected spaces. | None |
| [FrontierComponents](FrontierComponents/Real.lean) | Bound the number of connected components of a subset of the real line by the number of its boundary points plus one. | None |
| [Gauge](Gauge/Dilates.lean) | Relate strict gauge sublevels to dilates and transport gauges along linear equivalences. | None |
| [AdaptedBasis](AdaptedBasis/Flag.lean) | Construct a lattice basis adapted to the flag spanned by independent lattice vectors. | None |
| [MinkowskiFolding](MinkowskiFolding/Folding.lean) | Fold a set modulo the integer lattice and estimate the volume under dilation. | None |
| [Cassels](Cassels/Basis.lean) | Bound the lengths of an integral basis in terms of successive minima in a real inner product space. | None |
| [Davenport](Davenport/Defs.lean) | Bound the lattice discrepancy of compact sets using [intervals](Davenport/OneDim.lean) and [mixed measures](Davenport/Mixed.lean). Includes the [general estimate](Davenport/Main.lean) and [convex case](Davenport/Convex.lean). | None |
| [MinkowskiSecond](MinkowskiSecond/Upper.lean) | Prove the upper bound in Minkowski's second theorem for a full lattice given vectors satisfying the successive minima gap condition. | AdaptedBasis, Gauge, MinkowskiFolding |

## Analysis and geometric measure theory

| Proposal | Mathematical content | Other proposals needed |
| --- | --- | --- |
| [MonotoneDeriv](MonotoneDeriv/Plateau.lean) | Prove vanishing of the derivative at the start of a plateau using a one-sided neighbourhood. | None |
| [FiniteFibers](FiniteFibers/Lipschitz.lean) | Lipschitz self-maps on bounded subsets of a finite-dimensional real normed space have finite fibres almost everywhere. | None |
| [IntegralEuclideanNorm](IntegralEuclideanNorm/Minkowski.lean) | Bound the Euclidean norm of a finite family of integrals by the integral of the pointwise norm. Includes [finiteness and real conversion](IntegralEuclideanNorm/FiniteSums.lean). | None |
| [CoordinateMinors](CoordinateMinors/NormDet.lean) | Express the square of the norm determinant as a sum of squares of coordinate minors and apply it to [derivatives](CoordinateMinors/Derivative.lean). | None |
| [BanachIndicatrix](BanachIndicatrix/Open.lean) | Change variables with multiplicity on open and [measurable](BanachIndicatrix/Measurable.lean) domains using the absolute Jacobian. | None |
| [InjectiveCover](InjectiveCover/Regular.lean) | Cover the full-rank locus by countably many measurable pieces on which the map is injective. | None |
| [LinearApproximation](LinearApproximation/Area.lean) | Control Hausdorff measure above and below when a map approximates an injective linear map. | None |
| [UpperArea](UpperArea/RegularAndSingular.lean) | Bound the measure of the image by the integral of the norm determinant and prove that the image of the singular locus is null. | None |
| [LowerArea](LowerArea/Injective.lean) | Prove the reverse area inequality for an injective map with injective derivative. | LinearApproximation, UpperArea |
| [CoordinateCrofton](CoordinateCrofton/Injective.lean) | Integrate coordinate fibre counts on an injective chart and derive the sharp upper bound for its Hausdorff measure. | BanachIndicatrix, CoordinateMinors, UpperArea |

## Preparing a contribution

The files retain their original declaration names, including the `CountingOMinimal`
namespaces, so the paper can keep using them. Its bundled lattices, definability
assumptions and numbered statements stay in `CountingOMinimal/`. The former import
paths re-export the relevant results.

Before submitting a proposal, check the current Mathlib API for overlap, choose
upstream namespaces and run Mathlib's linters. Preserve attribution when moving adapted proofs. The file
headers and [NOTICE](../NOTICE) identify the contributions from Tau Ceti.
