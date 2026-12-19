# Tau Ceti (vendored subset)

The `.lean` files under this directory are copied from the Tau Ceti library,

* repository: <https://github.com/TauCetiProject/TauCeti>
* commit: `2e7315c30fbfdcf2dac1994f0380d13aa5ae9559` (2026-12-13), built upstream on Lean
  `v4.37.0-rc2` and Mathlib `a7bad5ae42e320dcf36ebf887120108d5239c727`,

**unmodified, except five files** whose proofs were adapted when this repository moved to Lean
`v4.38.0-rc1` and Mathlib `38b052b30f923f32ed8dc036e833f3ae0dc6a526` (2026-12-19), which upstream
does not build on yet:

* `Algebra/MonoidAlgebra/Basic.lean`
* `Algebra/MvPolynomial/Equiv.lean`
* `Algebra/Polynomial/OfFn.lean`
* `Data/Finsupp/Multiset.lean`
* `GroupTheory/Perm/Basic.lean`

The repairs are a few proof steps; no statement changed. Most come from `Finsupp.single_apply`,
which now reads `single a b a' = if a' = a then b else 0` (it used to read `if a = a'`). Each of the
five files says it was modified in a comment under its header, and the changes, those comments
included, are exactly `local-changes.patch`.

They are released under the Apache License, Version 2.0 (see `../LICENSE`), and each keeps its
upstream copyright header. They are exactly the 179 modules in the import cone of
`TauCeti.Geometry.RealAlgebraic.CAD.Existence`, which proves the Tarski–Seidenberg theorem over `ℝ`
by cylindrical algebraic decomposition: the instance `TauCeti.HasSemialgebraicProjections ℝ`.
The only consumer in this repository is `CountingOMinimal/TarskiSeidenberg.lean`.

Lake builds them as the library `TauCeti` (glob `TauCeti.+` in `../lakefile.toml`), with Lean's
default `relaxedAutoImplicit` and `maxSynthPendingDepth`, as upstream does. Do not edit these files
except through `local-changes.patch`.

`SHA256SUMS` holds the SHA-256 of each of the 179 files, computed from the upstream repository at
the commit above, not from this copy. CI runs `../scripts/check_tauceti.sh`, which reverse-applies
`local-changes.patch` to a scratch copy and fails if the result differs from upstream, if the patch
does not apply, or if a file is missing or a `.lean` file not in the list appears here.

To bump Mathlib, fix what breaks in these files, add a comment like the existing one under the
header of each newly touched file, and regenerate the patch from the repository root with
`git diff 517a013 -- 'TauCeti/*.lean' > TauCeti/local-changes.patch`
(or extend it by hand). To take a newer upstream commit instead, re-copy the same cone, regenerate
`SHA256SUMS` from the upstream checkout (from its root, `shasum -a 256` on the copied paths, sorted
with `LC_ALL=C sort`), empty or re-derive `local-changes.patch`, run `../scripts/check_tauceti.sh`,
and record the new commit here, in `../NOTICE` and in `../lakefile.toml`.
