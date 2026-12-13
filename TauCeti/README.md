# Tau Ceti (vendored subset)

The `.lean` files under this directory are copied **unmodified** from the Tau Ceti library,

* repository: <https://github.com/TauCetiProject/TauCeti>
* commit: `2e7315c30fbfdcf2dac1994f0380d13aa5ae9559` (2026-12-13), built on Lean `v4.37.0-rc2` and
  Mathlib `a7bad5ae42e320dcf36ebf887120108d5239c727`, the pins of this repository.

They are released under the Apache License, Version 2.0 (see `../LICENSE`), and each keeps its
upstream copyright header. They are exactly the 179 modules in the import cone of
`TauCeti.Geometry.RealAlgebraic.CAD.Existence`, which proves the Tarski–Seidenberg theorem over `ℝ`
by cylindrical algebraic decomposition: the instance `TauCeti.HasSemialgebraicProjections ℝ`.
The only consumer in this repository is `CountingOMinimal/TarskiSeidenberg.lean`.

Lake builds them as the library `TauCeti` (glob `TauCeti.+` in `../lakefile.toml`), with Lean's
default `relaxedAutoImplicit` and `maxSynthPendingDepth`, as upstream does. Do not edit these files.
To update, re-copy the same cone from a newer upstream commit on the same Mathlib pin. Then compare
the copies with upstream (`cmp`) and record the new commit here, in `../NOTICE` and in
`../lakefile.toml`.
