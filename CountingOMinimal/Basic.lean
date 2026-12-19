/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Basic.Space
import CountingOMinimal.Basic.Definability
import CountingOMinimal.Basic.Lattice
import CountingOMinimal.Basic.Geometry

/-!
# Shared definitions for Barroero–Widmer

* `Basic.Space` defines coordinate tuples, fibres, bounded families and graphs.
* `Basic.Definability` contains Definition 1.2 and the language of §3.
* `Basic.Lattice` defines the count, successive minima, projection volumes and `mainSum`.
* `Basic.Geometry` contains endomorphisms, Hausdorff measure and rectifiability.

The section-specific definitions live in `Section2Defs`, `Section3Defs` and `Section6.Defs`.
Import this module for the full shared vocabulary, or an individual module for one topic.
-/
