/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# The statement layer, compiled

`CountingOMinimal/Statement/` holds the paper-literal interface and every numbered statement of
Barroero--Widmer.  It is deliberately **not** imported by the root module `CountingOMinimal`, so
that `sorryAx` never enters the root library's axiom audit; that is why the statement files used
to sit outside the build graph and `lake build` never compiled them.

This root puts them *in* the build on the proofs side, which is where `sorryAx` is tolerated
(the proofs already consume the statement layer).  Nothing about the root library's audit
changes: `CountingOMinimal` still imports only `CountingOMinimal.Davenport.*`.

* `Basic` — Definition 1.2 and the shared definitions (`Space`, `fiber`, `IsDavenportConstant`,
  `IsCell`, `dim`, `Lattice`, `V`, `V'`, `mainSum`, `hconst`, rectifiability).
* `Section2` — Lemmas 2.1, 2.2, 2.4 and Cassels' basis lemma, **no `sorry`**.
* `Section2Defs` — their objects (`Σ_I`, `gram`, `coordProjection`, `volDI`), no `sorry`.
* `Section3` — Lemmas 3.1–3.15, Theorem 3.6, Theorems 3.10, Corollaries 3.11 and 3.13,
  Propositions 3.12 and 3.14.
* `Section4` — Lemma 4.1, proved (`CountingOMinimal.Statement.lemma_4_1`).
* `Section5Area` — Lemma 5.1, Theorem 5.7, Lemma 5.8.
* `Section5Sets` — Proposition 5.2, Lemmas 5.3, 5.4, Proposition 5.6, Definition 5.5.
* `Section6` — Lemma 6.2 and Proposition 6.1.
* `Section7` — the two lemmas of the proof of Theorem 1.3.
* `Theorem13` — the paper's Theorem 1.3 and the reparameterization hypothesis.

The `sorry`-ed statements are the project's target surface, not gaps in the proofs of the
sections whose proofs exist (`Section2`, `Section4` and the §3 items discharged in
`Section3/CR/`); see `docs/plan.md` and `docs/ingredients.md` for the status of each.
-/
import CountingOMinimal.Statement.Basic
import CountingOMinimal.Statement.Section2
import CountingOMinimal.Statement.Section2Defs
import CountingOMinimal.Statement.Section3
import CountingOMinimal.Statement.Section4
import CountingOMinimal.Statement.Section5Area
import CountingOMinimal.Statement.Section5Sets
import CountingOMinimal.Statement.Section6
import CountingOMinimal.Statement.Section7
import CountingOMinimal.Statement.Theorem13
