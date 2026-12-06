/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Proofs for §3 of Barroero--Widmer

The statement layer for §3 is `CountingOMinimal/Statement/Section3.lean`, which is
`sorry`-ed; this library holds the proofs of its items, one file per group, so that the
statement layer stays free of proof dependencies and the root library's axiom audit stays
clean.

* `CountingOMinimal.Section3.Cells` — Lemma 3.4: every cell (Definition 3.3) is connected.
* `CountingOMinimal.Section3.Elementary` — Lemma 3.1 (i)--(vi), display (3.1) and Lemma 3.8
  (i)--(iii): the closure properties of definable sets, from the axioms alone.

Still unproved in §3: Lemma 3.8 (iv), Theorem 3.6 (cell decomposition),
Proposition 3.12, Corollary 3.13, Proposition 3.14, Lemma 3.15, and Theorem 3.10 /
Corollary 3.11 (Pila--Wilkie).
-/
import CountingOMinimal.Section3.Cells
import CountingOMinimal.Section3.Elementary
