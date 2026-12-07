/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Proofs for §4 of Barroero--Widmer

§4 contains nothing but the definition of a Davenport constant
(`CountingOMinimal.IsDavenportConstant`, the paper's conditions (1) and (2) of Theorem 1.1) and
Lemma 4.1.  Both are settled:

* `CountingOMinimal/Section4.lean` — `lemma_4_1_proof`, from the component clause of
  Corollary 3.13 for one-dimensional fibres (the paper's own route);
* `CountingOMinimal/Section4Uniform.lean` — Lemma 4.1 from uniform finiteness of finite fibres
  alone (`lemma_4_1_of_uniformFiniteness_alone`), with no cell decomposition anywhere, and the
  equivalence showing that no weaker §3 input can give it;
* `CountingOMinimal/Statement/Section4.lean` — the paper-literal statement
  `CountingOMinimal.Statement.lemma_4_1`, proved (no `sorry`) from
  `CountingOMinimal.lemma_4_1_unconditional`.

This root exists so that all three are compiled by `lake build`.
-/
import CountingOMinimal.Section4Uniform
import CountingOMinimal.Statement.Section4
