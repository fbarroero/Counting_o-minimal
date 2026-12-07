/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Proofs for §4 of Barroero--Widmer

The statement layer for §4 is `CountingOMinimal/Statement/Section4.lean` (Lemma 4.1, `sorry`-ed);
this library holds the proof.  §4 contains nothing but the definition of a Davenport constant
(`CountingOMinimal.IsDavenportConstant`, the paper's conditions (1) and (2) of Theorem 1.1) and
Lemma 4.1, whose proof is `CountingOMinimal/Section4.lean` (`lemma_4_1_proof`, from the component
bound of Corollary 3.13 for one-dimensional fibres) and
`CountingOMinimal/Section4Uniform.lean`, which removes cell decomposition from the hypotheses and
keeps only uniform finiteness of finite fibres.
-/
import CountingOMinimal.Section4Uniform
