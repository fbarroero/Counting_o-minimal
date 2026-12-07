/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Referee record: `Statement/Section2.lean`'s `exists_cassels_basis`, restated and proved

`CountingOMinimal/Statement/Section2.lean` states

```
theorem Statement.exists_cassels_basis {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i
```

Here that exact type (same namespace, same binders, same formula, only the name changed so that
the statement layer's own declaration is not shadowed) is proved from
`CountingOMinimal.Cassels.exists_cassels_basis` — i.e. the merge is a one-line replacement.

Imports only `CountingOMinimal.Section2.Cassels` (no import of the statement layer), so the axiom
print below is a genuine statement about the merged result.  The statement layer now also proves
its `exists_cassels_basis`, by exactly this call; this file stays as the independent record that
the two types agree verbatim.
-/
import CountingOMinimal.Section2.Cassels

namespace CountingOMinimal.Statement

open Module

/-- The target of `exists_cassels_basis` in `Statement/Section2.lean`, verbatim, proved. -/
theorem exists_cassels_basis_verified {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i :=
  CountingOMinimal.Cassels.exists_cassels_basis Λ

end CountingOMinimal.Statement

#print axioms CountingOMinimal.Statement.exists_cassels_basis_verified
