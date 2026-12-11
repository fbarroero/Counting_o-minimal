/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Basic

/-!
# §3 of Barroero--Widmer: Theorem 3.10 and Corollary 3.11 (Pila--Wilkie), stated only

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
International Mathematics Research Notices 2014 (18), 4932--4957, §3, p. 4944.

These are the only two `sorry`s in the tree. Pila--Wilkie reparameterization is deliberately not
formalized, and nothing cites these statements: Proposition 5.6 and Theorem 1.3 are proved without
them (§3's cell decomposition replaces reparameterization everywhere the paper uses it).
`Section3.lean` imports nothing from here.

They sit in their own module, outside `Section3.lean`, so that every other statement file is
`sorry`-free and can be imported by the root module `CountingOMinimal`. **This file must not be
imported by the root module or by any proof.**

The definitions they use — Definition 3.9's `IsPParameterization` and Corollary 3.11's
`IsLipschitzParameterization` — are in `Basic.lean`.
-/

namespace CountingOMinimal

open MeasureTheory Set Function

noncomputable section

/-! ## Theorem 3.10 (Pila and Wilkie) -/

/-- **Theorem 3.10 (Pila and Wilkie).** For any `p ∈ ℕ`, and any bounded definable set `S` of
positive dimension, there exists a `p`-parameterization of `S`.

Paper (p. 4944): "For any `p ∈ N`, and any bounded definable set `S` of positive dimension,
there exists a `p`-parameterization of `S`."

The parameterizing maps have domain `(0,1)^d` where `d = dim S`, as in Definition 3.9
("Let `S ⊆ ℝⁿ` be a definable set of dimension `d > 0`"), so the dimension enters the
statement twice: as the exponent `d` of the cube and through `hdim : dim S = d`.  The
hypothesis `hd : 0 < d` is the paper's "of positive dimension"; with `dim ∅ = ⊥` in
`WithBot ℕ` it also excludes `S = ∅`. -/
theorem theorem_3_10 (𝓢 : OMinStructure) {n : ℕ} (p : ℕ) (S : Set (Space n)) (d : ℕ)
    (hS : 𝓢.IsDefinable n S) (hbdd : Bornology.IsBounded S)
    (hdim : dim 𝓢 n S = (d : WithBot ℕ)) (hd : 0 < d) :
    ∃ P : Finset (Space d → Space n), IsPParameterization 𝓢 p S P := by
  sorry

/-! ## Corollary 3.11 -/

/-- **Corollary 3.11.** Let `S ⊆ ℝⁿ` be bounded and definable, and suppose `dim S = d > 0`.
Then `S` can be parameterized by a finite number of Lipschitz maps `φ : (0,1)^d → S`.

Paper (p. 4944): the preceding unnumbered definition is "Let `D ⊆ ℝⁿ` be nonempty. We say
`f : D → ℝᵐ` is a Lipschitz map if there exists a real constant `L` such that
`|f(x) − f(y)| ≤ L|x − y|` for all `x, y ∈ D`"; the corollary is the statement above, with
that notion applied to `D = (0,1)^d`.

The conclusion is the interface's `IsLipschitzParameterization 𝓢 S P`: a finite set of
definable maps `(0,1)^d → S` covering `S`, all Lipschitz on `(0,1)^d` with one common
constant.  This is the form the paper's §5 and §6 use; in this formalization those uses are
replaced by §3's cell decomposition, so nothing in the tree applies it. -/
theorem corollary_3_11 (𝓢 : OMinStructure) {n : ℕ} (S : Set (Space n)) (d : ℕ)
    (hS : 𝓢.IsDefinable n S) (hbdd : Bornology.IsBounded S)
    (hdim : dim 𝓢 n S = (d : WithBot ℕ)) (hd : 0 < d) :
    ∃ P : Finset (Space d → Space n), IsLipschitzParameterization 𝓢 S P := by
  sorry

end

end CountingOMinimal
