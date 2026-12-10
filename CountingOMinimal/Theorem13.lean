import CountingOMinimal.Basic
import CountingOMinimal.Theorem13.Semialgebraic
import CountingOMinimal.Theorem13.SemialgebraicStructure
import CountingOMinimal.Section7

/-!
# Barroero--Widmer, Theorem 1.3: the statement, and its proof

Lean 4 statement and proof of Theorem 1.3 of

* F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
  International Mathematics Research Notices 2014 (18), 4932--4957.

**The paper's theorem is proved**: `theorem_1_3_ominimal` is its literal statement, and
`theorem_1_3_unconditional` is the same conclusion without the `ReparameterizationHypothesis`
hypothesis, which turns out to be **unused** — Pila--Wilkie (Theorem 3.10 / Corollary 3.11) is not
needed anywhere, because §3's cell decomposition, §5 and §6 are proved for an arbitrary
`OMinStructure`.  The proof is §7 (`Section7.lean`): `theorem_1_3_of_closed_fibres` applied to
`theorem_1_3_closed_fibres`.

The file states the theorem three times:

* `theorem_1_3_unconditional` — the paper's Theorem 1.3 for a family definable in an arbitrary
  o-minimal structure `S`, with no other hypothesis: `∃ c, ∀ Λ, ∀ T`, `c` depending only on `Z`.
  **Proved.**
* `theorem_1_3_ominimal` — the same, carrying the paper's `ReparameterizationHypothesis S`
  (`ReparameterizationHypothesis`), kept so that the statement matches the paper's proof structure;
  the hypothesis is not used.  **Proved.**
* `theorem_1_3` — the semialgebraic form, with no `S` at all.  **Not proved as stated**: it needs an
  o-minimal structure containing the semialgebraic sets, i.e. Tarski--Seidenberg, which is not
  formalized here.  What is proved is the exact reduction
  `theorem_1_3_of_nonempty_structure` (`Nonempty OMinStructure →` the semialgebraic statement),
  via `Theorem13/Semialgebraic.lean` (the intersection of all o-minimal structures).

Everything but `ReparameterizationHypothesis` comes from `CountingOMinimal/Basic.lean`:
the space `Space n = ℝⁿ`, the family `fiber Z T = Z_T`, the lattice `Λ` (`Lattice n`) with its
covolume `Λ.covol` (`det Λ`), its counting function `Λ.count D = |D ∩ Λ|` and its successive
minima `Λ.successiveMin`/`Λ.lambdaProd` (`λ_i`, `λ_1 ⋯ λ_j`), the volume `V n D j` (`V_j(D)`,
with `V_0 = 1`) and the paper's error term `mainSum Λ D = ∑_{j=0}^{n-1} V_j(D)/(λ_1 ⋯ λ_j)`.

## Fidelity notes

* The paper: "Let `m` and `n` be positive integers, let `Z ⊆ ℝ^{m+n}` be a definable family, and
  suppose the fibers `Z_T` are bounded. Then there exists a constant `c_Z ∈ ℝ`, depending only on
  the family `Z`, such that
  `| |Z_T ∩ Λ| − Vol(Z_T)/det Λ | ≤ c_Z ∑_{j=0}^{n-1} V_j(Z_T)/(λ_1 ⋯ λ_j)`,
  where for `j = 0` the term in the sum is to be understood as `1`."
  Both hypotheses (`0 < m`, `0 < n`) and both forms of the conclusion are transcribed literally;
  `mainSum Λ (fiber Z T)` is the sum with `V_0 = 1` and `λ_1 ⋯ λ_0 = 1`, so its `j = 0` term is
  `1`, as the paper says.
* `Vol(Z_T)` is `volume.real (fiber Z T)`, the Lebesgue measure of the fibre. The paper's remark
  after (1.2) — that for a definable family with bounded fibres the volumes of the fibres and of
  all their coordinate projections exist and are finite — is a *theorem* of the paper (§5), so it
  is not available as a hypothesis here and is not added: `volume.real` is total (it is the outer
  measure if the fibre were non-measurable), which keeps the statement free of hypotheses the
  paper does not have.
* The constant: `∃ c : ℝ, ∀ Λ, ∀ T, …`, i.e. `c` does not depend on the lattice `Λ`, on `T`, or
  on any choice made in a proof. This is what the paper's proof gives (Lemma 4.1's `M_Z` and
  Proposition 6.1's `B_Z` depend only on `Z`, and Lemma 2.1 is applied with `h = M_Z`).
  No sign condition is imposed on `c`, because the paper imposes none (a nonnegative `c` may be
  assumed without loss, but that is a proof step, not part of the statement).
* `det Λ` is the covolume (`Λ.covol`), not the determinant of a particular basis matrix: see
  `CountingOMinimal.Lattice.covol` and Lemma 2.1, where `det Λ = |det Ψ|⁻¹`.
-/

noncomputable section

open MeasureTheory Set

namespace CountingOMinimal

/-! ## BEGIN MERGE: interface -/

/-- **Corollary 3.11 (reparameterization)**, packaged as an explicit hypothesis: every bounded
definable set `A ⊆ ℝⁿ` of dimension `d > 0` can be parameterized by a finite set of Lipschitz maps
`φ : (0,1)^d → A`, i.e. `A` is the union of the images `φ ((0,1)^d)`.

This is the paper's Corollary 3.11 as the paper uses it: `dim` is Definition 3.7's dimension
(`dim S n A`), `(0,1)^d` is `unitCube d`, "a finite number of maps" is a `Finset` of maps, and the
parameterizing maps are taken to be *parameterizations in the sense of Definition 3.9* (definable,
mapping `(0,1)^d` into `A`, covering `A`) that are moreover Lipschitz; that is exactly what the
proof of Corollary 3.11 produces from Theorem 3.10's `p`-parameterization, so assuming it is
assuming Corollary 3.11 and nothing more. `dim S n A = (d : WithBot ℕ)` uses the convention
`dim ∅ = ⊥` (the paper's `−∞`).

This definition is *identical* to `ReparameterizationHypothesis` in
`CountingOMinimal/Section3.lean` (§3's statement of the same hypothesis), so at merge time
exactly one of the two copies is to be kept, in `Basic.lean`.

MERGE: this definition belongs in `CountingOMinimal/Basic.lean` (§3's vocabulary); it is
here so that Theorem 1.3's general form is statable.

Pila--Wilkie (Theorem 3.10) is **not** assumed anywhere in this development: this predicate is a
hypothesis of `theorem_1_3_ominimal` and of nothing else. -/
def ReparameterizationHypothesis (S : OMinStructure) : Prop :=
  ∀ (n d : ℕ) (A : Set (Space n)), S.Definable n A → Bornology.IsBounded A →
    dim S n A = (d : WithBot ℕ) → 0 < d →
      ∃ P : Finset (Space d → Space n), IsLipschitzParameterization S A P

/-! ## END MERGE: interface -/


/-- **Theorem 1.3**, general o-minimal form, unconditionally: let `S` be an o-minimal structure
containing the semialgebraic sets (Definition 1.2, `OMinStructure`), let `m` and `n` be positive
integers and let `Z ⊆ ℝ^{m+n}` be `S`-definable with bounded fibres.  Then there is `c_Z ∈ ℝ`,
depending only on `Z`, such that

`| |Z_T ∩ Λ| − Vol(Z_T)/det Λ | ≤ c_Z ∑_{j=0}^{n-1} V_j(Z_T)/(λ_1 ⋯ λ_j)`

for every lattice `Λ ⊆ ℝⁿ` and every `T ∈ ℝ^m`.

This is the paper's Theorem 1.3 with **no** reparameterization hypothesis: §3's cell decomposition,
§5 and §6 are proved unconditionally for an arbitrary `OMinStructure`, so Pila--Wilkie
(Theorem 3.10 / Corollary 3.11) is never needed.  The proof is §7:
`theorem_1_3_of_closed_fibres` applied to `theorem_1_3_closed_fibres`. -/
theorem theorem_1_3_unconditional {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (S : OMinStructure) (Z : Set (Space (m + n))) (hZ : S.Definable (m + n) Z)
    (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) :=
  theorem_1_3_of_closed_fibres S
    (fun hm hn Z hZ hbdd hcl => theorem_1_3_closed_fibres hm hn S Z hZ hbdd hcl)
    hm hn Z hZ hbdd

set_option linter.unusedVariables false in
/-- **Theorem 1.3**, general o-minimal form, with the reparameterization theorem
(Theorem 3.10 / Corollary 3.11) as an explicit hypothesis: let `S` be an o-minimal structure
containing the semialgebraic sets (Definition 1.2, `OMinStructure`), let `m` and `n` be positive
integers and let `Z ⊆ ℝ^{m+n}` be `S`-definable with bounded fibres. If every bounded definable
set of positive dimension is Lipschitz-parameterizable (`ReparameterizationHypothesis S`, i.e.
Corollary 3.11 for `S`), then there is `c_Z ∈ ℝ`, depending only on `Z`, such that

`| |Z_T ∩ Λ| − Vol(Z_T)/det Λ | ≤ c_Z ∑_{j=0}^{n-1} V_j(Z_T)/(λ_1 ⋯ λ_j)`

for every lattice `Λ ⊆ ℝⁿ` and every `T ∈ ℝ^m`.

The reparameterization hypothesis is **not used**: this is the paper's statement (where
Corollary 3.11 is a theorem), and it follows from `theorem_1_3_unconditional`.  It is kept so that
the file states exactly the paper's theorem, and so that a reader can see that nothing in the
development assumes Pila--Wilkie. -/
theorem theorem_1_3_ominimal {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (S : OMinStructure) (hreparam : ReparameterizationHypothesis S)
    (Z : Set (Space (m + n))) (hZ : S.Definable (m + n) Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) :=
  theorem_1_3_unconditional hm hn S Z hZ hbdd

/-- **Theorem 1.3, semialgebraic form, from one inhabitation hypothesis.**  This is
`theorem_1_3` with its only missing input made explicit: an o-minimal structure containing the
semialgebraic sets (Tarski--Seidenberg).  See `Theorem13/Semialgebraic.lean` for the passage (the
intersection of all o-minimal structures). -/
theorem theorem_1_3_of_nonempty_structure (h : Nonempty OMinStructure)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Z : Set (Space (m + n))) (hZ : IsSemialgebraic (m + n) Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) :=
  theorem_1_3_of_general_semialgebraic
    (fun hm hn S Z hZ hbdd => theorem_1_3_unconditional hm hn S Z hZ hbdd) h hm hn Z hZ hbdd

/-- **Theorem 1.3**, semialgebraic form (unconditional): let `m` and `n` be positive integers and
let `Z ⊆ ℝ^{m+n}` be a **semialgebraic** family (`IsSemialgebraic`, the paper's example (1) of an
o-minimal structure) whose fibres `Z_T = {x : (T, x) ∈ Z}` are bounded. Then there is a constant
`c_Z ∈ ℝ`, depending only on the family `Z`, such that for every lattice `Λ ⊆ ℝⁿ` and every
`T ∈ ℝ^m`

`| |Z_T ∩ Λ| − Vol(Z_T)/det Λ | ≤ c_Z ∑_{j=0}^{n-1} V_j(Z_T)/(λ_1 ⋯ λ_j)`,

where `V_j` is the sum of the `j`-dimensional volumes of the orthogonal projections of `Z_T` onto
the `j`-dimensional coordinate subspaces of `ℝⁿ`, `V_0 = 1`, `λ_i` are the successive minima of
`Λ` with respect to the zero-centred unit ball and the term for `j = 0` of the sum is `1`.

The quantifier order is part of the statement: `∃ c, ∀ Λ, ∀ T`, with `c` independent of the
lattice — the paper's constant depends only on `Z`. No o-minimality, reparameterization or
Pila--Wilkie hypothesis occurs: for a semialgebraic family these are theorems (§3, §5, §6), not
assumptions.

**Proof.**  The one input the reduction below needs is an `OMinStructure` containing the
semialgebraic sets.  It is supplied by `CountingOMinimal.semialgebraicStructure`
(`CountingOMinimal/Theorem13/SemialgebraicStructure.lean`), i.e. Definition 1.2 for
`Definable n A := IsSemialgebraic n A` — Tarski--Seidenberg (`isSemialgebraic_proj`) together with
o-minimality in dimension one (`exists_isUnionOfIntervals_of_isSemialgebraic`).  The passage from
that structure to this statement is `theorem_1_3_of_general_semialgebraic` (the intersection of all
o-minimal structures, `CountingOMinimal/Theorem13/Semialgebraic.lean`), as packaged by
`theorem_1_3_of_nonempty_structure` below. -/
theorem theorem_1_3 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Z : Set (Space (m + n))) (hZ : IsSemialgebraic (m + n) Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) :=
  -- `inferInstance` is `CountingOMinimal.semialgebraicStructure`
  theorem_1_3_of_nonempty_structure inferInstance hm hn Z hZ hbdd

end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.theorem_1_3_unconditional
#print axioms CountingOMinimal.theorem_1_3_ominimal
#print axioms CountingOMinimal.theorem_1_3_of_nonempty_structure
#print axioms CountingOMinimal.theorem_1_3
