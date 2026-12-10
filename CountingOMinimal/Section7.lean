/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Basic
import CountingOMinimal.Section7.ClosedFibres
import CountingOMinimal.Section7.Reduction

/-!
# Barroero--Widmer, §7 "Proof of Theorem 1.3": the statement layer

Lean 4 statement layer for Section 7 of

* F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
  International Mathematical Research Notices 2014 (18), 4932--4957,

and its proofs.  Unlike the other statement files, this one imports its own proofs
(`Section7/ClosedFibres.lean`, `Section7/Reduction.lean`): §7's two steps are proved, in the
paper's generality, for an arbitrary o-minimal structure `S`.

**§7 contains no numbered statement.**  It is the three-step proof of Theorem 1.3, whose statement
is in `CountingOMinimal/Theorem13.lean`.  What this file records is the shape of the argument:

1. `theorem_1_3_closed_fibres` — the special case in which the fibres are closed
   (`Z_T = cl(Z_T)`): "By assumption, the fibers `Z_T` are also bounded, and so they are compact.
   Thanks to Lemma 4.1, we can apply Lemma 2.1 with a Davenport constant `h = M_Z` depending only
   on `Z`. Then we use Lemmas 2.2, 2.4, and Proposition 6.1 to bound `V_j(Ψ(Z_T))`, and this
   proves the estimate of Theorem 1.3 when `Z_T = cl(Z_T)`."
2. `theorem_1_3_of_closed_fibres` — the passage from that special case to the general one, via
   `C = {(T, x) : x ∈ cl(Z_T)}` and `B = {(T, x) : x ∈ bd(Z_T)}`: "From this special case of the
   theorem, we will deduce the general case."  The proof uses
   `||Λ ∩ Z_T| − |Λ ∩ cl(Z_T)|| ≤ |Λ ∩ bd(Z_T)|`, Lemma 3.15, Lemma 5.3 (`Vol(cl(Z_T)) =
   Vol(Z_T)` and `Vol(bd(Z_T)) = 0`) and Lemma 5.4 (`V_j(cl(Z_T)) = V_j(Z_T)`) — none of which is a
   hypothesis of the paper's theorem, so none of them is a hypothesis here either.

Both lemmas are marked `NOT NUMBERED IN THE PAPER`; they are auxiliary restatements of §7's proof
steps, not additional assertions about the paper's theorem.

**Generality.**  The paper's §7 is about a family definable in the o-minimal structure `S` fixed in
§1, so both lemmas are stated here for an arbitrary `S : OMinStructure` and `S.IsDefinableFamily Z`,
and proved in `Section7/`.  (An earlier version of this file stated them for `IsSemialgebraic`; that
form is a corollary once an o-minimal structure containing the semialgebraic sets is available,
which is Tarski--Seidenberg — see `Theorem13/Semialgebraic.lean`.)
-/

noncomputable section

open MeasureTheory Set

namespace CountingOMinimal

/-- **Theorem 1.3, closed-fibre case** (NOT NUMBERED IN THE PAPER: §7, first paragraph). For a
family `Z ⊆ ℝ^{m+n}` definable in the o-minimal structure `S`, with bounded fibres that are
moreover closed (`Z_T = cl(Z_T)` for every `T`, so that each `Z_T` is compact), the estimate of
Theorem 1.3 holds:

`∃ c, ∀ Λ, ∀ T, | |Z_T ∩ Λ| − Vol(Z_T)/det Λ | ≤ c ∑_{j=0}^{n-1} V_j(Z_T)/(λ_1 ⋯ λ_j)`.

In the paper this is the case in which Lemma 4.1 supplies a Davenport constant `h = M_Z`
depending only on `Z`, so that Lemma 2.1 applies uniformly in `T` and in the lattice. -/
theorem theorem_1_3_closed_fibres {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (S : OMinStructure) (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (hbdd : BoundedFibers Z) (hcl : ∀ T : Space m, closure (fiber Z T) = fiber Z T) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) :=
  theorem_1_3_closed_fibres_ominimal hm hn S Z hZ hbdd hcl

/-- **Theorem 1.3, reduction to the closed-fibre case** (NOT NUMBERED IN THE PAPER: §7, second and
third paragraphs). If the estimate of Theorem 1.3 holds for every family definable in `S` with
closed bounded fibres (`hclosed`, i.e. `theorem_1_3_closed_fibres` with its hypotheses), then it
holds for every family definable in `S` with bounded fibres.

This is the step "from this special case of the theorem, we will deduce the general case": apply
the closed case to `C = {(T, x) : x ∈ cl(Z_T)}` and to `B = {(T, x) : x ∈ bd(Z_T)}` — both
definable by Lemma 3.15 and both with closed bounded fibres — and combine the two estimates
with `||Λ ∩ Z_T| − |Λ ∩ cl(Z_T)|| ≤ |Λ ∩ bd(Z_T)|`, `Vol(cl(Z_T)) = Vol(Z_T)`, `Vol(bd(Z_T)) = 0`
(Lemma 5.3) and `V_j(cl(Z_T)) = V_j(Z_T)` (Lemma 5.4). -/
theorem theorem_1_3_of_closed_fibres (S : OMinStructure)
    (hclosed : ∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (Z : Set (Space (m + n))),
      S.IsDefinableFamily Z → BoundedFibers Z →
        (∀ T : Space m, closure (fiber Z T) = fiber Z T) →
        ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
          |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
            c * mainSum Λ (fiber Z T))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) :=
  theorem_1_3_of_closed_fibres_ominimal S hclosed hm hn Z hZ hbdd

end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.theorem_1_3_closed_fibres
#print axioms CountingOMinimal.theorem_1_3_of_closed_fibres
