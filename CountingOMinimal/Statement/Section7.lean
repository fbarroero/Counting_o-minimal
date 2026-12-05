import CountingOMinimal.Statement.Basic

/-!
# Barroero--Widmer, §7 "Proof of Theorem 1.3": the statement layer

Lean 4 statement layer for Section 7 of

* F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
  International Mathematics Research Notices 2014 (18), 4932--4957.

**§7 contains no numbered statement.** It is the three-step proof of Theorem 1.3, whose statement
is in `CountingOMinimal/Statement/Theorem13.lean` (`theorem_1_3` for a semialgebraic family,
`theorem_1_3_ominimal` for the general o-minimal form). What this file records is the shape of the
argument, as the two lemmas below, so that the proof work of S4 has the reduction pinned down:

1. `theorem_1_3_closed_fibres` — the special case in which the fibres are closed
   (`Z_T = cl(Z_T)`): "By assumption, the fibers `Z_T` are also bounded, and so they are compact.
   Thanks to Lemma 4.1, we can apply Lemma 2.1 with a Davenport constant `h = M_Z` depending only
   on `Z`. Then we use Lemmas 2.2, 2.4, and Proposition 6.1 to bound `V_j(Ψ(Z_T))`, and this
   proves the estimate of Theorem 1.3 when `Z_T = cl(Z_T)`."
2. `theorem_1_3_of_closed_fibres` — the passage from that special case to the general one, via
   `C = {(T, x) : x ∈ cl(Z_T)}` and `B = {(T, x) : x ∈ bd(Z_T)}`: "From this special case of the
   theorem, we will deduce the general case." The proof uses `||Λ ∩ Z_T| − |Λ ∩ cl(Z_T)|| ≤
   |Λ ∩ bd(Z_T)|`, Lemma 3.15 (both families are definable), Lemma 5.3 (`Vol(cl(Z_T)) = Vol(Z_T)`
   and `Vol(bd(Z_T)) = 0`) and Lemma 5.4 (`V_j(cl(Z_T)) = V_j(Z_T)`) — none of which is a
   hypothesis of the paper's theorem, so none of them is a hypothesis here either: they are
   numbered results of §§3 and 5, whose statements are in `Section3.lean` and `Section5*.lean`.

Both lemmas are marked `NOT NUMBERED IN THE PAPER`; they are auxiliary restatements of §7's proof
steps, not additional assertions about the paper's theorem.
-/

noncomputable section

open MeasureTheory Set

namespace CountingOMinimal

/-- **Theorem 1.3, closed-fibre case** (NOT NUMBERED IN THE PAPER: §7, first paragraph). For a
semialgebraic family `Z ⊆ ℝ^{m+n}` with bounded fibres that are moreover closed (`Z_T = cl(Z_T)`
for every `T`, so that each `Z_T` is compact), the estimate of Theorem 1.3 holds:

`∃ c, ∀ Λ, ∀ T, | |Z_T ∩ Λ| − Vol(Z_T)/det Λ | ≤ c ∑_{j=0}^{n-1} V_j(Z_T)/(λ_1 ⋯ λ_j)`.

In the paper this is the case in which Lemma 4.1 supplies a Davenport constant `h = M_Z`
depending only on `Z`, so that Lemma 2.1 applies uniformly in `T` and in the lattice. -/
theorem theorem_1_3_closed_fibres {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Z : Set (Space (m + n))) (hZ : IsSemialgebraic (m + n) Z) (hbdd : BoundedFibers Z)
    (hcl : ∀ T : Space m, closure (fiber Z T) = fiber Z T) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) := by
  sorry

/-- **Theorem 1.3, reduction to the closed-fibre case** (NOT NUMBERED IN THE PAPER: §7, second and
third paragraphs). If the estimate of Theorem 1.3 holds for every semialgebraic family with closed
fibres (`hclosed`, i.e. `theorem_1_3_closed_fibres` with its hypotheses), then it holds for every
semialgebraic family with bounded fibres.

This is the step "from this special case of the theorem, we will deduce the general case": apply
the closed case to `C = {(T, x) : x ∈ cl(Z_T)}` and to `B = {(T, x) : x ∈ bd(Z_T)}` — both
semialgebraic by Lemma 3.15 and both with closed bounded fibres — and combine the two estimates
with `||Λ ∩ Z_T| − |Λ ∩ cl(Z_T)|| ≤ |Λ ∩ bd(Z_T)|`, `Vol(cl(Z_T)) = Vol(Z_T)`, `Vol(bd(Z_T)) = 0`
(Lemma 5.3) and `V_j(cl(Z_T)) = V_j(Z_T)` (Lemma 5.4). -/
theorem theorem_1_3_of_closed_fibres
    (hclosed : ∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (Z : Set (Space (m + n))),
      IsSemialgebraic (m + n) Z → BoundedFibers Z →
        (∀ T : Space m, closure (fiber Z T) = fiber Z T) →
        ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
          |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
            c * mainSum Λ (fiber Z T))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : IsSemialgebraic (m + n) Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) := by
  sorry

end CountingOMinimal
