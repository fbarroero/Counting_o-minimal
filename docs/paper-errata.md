# Errors found in Barroero–Widmer, *Counting Lattice Points and O-Minimal Structures*

Consolidated list, first written at commit `2207831`; the findings below are unchanged since.
Every paper item except the two Pila–Wilkie `sorry`s (`theorem_3_10`, `corollary_3_11`, in
`PilaWilkie.lean`) is formalized, and both forms of Theorem 1.3 — `theorem_1_3_unconditional` and
the semialgebraic `theorem_1_3` — are proved. This file separates what is wrong **in the
paper** from what was wrong **in our own statement layer**, because the two have been confused
in status reports before. Sources: the development log (removed from the tree in `d76d43c`; in the git
history as `docs/plan.md`) and the docstrings of `Section3.lean`, `Section5Sets.lean`, `Section5Area.lean`, `Section6.lean`.

## A. Statements that are false as printed

**A1. Definition 5.5 + Theorem 5.7 (Federer 3.2.27): the measurability hypothesis is missing.**
Definition 5.5 (§5, p. 4948) says `A` is `(H^j,j)`-rectifiable if countably many `j`-rectifiable
sets cover `A` up to an `H^j`-null set and `H^j(A) < ∞`. It does not require `A` to be
`H^j`-measurable, and the paper's cited source, Federer 3.2.14, does. Without it Theorem 5.7
(p. 4949) is false: for a Vitali set `V ⊆ ℝ` the diagonal `A = {(t,t) : t ∈ V}` is `1`-rectifiable
(the diagonal map is Lipschitz on the bounded set `V`), `H^1(A) = √2 · H^1(V) > 0`, while both
coordinate multiplicity functions are indicators of inner-null sets, so both integrals in the
statement are `0`. In Lean this is exactly the behaviour of `∫⁻` on a non-measurable function (the
inner integral). Repair: `theorem_5_7` now carries `(hAmeas : MeasurableSet A)`. Status: **both
halves are proved, and Theorem 5.7 is closed.** The upper half, which is the only half the paper
uses, with Federer's sharp constant `1` (`Section5/FedererSharp.lean`, independent proof with
constant `9` in `Section5/FedererMain.lean`); the lower half `(∑ a_I²)^{1/2} ≤ H^j(A)`
(`Section5/FedererLowerHalf.lean`, independent proof in `Extras/Alternatives/Section5/FedererLowerHalfAlternate.lean`);
and the real-valued assembly, including the finiteness `∑_I a_I(A) < ⊤` that `toReal` needs, in
`Section5/Theorem57.lean`. The same defect, machine
checked: `Extras/Counterexamples/Section5/CroftonCounterexample.lean` refutes the unrestricted coordinate Crofton bound
with a Vitali square. The diagonal witness for Theorem 5.7 itself is a paper argument recorded in
`Section5/FedererCrofton.lean`'s docstring, not a Lean theorem.

**A2. Proposition 5.2: `H^d(A) < ∞` is printed outside the boundedness clause.**
The paper's sentence (§5, p. 4947–4948) runs "if `dim A = d` and `A` is bounded, then `A` is
`j`-Hausdorff measurable for every `j` with `d ≤ j ≤ n`. Finally, `H^d(A) < ∞` and `H^j(A) = 0`
for `j > d`." Read literally, the finiteness is asserted with no boundedness, which is false:
`A = ℝ × {0} ⊆ ℝ²` is semialgebraic of dimension `1` and `H^1(A) = ∞`. The repair (`Bornology.IsBounded
A → H n d A < ⊤`) keeps the hypothesis the paper's own proof reference carries, so this is a
scope slip in the printing rather than a false theorem. Not machine-checked as a refutation; the
unbounded line is the witness in the docstring.

**A3. Definition 5.5's `j`-rectifiable is degenerate.** "There exists a Lipschitz function mapping
some bounded subset of `ℝ^j` onto `A`" puts no measurability on the domain or on the map, so
*every* bounded set is `j`-rectifiable in its own dimension. Machine-checked:
`isJRectifiable_of_isBounded` (`Extras/Counterexamples/Section5/CroftonCounterexample.lean`). This is what makes A1
possible and is why `(H^j,j)`-rectifiability, not `j`-rectifiability, is the notion with content.
No repair is needed for the paper's use of it, but the definition as printed is vacuous where it is
first applied.

## B. Proof-level findings

**B1. Theorem 5.7's lower bound is cited, not proved.** `(Σ_{|I|=j} a_I(A)²)^{1/2} ≤ H^j(A)` is
part of the quoted Federer theorem and the paper never uses it; the paper cites it rather than
deriving it. It is now formalized here (`Section5/FedererLowerHalf.lean`), so this is a
gap in the paper's exposition only, not in what it proves.

**B2. Federer's affine reduction cannot be run by "pick the dominant minor and invert".** A nonzero
Jacobian determinant, or a constant-sign nonzero minor, does **not** give injectivity of the
coordinate projection: the rational Joukowski map on `(3/4,7/8) × (-2/3,2/3)` is definable in every
o-minimal structure, `C¹`, of bounded image, has Jacobian `> 0` everywhere, and yet
`G(4/5,3/5) = G(4/5,-3/5) = (8/5,0)` (`Extras/Counterexamples/Section5/MinorObstruction.lean`, machine-checked). The
dominant-minor route therefore needs finite-sheeted or local charts; this is the shape of the gap
the paper's citation hides, not an error in a printed statement.

**B3. Counting components on a cell is not locally constant.** The step "normal heights ⇒ the fibre
count is locally constant" is false: `A = {xy = 1}` has an empty fibre at `x = 0` and one point in
nearby fibres, and every box around `(0,t)`, `t ≠ 0`, misses `A`. Recorded as
`IntervalLayer` false. A route obstruction, machine-checked where it
matters, not a paper statement.

**B4. Refining a decomposition by intersecting cells is not available.** The intersection of two
cells need not be a cell: `graphId` and `graphSq` meet in `{(0,0),(1,1)}`
(`Extras/Counterexamples/Section3/CellIntersect.lean`). Again a route obstruction.

**B5. Pila–Wilkie is not needed for Theorem 1.3.** The paper proves Proposition 5.6 by Corollary
3.11 (reparameterization). The same proposition, and with it Theorem 1.3, is proved here from cell
decomposition and Sard nullity alone (`Section5/CompleteFinitenessGeneral.lean`,
`proposition_5_6_unconditional`). A strengthening of the paper, not an error in it; Theorem 3.10 /
Corollary 3.11 remain unformalized and nothing cites them.

**B6. §6's (6.3) needs Proposition 6.1's boundedness.** Lemma 6.2 as printed is stated after
boundedness of the fibres is assumed for the whole of §6, so the paper is consistent; but the
statement on its own is false for the paper's construction. On `badCurve = {0 < x < 1, xy = 1}`
one has `V'_1 = 1`, while every `Z'` satisfying the paper's two identities has `H¹ = ⊤` on every
rotated fibre and `orthSupH` uses `.toReal`, so (6.3) demands `1 ≤ 0`
(`Extras/Counterexamples/Section6/Counterexample.lean`, machine-checked). Our layer had dropped the hypothesis; the
repaired statement carries `BoundedFibers Z`, which is the paper's own hypothesis in force there.

## C. Typos and wording

- **"without loosing the Lipschitz condition"** (proof of Proposition 5.6, §5, p. 4948): read
  "losing".
- **Definition 5.5, "whose union is `H^j`-almost `A`"** (§5, p. 4948): garbled; the meaning is
  "whose union equals `A` up to an `H^j`-null set".
- **Lemma 3.8(iv), "if `f` is bijective, then `dim A = dim B`"** (p. 4944): no `n, k ≥ 1`. In the
  paper's own convention this is harmless, `ℝ⁰` never arises and a point has dimension `0`. In our
  interface `dim S 0 A = ⊥` for every `A ⊆ Space 0` (there are no cells at `0`), so the Lean
  statement needs `0 < n`, `0 < k`, and without them it is false
  (`lemma_3_8_iv_false`, `Section3/DimCell.lean`, machine-checked). A printing slip at most; the
  repair is ours.
- Not a typo, checked and retracted: `IsCell.ivl` does carry the paper's `C_∞(X)` continuity
  (`Basic.lean`); the earlier claim that it did not was a stale plan entry.

## D. Our own defects, not the paper's

For the record, since these have been reported as "paper errors" by mistake:
`eucOpNorm` was the `sSup` of an upward-closed set, hence identically `0`, making Lemma 5.1 false as
formalized (repaired to the `sInf`, the operator norm); the sup-norm vs
Euclidean operator-norm confusion in Lemma 5.1's statement; `Nat.card` instead of
`ENat.card (ConnectedComponents …)` in Corollary 3.13; `definable_snoc` duplicating
`definable_cons`; `IsCell`'s base case restricted to finite endpoints instead of `EReal`;
`IsCell.graph` asking definability over all of `ℝⁿ` instead of the base cell; `invFun` instead of
`invFunOn` in Lemma 3.8(iii); a spurious `hconst` in (6.3); Lemma 6.2 without `BoundedFibers`
(B6). Separately, Lemma 2.2's sharp constant `2^j/B_j` was a limit of our *route* (the rounding
induction cannot reach it, §5p), not of the paper; it is proved, with the paper's constant, by
Davenport's folding argument.

## E. Nothing found

No error was found in §2 (Lemmas 2.1, 2.2, 2.4, Cassels' Lemma 8, Minkowski's second theorem), §3
(Lemma 3.1, 3.4, 3.8 (i)–(iii), 3.15, Propositions 3.12, 3.14, Theorem 3.6 in both forms, Corollary
3.13), §4 (Lemma 4.1), §6 (Proposition 6.1), §7, or Theorem 1.3. Those are formalized as printed,
modulo the normalisation constant `hconst` and the fidelity notes in the statement files.
Pila–Wilkie (Theorem 3.10, Corollary 3.11) is not formalized, so there is no verdict on it.
