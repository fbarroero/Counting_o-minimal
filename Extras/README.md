# Extras

Everything the project proved that the paper's proof does not use. The root module
`CountingOMinimal` imports none of these files, and nothing in `CountingOMinimal/` imports them;
they may import `CountingOMinimal/`. They are built by `lake build` (library `Extras`, glob
`Extras.+`) and checked by `scripts/CheckAxioms.lean` like the rest of the tree, so none of them
contains a `sorry`. `lake build CountingOMinimal` skips them.

Each file keeps the section subfolder it had under `CountingOMinimal/` before the split
(2026-12-13), so `Extras/Supplements/Section5/CurveCrofton.lean` was
`CountingOMinimal/Section5/CurveCrofton.lean`; `git log --follow` shows its history.

| Folder | Files | What it holds |
|---|---|---|
| `Counterexamples/` | 9 | Statements and proof routes shown false: the intersection of two cells need not be a cell, the unrestricted coordinate Crofton bound, the real-valued §6 formulation, the `*Obstruction` files on routes that cannot work. Several back entries of `docs/paper-errata.md`. |
| `Alternatives/` | 11 | Independent second proofs of results that `CountingOMinimal/` proves: Cassels' Lemma 8 (two proofs), Lemma 4.1 by the paper's own route, Lemma 5.8 through Federer, the lower half of Theorem 5.7, Proposition 5.6, planar `H²`-finiteness, graphs over a band, the singular locus, the C¹ density, the positive-target cell-image bound. |
| `Checks/` | 4 | Referee and audit files that restate a main statement by hand and recheck it: §2's exported statements, Cassels' statement, Proposition 5.2, Lemma 5.8. |
| `Supplements/` | 54 | Further and partial results and superseded routes: Minkowski II's lower bound and Minkowski's first theorem, Lemma 5.8 for `j = 1` and `j = 2`, surfaces in `ℝ³`, Crofton variants, the earlier conditional assembly of §6, the local-boundedness machinery of §3. |

Some of these files restate declarations of others under the same names (for example
`isOpenMap_coordMap` in `Alternatives/Section5/CompleteFinitenessAlternate.lean` and
`CountingOMinimal/Section5/CompleteFinitenessGeneral.lean`), so not every module can be imported
into one file together; each builds on its own.
