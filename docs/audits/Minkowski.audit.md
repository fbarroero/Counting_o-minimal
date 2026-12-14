# Referee audit of the landed Minkowski II files (m7)

> Historical record. The machine-check file and paths cited below (`.ultramath/…`, the
> `/workspace/…` checkout) belong to the environment the audit was run in and are not part of this
> repository; the audited results are now checked by `lake build` and the files' `#print axioms`.
> The audited files themselves (`Primitive.lean`, `ProjDisc.lean`, `PrimitiveOrbit.lean`, and
> `ProjLat.lean`, `Shortest.lean` named below) were deleted in `aa6e02c`, when the crude rounding
> path of §2 was retired; they remain in the git history.

**State audited:** `HEAD = ff2d009fb770e5a1984a515bc9a51b8e551ea7c4` ("Shortest vectors exist…"),
working tree clean. The three files audited are unchanged since their own commits
(`e7e3a0f`: `Primitive.lean`, `ProjDisc.lean`; `38cf221`: `PrimitiveOrbit.lean`); `ProjLat.lean`
unchanged since `2756ac7`.

**Machine checks:** `.ultramath/smxbrk5pb/m7/audit.lean` — every `example` in it is a check.
Reproduce with

```
cd /workspace/nucleus/work/projects/p-e3e0f8ad8f6041439be9d394ddd7a6fe/repo \
  && PATH=$PWD/.scratch/verify/toolchain/bin:$PATH lake env lean \
     $PWD/.ultramath/smxbrk5pb/m7/audit.lean
```

exit 0; output in `audit_log.txt`. Elaborated types in `chk_print.lean` / `m5types.txt` /
`types.txt`.

## Verdict: all four checks pass. No check fails.

1. **Statement fidelity — pass, with the discrepancies D1–D3 below.**
   `CountingOMinimal.PrimitiveOrbit.exists_zbasis_cons` is *definitionally equal* to the specified
   statement: `example : SpecN := CountingOMinimal.PrimitiveOrbit.exists_zbasis_cons` typechecks,
   where `SpecN` is the task's text with the forced `[NeZero (finrank ℝ E)]` after
   `[IsZLattice ℝ L]`. `CountingOMinimal.exists_zbasis_cons` *proves* `SpecN` (one-line
   derivation, needed only because of D2). In both elaborated types one reads
   `(L : Submodule ℤ E) [inst : DiscreteTopology ↥L] [IsZLattice ℝ L] {y : E}`,
   `y ∈ L → y ≠ 0 → (∀ z ∈ L, ∀ (c : ℝ), z = c • y → ∃ m, c = ↑m) → ∃ b, ↑(b 0) = y`, with
   `b : Basis (Fin (Module.finrank ℝ E)) ℤ L` — the primitivity hypothesis verbatim, the
   conclusion at index `Fin (finrank ℝ E)`, not the subtype form.
   `CountingOMinimal.hdiscP` has exactly the `hdiscP` hypothesis type of
   `ProjLat.exists_minkowski_second_of_disc_covol` (checked by supplying it there).
2. **The reduction is honest — pass, no discrepancy.** See D4.
3. **No hidden axioms — pass.** Each of `exists_zbasis_cons`, `exists_zbasis_cons'`,
   `PrimitiveOrbit.exists_zbasis_cons`, `PrimitiveOrbit.exists_zbasis_cons_of_pos`, `hdiscP`,
   `exists_minkowski_second_of_covol`, `span_projLat`, `norm_sq_decomp` (and, additionally,
   `discreteTopology_projLat`, `sqrt_three_div_two_mul_norm_le_of_mem_projLat`,
   `exists_shortest_norm`, `exists_shortest_of_isZLattice`) has
   `#print axioms` = `[propext, Classical.choice, Quot.sound]` exactly — no `sorryAx`, no
   `Lean.ofReduceBool`. `rg 'native_decide|sorry|^axiom'` over the three files finds nothing.
4. **The two proofs agree — pass, in the sense of interderivability, see D1.**
   `CountingOMinimal.exists_zbasis_cons'` (m5) proves
   `PrimitiveOrbit.exists_zbasis_cons_of_pos`'s statement and conversely (both machine-checked in
   `audit.lean`); neither is definitionally equal to the other.

## Discrepancies (none affects correctness)

**D1 — the two no-`NeZero` forms are different *types* (check 1 and 4).**
`Primitive.exists_zbasis_cons'` (Primitive.lean:161) concludes
`∃ b, ∀ h : 0 < finrank ℝ E, ((b ⟨0, h⟩ : L) : E) = y`, i.e. the dimension witness is quantified
*inside* the conclusion; `PrimitiveOrbit.exists_zbasis_cons_of_pos` (PrimitiveOrbit.lean:158)
takes `(hpos : 0 < finrank ℝ E)` as a hypothesis placed **before** `{y}`, concluding
`∃ b, (b ⟨0, hpos⟩ : E) = y`. These are not defeq (quantifier position), so a `#check`-diff or any
`exact`-style statement match between them fails even though each proves the other's statement.

**D2 — `NeZero` sits in a different position in the two files.** `Primitive.exists_zbasis_cons`
has `[NeZero (finrank ℝ E)]` *before* `(L : Submodule ℤ E)`; `PrimitiveOrbit.exists_zbasis_cons`
has it after `[IsZLattice ℝ L]`, i.e. exactly the position the task's binder order forces. Effect:
only m1's is defeq to the specified statement; m5's needs an application (instance synthesis
supplies it). Explicit `@`-applications and statement-equality checks must use the right spelling.

**D3 — easier `_subtype` variants are exported alongside.** `Primitive.exists_zbasis_cons_subtype`
and `PrimitiveOrbit.exists_zbasis_cons_subtype` state `∃ b, b 0 = ⟨y, hy⟩`, exactly the "different,
easier statement" the task warns about; `Primitive.exists_zbasis_cons_orthLat` states the same
conclusion at index `Fin (finrank ℝ ((ℝ∙y)ᗮ) + 1)`. Both `_subtype` variants are *derived from* the
real theorems, so nothing is circular, but the coordinator must cite `exists_zbasis_cons` /
`exists_zbasis_cons_of_pos`, never the `_subtype` names.

**D4 — check 2 is exact; recorded for completeness.** In the elaborated (`#check`) types, the
`hcovol` binder of `ProjDisc.exists_minkowski_second_of_covol` and of
`ProjLat.exists_minkowski_second_of_disc_covol` is **verbatim identical** (403 characters after
whitespace normalisation; same `EuclideanSpace ℝ (Fin (N + 2))`, same
`OrthonormalBasis (Fin (N + 1)) ℝ ↥(orthLat y)`, same `ZLattice.comap ℝ (projLat L y)
↑e.repr.symm.toLinearEquiv`), and the remaining tail
`(n : ℕ) (hn : 0 < n) : ∃ N₀, 0 < N₀ ∧ ∀ (Λ : Lattice n), ∏ i, Λ.successiveMin i ≤ N₀ * Λ.covol`
is verbatim identical. Mechanically: both theorems are assigned the type
`HCovol → ∀ (n : ℕ), 0 < n → Concl n` (`HCovol`, `Concl` transcribed), and
`exists_minkowski_second_of_disc_covol hdiscP` has exactly the type of
`exists_minkowski_second_of_covol`. So the only change is that `hdiscP` is discharged, by the
proved `hdiscP`.

## Two observations beyond the four checks

* The discreteness half is proved *stronger* than its statement: `discreteTopology_projLat` needs
  neither `[DiscreteTopology L]` nor `IsZLattice ℝ L`, and its constant is the sharp
  `(√3/2)‖y‖` (`sqrt_three_div_two_mul_norm_le_of_mem_projLat`), while `discreteTopology_projLat`
  uses radius `(√3/4)‖y‖` — still positive, and below the proved gap, so
  `DiscreteTopology.of_forall_le_dist` applies. The rounding input
  (`exists_int_norm_sub_proj_le_half`, via `abs_sub_round`) and the Pythagoras step
  (`norm_sq_decomp`) are used exactly as the blueprint says. The arithmetic is sound.
* The three audited files compile **from source** at the pin (`lake env lean
  CountingOMinimal/Section2/{Primitive,ProjDisc,PrimitiveOrbit}.lean`, each exit 0), their oleans
  are current, and the aggregator that then imported all three plus `Shortest.lean` elaborates,
  exit 0 — so `lake build` covers them. [The audit predates the reorganization, which deleted
  that aggregator; `lake build` now globs every module of the directory, so all three are
  compiled whether or not anything imports them.]
