# Audit of `CountingOMinimal/Section2/Cassels.lean` (commit 685d2c9, namespace `CountingOMinimal.Cassels`)

Verdict: **no discrepancies found**.  Nothing in the file needs changing, and the four points
below were checked (mechanically where stated).  Scripts: `Audit1.lean`, `Audit2.lean`,
`Audit3.lean` in this directory; run them with `ck.sh`.

## 1. The constant is sharp, `(i+1)` and not a growing `C_i`

Mechanically, from the elaborated type (`#check`/`#print`):

```
exists_zbasis_sharp : ∀ {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology ↥L],
  span ℝ ↑L = ⊤ → (∀ j < finrank ℝ E, (sMinSetA L (j+1)).Nonempty) →
  ∃ bs : Basis (Fin (finrank ℝ E)) ℤ L,
    ∀ i, ‖(bs i : E)‖ ≤ ((i.val : ℝ) + 1) * sMinA L (i.val + 1)

exists_cassels_basis : ∀ {n} (Λ : Lattice n),
  ∃ b : Basis (Fin n) ℝ (Space n),
    Λ.toSubmodule = span ℤ (range b) ∧ ∀ i, eucNorm (b i) ≤ ((i.val : ℝ) + 1) * Λ.successiveMin i
```

The last line is the *paper's proposition verbatim*: I re-elaborated the target type with only
interface names and applied the theorem to it (`Audit2.lean`, example (i)); it type-checks, so the
delivered theorem proves the target statement, constant included.

Where the sharpness comes from (read): `NextProp` conjunct 4 is
`‖v‖ ≤ dInf L (Vp b i) + ½ ∑_{j<i} ds b j`, with `ds b j = dst (Vp b j) (b j) = dInf L (Vp b j)`
conjunct 3.  In `norm_le_sharp` each `ds b l ≤ sMinA L (l+1) ≤ sMinA L (j+1)`, so the rounding
error is at most `½·j·λ_{j+1}`, giving `|b j| ≤ (1 + j/2) λ_{j+1} ≤ (j+1) λ_{j+1}`
(`Audit2.lean`, example (ii), is the arithmetic step).  The rounding error with `ds` instead of
`‖b‖` is Babai's bound `exists_close_sharp`, proved by induction on the flag with `dst_add_mem`,
`dst_smul`, `exists_dst_eq` and `exists_int_abs_sub_le_half`.  This is the step that a
covering-radius argument with `½∑‖b_j‖` cannot reproduce (that gives `(3/2)^i`).

## 2. `sMinA` vs `Lattice.successiveMin`: an equality of the defining sets

```
sMinSetA_transL_eq (n) (Λ) (i) : sMinSetA (transL n Λ) (i.val + 1) = successiveMinSet Λ i
sMinA_transL      (n) (Λ) (i) : sMinA (transL n Λ) (i.val + 1) = Λ.successiveMin i
```

The first is an equality of `Set ℝ` proved by `ext lam` with **both** implications, transporting
along `eucLE n : Space n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)` (linear equivalence + `norm_eucLE`,
`norm_eucLE_symm`).  So `sInf` is applied to literally the same set — there is no
comparability-only step, and neither direction alone is used: the equality is used as a whole in
`sMinA_transL`, whose proof is `rw [sMinA, sMinSetA_transL_eq]; rfl` (and `Lattice.successiveMin`
is `rfl`-equal to `sInf (successiveMinSet Λ i)` in `Foundation`).  The abstract theorem's
nonemptiness hypothesis `hne` is *discharged* by `hne_transL` (using `latticeBasis`), not assumed.

## 3. The basis really has `Λ.toSubmodule = span ℤ (range b)`

The saturation/primitivity step:

```
saturation : (∀ j < i, NextProp L b j (b j)) → (L : Set E) ∩ (Vp b i : Set E) = (Zp b i : Set E)
```

is a set equality, both inclusions proved.  The forward inclusion is the primitivity argument:
for `x ∈ L ∩ Vp (k+1)` write `x = y₁ + c • b k`, round `c` to `m : ℤ`, and note
`dst (Vp b k) (x - m • b k) = |c - m| · dInf L (Vp b k)` with `|c - m| ≤ 1/2`; since
`dInf L (Vp b k) > 0` (`dst_pos`, `b k ∉ Vp b k`) and `dInf ≤` that distance, `c = m ∈ ℤ`.  The
reverse inclusion is `Zp_le_of_prefix`.  In `exists_zbasis_sharp` this gives `↑L = ↑(Zp b n)` via
`Vp b n = ⊤` (`finrank_span_eq_card` + `eq_top_of_finrank_eq`), and the basis is `Basis.mk`.
At the paper level the `ℤ`-span identity is proved in two inclusions through `hspan_bs`,
`hrange` and `mem_transL`; I confirmed the resulting proposition against the target type (§1).

## 4. No hidden decidability, no extra axioms, no `sInf` over an empty set

* No `[DecidableEq]` binder occurs in the file (`grep DecidableEq` → only docstring lines); the
  elaborated types carry only `[NormedAddCommGroup] [InnerProductSpace ℝ] [FiniteDimensional]`
  and `[DiscreteTopology]`.
* `#print axioms` is exactly `[propext, Classical.choice, Quot.sound]` for all 16 declarations
  checked, including `exists_cassels_basis`, `exists_zbasis_sharp`, `saturation`,
  `sMinSetA_transL_eq`, `hne_transL`, `norm_le_sharp`, `exists_close_sharp`, `exists_next`,
  `transL_discrete`, `dInf_le`, `exists_reduced`, `exists_min_norm` (`Audit1.lean`, `Audit2.lean`).
* `sInf` risks: `dInf V` is an `sInf` over a set that is empty when `V ⊇ L`; it is only used with
  an explicit witness (`dInf_le` takes `x ∈ L`, `x ∉ V`), and `exists_next` first derives such a
  witness (`dInf`'s set is then nonempty, so its `le_csInf ⟨…⟩` is legitimate).  Every
  minimisation (`exists_next`, `exists_min_norm`) carries a nonemptiness hypothesis that is
  supplied upstream.  `sMinA k` is only used at `k = j+1 ≥ 1`, and its nonemptiness is the
  discharged `hne_transL`.  `Real.sInf_nonneg` is used only in the safe direction.
* `dst` is `Metric.infDist` to a subspace of a finite-dimensional space, i.e. to a closed set, and
  `exists_dst_eq` provides attainment.

## Non-issues noticed

* `exists_cassels_basis_relaxed` (the older `Ccoef`/`(3/2)^i` statement) is still in the file; it is
  superseded but true and harmless.
* `set_option maxHeartbeats 1000000` is a performance setting with no logical content.
