# Minkowski's second theorem — where it stands, and how to finish it

Companion to [plan.md](plan.md) §5a and `CountingOMinimal/Section2/MinkowskiTransport.lean`.
Written 2026-12-06 after the two in-house geometry-of-numbers runs; every Mathlib name below was
checked against the pin (`v4.37.0-rc2`, Mathlib `0c200c9b`), not from memory.

## The target

```
theorem exists_minkowski_second (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n, (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol
```

Any `N₀` depending only on `n` is enough: the paper's `c_Z` absorbs it (§2's Lemma 2.2 then
carries `N_j` in place of `2^j / B_j`; see `Section2/Glue.lean`).

## What is proved

`Section2/MinkowskiTransport.lean`, all axiom-free and importable:

* the abstract `smSet`/`succMin` API in an arbitrary finite-dimensional real inner product space,
  with `succMin_mono`, `succMin_pos`, `succMin_le`, `exists_lt_succMin_add`;
* the rounding lemma `succMin_projLat_le`: for `0 ≠ x ∈ L`, `‖x‖ ≤ 11/10 λ₁(L)` and `j ≥ 1`,
  `λ_{j+1}(L) ≤ (4/3) λ_j(π_{x^⊥} L)` — and it needs no discreteness of `π(L)`;
* the transport to the interface: `subE n Λ`, `covol_subE`, and the bridge
  `succMin_subE : succMin (subE n Λ) (i+1) = Λ.successiveMin i`;
* the base cases (`n = 1` unconditional, `n = 0` normalisation) and
  `exists_minkowski_second_of_abs`, the assembly.

So the theorem is reduced to **three hypotheses about the projected lattice `projLat L y`**, in
the form in which `exists_minkowski_second` now states them:

| id | statement |
|---|---|
| `hdiscP` | `π(L)` is discrete, for `L` a `ZLattice` and `y` a shortest non-zero vector |
| `hspanP` | `span_ℝ (π(L)) = ⊤` in `y^⊥` |
| `hcovol` | `covolume L = ‖y‖ * covolume (comap (projLat L y) e.repr.symm)`, `e` an ONB of `y^⊥` |

The rest of this file is how to prove them.

## `hspanP` — the easy one

For any `Submodule ℤ E` with `y ∈ L`, `span_ℝ (π L) = π '' span_ℝ L` because `π` is `ℝ`-linear
(`Submodule.map_span`), and `π(E) = ⊤` in `y^⊥` whenever `y ≠ 0`. With `IsZLattice.span_top`,
this is immediate. Expect no difficulty; do it first.

## `hdiscP` — discreteness of the projection

Two routes, both standard.

**(a) Quotient.** `π(L) ≅ L / (L ∩ ℝy)` as topological groups, and every quotient of a discrete
group is discrete. Needs the quotient topology to be transported correctly; the cheapest form is
`Submodule.Quotient` machinery plus the fact that the map `L → π(L)` is open.

**(b) Direct, with the rounding adjustment.** Show `0` is isolated in `π(L)`: given `ε > 0`, if
`v ∈ L` has `0 < ‖π v‖ < ε`, replace `v` by `w = v - m y` with `m ∈ ℤ` chosen so that
`|⟨w, ŷ⟩| ≤ ‖y‖/2`. Then `‖w‖ ≤ ‖π v‖ + ‖y‖/2` is bounded, so `w` ranges over a bounded subset of
the discrete set `L`, which is finite (`Metric.finite_isBounded_inter_isClosed
DiscreteTopology.isDiscrete` — the pattern is in `ZLattice.setFinite_inter` and in
`CountingOMinimal.CasselsInduction.discreteTopology_of_forall_le`). If `‖π v‖ → 0` along a
sequence, some `w` recurs infinitely often, and then `π w = 0`, i.e. `w ∈ L ∩ ℝy = ℤy`, so
`π v = 0`. Hence `π(L)` has a gap at `0`.

Route (b) is closer to what is already formalised in this repository; `discreteTopology_of_forall_le`
in `Section2/CasselsInduction.lean` is the same statement in the `Space n` model with an explicit
lower bound `ρ`, and it can be adapted.

## `hcovol` — the determinant computation

This is the only real piece of work. The mathematics is three lines; the formalisation is the
extension of a primitive vector to a basis.

**Step 1 (the extension).** For `0 ≠ y ∈ L` primitive (`L ∩ ℝy = ℤy`),
`∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y`. Prime `y` is primitive: if
`z = c • y ∈ L` with `c ∈ ℝ`, round `c` to `m ∈ ℤ` with `|c - m| ≤ 1/2`; then `z - m y` has norm
`≤ ‖y‖/2 < ‖y‖`, hence is `0`, hence `c = m`. Two candidate proofs of the extension:

* *via the quotient*: `L / ℤy` is a finitely generated torsion-free `ℤ`-module, hence free
  (`Module.free_iff_isTorsionFree`); take a `ℤ`-basis `c`, lift to `zᵢ ∈ L`, and check that
  `(y, z₁, …, zₘ)` generates and is independent — generating because `x - Σ mᵢ zᵢ ∈ L ∩ ℝy`, via
  `Submodule.mem_span` and `Basis.ofRepr`-style assembly. **This is the step that resisted every
  attempt in the runs** (see `Section2/CovolumePartial.lean` and `covolume.md` in the swarm
  directory for the write-up).
* *via unimodular completion*: write `y` in an arbitrary `ℤ`-basis `c` of `L`; primitivity says
  the coordinate vector is primitive, and a primitive integer vector is the first column of a
  matrix in `GL_n(ℤ)`. This route additionally needs that `ℤ`-statement, which Mathlib does not
  appear to have.

**Step 2 (both covolumes as determinants).** With `b` from Step 1 and `b₀` the orthonormal basis
of `E` obtained by adjoining `ŷ = ‖y‖⁻¹ • y` to an ONB `e` of `y^⊥`:

```
ZLattice.covolume_eq_det_mul_measureReal (b : Basis ι ℤ L) (b₀ : Basis ι ℝ E) :
  covolume L μ = |b₀.det ((↑) ∘ b)| * μ.real (fundamentalDomain b₀)
```

and both fundamental-domain factors are `1` because the bases are orthonormal. Likewise for
`π(L)` with the ONB `e` of `y^⊥` and the `ℤ`-basis `π ∘ b` of the projected lattice.

**Step 3 (the block determinant).** In the basis `b₀ = (ŷ, e)`, the first column of
`b₀.det b` is `(‖y‖, 0, …, 0)` and the bottom-right block is the matrix of `π bᵢ` in `e`, so

```
|b₀.det b| = ‖y‖ * |det (bottom-right)|
```

by `Matrix.det_fromBlocks_zero₂₁` (`Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean:699`).
That is `hcovol`.

## Practical notes

* `lake env lean <file>` must be run **from the repository root**; from a subdirectory it resolves
  the system Mathlib and fails with `incompatible header`.
* Everything under `CountingOMinimal/Statement/` is `sorry`-ed on purpose and must not be imported
  by proofs; `CountingOMinimal/Section2/` is the proved layer, in the library
  `CountingOMinimal.Proofs` (see `lakefile.toml`).
* `covolume_div_covolume_eq_relIndex'` is available if an index-theoretic route turns out shorter
  than the determinant one.
* The sharp constant `2^n / B_n` was never obtained; nothing in the paper needs it, but if it is
  wanted, the "linear folding" argument (swarm direction d10) is the only route that claimed it,
  and it was never formalised.
