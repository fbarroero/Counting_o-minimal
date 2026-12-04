# Counting_o-minimal

Lean 4 formalization of

> F. Barroero, M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
> International Mathematics Research Notices 2014 (18), 4932–4957. doi:10.1093/imrn/rnt102

The main theorem (paper, Theorem 1.3): for a lattice `Λ ⊆ ℝ^n` and a definable family
`Z ⊆ ℝ^{m+n}` with bounded fibers, there is `c_Z ≥ 0` depending only on `Z` such that for
every `T`

    | |Z_T ∩ Λ| − Vol(Z_T)/det Λ |  ≤  c_Z · Σ_{j=0}^{n-1} V_j(Z_T) / (λ_1···λ_j),

with `λ_i` the successive minima of `Λ` and `V_j` the sum of the `j`-volumes of the
orthogonal projections onto the `j`-dimensional coordinate subspaces.

## Status

| what | state |
|---|---|
| Davenport's counting theorem (paper, Thm 1.1) | **proved**, `CountingOMinimal/Davenport/` |
| Davenport for an arbitrary lattice `Λ` (Lemma 2.1) | not started |
| the rest of the paper (§§2, 4–7) | not started |
| plan for the above, with sources | [docs/ingredients.md](docs/ingredients.md) |

## Davenport's theorem

`Davenport.abs_latticeCount_sub_volume_le`. For a compact `R ⊆ ι → ℝ` (`ι` finite,
`n = #ι`) satisfying Davenport's conditions I and II for `h`,

    |N(R) − V(R)| ≤ Σ_{m<n} h^{n−m} · V_m(R),

where `N(R) = latticeCount R`, `V(R) = volume.real R` and `V_m(R) = projVolume R m` is the
sum of the `m`-volumes of the projections of `R` onto the `m`-dimensional coordinate
subspaces. The paper's convention `V_0 = 1` is the variant
`Davenport.abs_latticeCount_sub_volume_le'`; a third form sums over proper subsets of the
coordinates. The convex case (`h = 1`) is `abs_latticeCount_sub_volume_le_of_convex`.

Davenport's conditions are `Davenport.Conditions h R`: `line` for condition (1), and
`proj_line` for condition (2), over the proper coordinate subspaces only, as in the paper.

`CountingOMinimal/Davenport/Convex.lean` ends with `#print axioms` for the four main
theorems, so a build reports their axiom sets and a `sorry` anywhere upstream would show up
there.

## Layout

    CountingOMinimal.lean             root module
    CountingOMinimal/Davenport/
      Defs.lean                       IsUnionOfIntervals, Conditions, latticeCount, projVolume
      OneDim.lean                     the counting measure of ℤ in ℝ; unions of ≤ h intervals
      Mixed.lean                      mixed measures (counting in A, Lebesgue in L)
      Main.lean                       Davenport's theorem
      Convex.lean                     the convex case, h = 1

## Toolchain

Lean and Mathlib `v4.37.0-rc2`, pinned in `lean-toolchain` and `lakefile.toml`.

## Building

    lake exe cache get
    lake build

CI (`.github/workflows/lean_action_ci.yml`) builds on every push and pull request, and
publishes API documentation to GitHub Pages — which requires Pages to be enabled with
"GitHub Actions" as the source in the repository settings; without that the documentation
step fails even when the build succeeds.

## Contributions

`master` is the default branch. Keep one mathematical topic per file, import the leaves from
`CountingOMinimal.lean`, and keep the import graph acyclic (`Defs → OneDim → Mixed → Main →
Convex`).

No license has been chosen yet.
