/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: coordinate choice for curves — the M-cell decomposition in the case of index one

Paper context: §5, Proposition 5.6, through `Section5/MCellDecomposition.lean` and
`Section5/MCellArcs.lean`.  The only input left on the `M`-cell route is the finite
coordinate-choice decomposition (`FinitePermutedMCellChartsFromTwo`, FVR Theorem 3.8).  This file
machine-checks that mechanism in the one-dimensional case, with no regularity hypothesis:

* `dist_le_dist_of_one_le_deriv`, `dist_le_dist_of_deriv_le_neg_one`, and
  `lipschitzOnWith_invFunOn_of_dist_le_dist` — if a differentiable `f` on an interval has
  `f' ≥ 1` (or `f' ≤ -1`), it expands distances, so its inverse is 1-Lipschitz;
* `isPermutedBoundedLipschitzCellPiece_realGraph_of_one_le_deriv` (and the `≤ -1` and *bounded*
  variants) — a graph branch with `f' ≥ 1` (or `≤ -1`) is a bounded Lipschitz cell up to the planar
  coordinate swap, its base being the range interval;
* `isBoundedLipschitzCell_realGraph_of_nnnorm_deriv_le` — a graph branch with `‖f'‖ ≤ 1` is a
  Lipschitz cell directly;
* **`finitePermutedBoundedLipschitzCellCover_realGraph_of_isBounded`** — for a definable
  `f : ℝ → ℝ` and `a < b`, if the graph of `f` over `(a,b)` is bounded then it has a finite exact
  cover by permuted bounded Lipschitz cells.  **No regularity hypothesis on `f`**: the proof refines
  by the definable sets `{-1 ≤ f' ≤ 1}`, `{1 ≤ f'}` and `{f' ≤ -1}`, treating the finite set of
  non-differentiability points separately;
* `finitePermutedBoundedLipschitzCellCover_cell_two_of_index_le_one` — every bounded planar cell of
  intrinsic index `≤ 1`; and `finitePermutedBoundedLipschitzCellCover_of_dim_le_one_two`,
  `isHJRctifiable_of_dim_le_one_two` — every bounded definable planar set of dimension `≤ 1` is
  `(H¹,1)`-rectifiable, independently of `Section5/DimensionOne.lean`.

The mechanism — split by the derivative, keep the graph where it is Lipschitz, swap coordinates
where it is not — is exactly what the general decomposition needs.

Not proved here: index `≥ 2`, ambient `n ≥ 3`.

Provenance: swarm `smxelpo2m`, member m7; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section3.DerivDefinable
import CountingOMinimal.Section5.MCellDecomposition
/-
# Coordinate choice for bounded definable scalar graphs and planar low indices

The permanent remaining geometry on the M-cell route is a finite coordinate-change
decomposition.  This file proves it completely for the scalar-to-plane case, then
uses cell decomposition to obtain the planar intrinsic-index `≤ 1` base case.

Main results, all in `CountingOMinimal.MCellCoordinateChoice`:

* `finitePermutedBoundedLipschitzCellCover_realGraph_of_isBounded`: a bounded
  definable graph `OneDim.realGraph f (Ioo a b)` has a finite exact cover by
  bounded Lipschitz cells, each after a coordinate isometry.  There is no
  regularity hypothesis on `f`.
* `finitePermutedBoundedLipschitzCellCover_graph_interval_cell` and
  `finitePermutedBoundedLipschitzCellCover_cell_two_of_index_le_one`: the same
  conclusion for a bounded graph cell over an `EReal` interval and for every
  bounded planar cell of intrinsic index at most one.
* `finitePermutedBoundedLipschitzCellCover_of_dim_le_one_two`: the same for an
  arbitrary bounded definable planar set of geometric dimension at most one.

On a small-derivative interval the original graph is Lipschitz.  If `f' ≥ 1`
or `f' ≤ -1`, the mean-value theorem gives a one-sided chord estimate, so
`invFunOn` is 1-Lipschitz on the range and the planar swap turns the inverse
graph back into the original graph.  The range is the open interval between its
infimum and supremum; no endpoint continuity is needed.  A common one-variable
cell decomposition adapted to the two derivative loci and the finite
nondifferentiability locus supplies finitely many branches.

The full higher-dimensional coordinate-choice theorem is not proved here: in
particular, index-two planar graphs and cells in `Space n` for `n ≥ 3` remain
outside the scope.  Only the permitted classical axioms occur in the printed
axiom lists below.
-/


namespace CountingOMinimal
namespace MCellCoordinateChoice

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- A derivative lower bound on a convex real set makes the map expand all
chord lengths.  Only differentiability on the interior is needed. -/
theorem dist_le_dist_of_one_le_deriv {f : ℝ → ℝ} {D : Set ℝ}
    (hD : Convex ℝ D) (hf : ContinuousOn f D)
    (hfd : DifferentiableOn ℝ f (interior D))
    (hderiv : ∀ x ∈ interior D, 1 ≤ deriv f x)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    dist x y ≤ dist (f x) (f y) := by
  have hexpand : ∀ u ∈ D, ∀ v ∈ D, u ≤ v → dist u v ≤ dist (f u) (f v) := by
    intro u hu v hv huv
    have h := hD.mul_sub_le_image_sub_of_le_deriv hf hfd hderiv u hu v hv huv
    rw [one_mul] at h
    have huv' : 0 ≤ v - u := sub_nonneg.mpr huv
    have hfuv : 0 ≤ f v - f u := huv'.trans h
    rwa [Real.dist_eq, Real.dist_eq, abs_sub_comm u v,
      abs_sub_comm (f u) (f v), abs_of_nonneg huv', abs_of_nonneg hfuv]
  rcases le_total x y with hxy | hyx
  · exact hexpand x hx y hy hxy
  · rw [dist_comm x y, dist_comm (f x) (f y)]
    exact hexpand y hy x hx hyx

/-- The same expansion conclusion for derivative at most `-1`. -/
theorem dist_le_dist_of_deriv_le_neg_one {f : ℝ → ℝ} {D : Set ℝ}
    (hD : Convex ℝ D) (hf : ContinuousOn f D)
    (hfd : DifferentiableOn ℝ f (interior D))
    (hderiv : ∀ x ∈ interior D, deriv f x ≤ -1)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    dist x y ≤ dist (f x) (f y) := by
  have h := dist_le_dist_of_one_le_deriv (f := fun t => -f t) hD hf.neg hfd.neg
    (fun z hz => by rw [deriv.fun_neg]; linarith [hderiv z hz]) hx hy
  simpa only [dist_neg_neg] using h

/-- Abstract inverse estimate: a chord-expanding map has a `1`-Lipschitz
inverse on its image.  No regularity of the inverse is assumed. -/
theorem lipschitzOnWith_invFunOn_of_dist_le_dist {f : ℝ → ℝ} {D : Set ℝ}
    (hexpand : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ dist (f x) (f y)) :
    LipschitzOnWith 1 (invFunOn f D) (f '' D) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hgu : invFunOn f D u ∈ D := invFunOn_mem hu
  have hgv : invFunOn f D v ∈ D := invFunOn_mem hv
  have hfu : f (invFunOn f D u) = u := invFunOn_eq hu
  have hfv : f (invFunOn f D v) = v := invFunOn_eq hv
  have h := hexpand _ hgu _ hgv
  rw [hfu, hfv] at h
  simpa using h

/-- On a convex set, derivative at least one gives a `1`-Lipschitz inverse
on the image. -/
theorem lipschitzOnWith_invFunOn_of_one_le_deriv {f : ℝ → ℝ} {D : Set ℝ}
    (hD : Convex ℝ D) (hf : ContinuousOn f D)
    (hfd : DifferentiableOn ℝ f (interior D))
    (hderiv : ∀ x ∈ interior D, 1 ≤ deriv f x) :
    LipschitzOnWith 1 (invFunOn f D) (f '' D) :=
  lipschitzOnWith_invFunOn_of_dist_le_dist fun _ hx _ hy =>
    dist_le_dist_of_one_le_deriv hD hf hfd hderiv hx hy

/-- On a convex set, derivative at most minus one gives a `1`-Lipschitz
inverse on the image. -/
theorem lipschitzOnWith_invFunOn_of_deriv_le_neg_one {f : ℝ → ℝ} {D : Set ℝ}
    (hD : Convex ℝ D) (hf : ContinuousOn f D)
    (hfd : DifferentiableOn ℝ f (interior D))
    (hderiv : ∀ x ∈ interior D, deriv f x ≤ -1) :
    LipschitzOnWith 1 (invFunOn f D) (f '' D) :=
  lipschitzOnWith_invFunOn_of_dist_le_dist fun _ hx _ hy =>
    dist_le_dist_of_deriv_le_neg_one hD hf hfd hderiv hx hy

/-- Swapping the two planar coordinates. -/
def planarSwap : Space 2 ≃ᵢ Space 2 :=
  spacePermIsometry (Equiv.swap 0 1)

@[simp] theorem planarSwap_apply (x : Space 2) :
    planarSwap x = ![x 1, x 0] := by
  funext i
  fin_cases i <;> simp [planarSwap, spacePermIsometry]



/-- Every ordinary bounded Lipschitz cell is a permuted piece with the identity
coordinate change. -/
theorem IsBoundedLipschitzCell.toPermutedPiece {n d D : ℕ} {C : Set (Space n)}
    (hC : IsBoundedLipschitzCell n C d) (hd : d ≤ D) :
    IsPermutedBoundedLipschitzCellPiece C D :=
  ⟨d, C, IsometryEquiv.refl _, hd, hC, by
    change C = id '' C
    exact (Set.image_id C).symm⟩


/-- Weaken the target index of a permuted bounded Lipschitz-cell piece. -/
theorem IsPermutedBoundedLipschitzCellPiece.mono {n d D : ℕ} {A : Set (Space n)}
    (hA : IsPermutedBoundedLipschitzCellPiece A d) (hd : d ≤ D) :
    IsPermutedBoundedLipschitzCellPiece A D := by
  obtain ⟨e, C, σ, hed, hC, rfl⟩ := hA
  exact ⟨e, C, σ, hed.trans hd, hC, rfl⟩

/-- Weaken the target index of every member of a finite permuted cover. -/
theorem FinitePermutedBoundedLipschitzCellCover.mono {n d D : ℕ} {A : Set (Space n)}
    (hA : FinitePermutedBoundedLipschitzCellCover A d) (hd : d ≤ D) :
    FinitePermutedBoundedLipschitzCellCover A D := by
  obtain ⟨T, hTf, hAT, hT⟩ := hA
  exact ⟨T, hTf, hAT, fun B hB => IsPermutedBoundedLipschitzCellPiece.mono (hT B hB) hd⟩

/-- The graph over a real interval, written in the `Space 1` form required by
`IsBoundedLipschitzCell.graph`. -/
theorem realGraph_eq_spaceOne_graph (g : ℝ → ℝ) (c d : ℝ) :
    OneDim.realGraph g (Ioo c d) =
      {p : Space 2 | init p ∈ {x : Space 1 | c < x 0 ∧ x 0 < d} ∧
        lastCoord p = g (init p 0)} := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, rfl⟩
  · intro hp
    refine ⟨p 0, hp.1, ?_⟩
    funext i
    fin_cases i
    · rfl
    · exact hp.2.symm

/-- A graph and its inverse graph are exchanged by the planar coordinate
swap. -/
theorem realGraph_eq_planarSwap_inverse {f g : ℝ → ℝ} {I J : Set ℝ}
    (hIJ : MapsTo f I J) (hJI : MapsTo g J I)
    (hleft : LeftInvOn g f I) (hright : RightInvOn g f J) :
    OneDim.realGraph f I = planarSwap '' OneDim.realGraph g J := by
  ext p
  constructor
  · rintro ⟨x, hxI, rfl⟩
    refine ⟨![f x, x], ⟨f x, hIJ hxI, ?_⟩, ?_⟩
    · funext i
      fin_cases i
      · rfl
      · exact hleft hxI
    · rw [planarSwap_apply]
      funext i
      fin_cases i <;> rfl
  · rintro ⟨q, ⟨y, hyJ, rfl⟩, rfl⟩
    refine ⟨g y, hJI hyJ, ?_⟩
    rw [planarSwap_apply]
    funext i
    fin_cases i
    · rfl
    · exact hright hyJ

/-- Package an inverse Lipschitz graph as a bounded Lipschitz cell, precomposed
with the coordinate swap. -/
theorem isPermutedBoundedLipschitzCellPiece_realGraph_of_inverse
    {f g : ℝ → ℝ} {a b c d : ℝ} (hcd : c < d)
    (hIJ : MapsTo f (Ioo a b) (Ioo c d)) (hJI : MapsTo g (Ioo c d) (Ioo a b))
    (hleft : LeftInvOn g f (Ioo a b)) (hright : RightInvOn g f (Ioo c d))
    (hg : LipschitzOnWith 1 (fun x : Space 1 => g (x 0))
      {x : Space 1 | c < x 0 ∧ x 0 < d}) :
    IsPermutedBoundedLipschitzCellPiece (OneDim.realGraph f (Ioo a b)) 1 := by
  let X : Set (Space 1) := {x | c < x 0 ∧ x 0 < d}
  let G : Space 1 → ℝ := fun x => g (x 0)
  have hcell : IsBoundedLipschitzCell 2 (OneDim.realGraph g (Ioo c d)) 1 := by
    rw [realGraph_eq_spaceOne_graph]
    exact IsBoundedLipschitzCell.graph (IsBoundedLipschitzCell.interval c d hcd) hg
  refine ⟨1, OneDim.realGraph g (Ioo c d), planarSwap, le_rfl, hcell, ?_⟩
  exact realGraph_eq_planarSwap_inverse hIJ hJI hleft hright




/-- A graph over one real point is an index-zero bounded Lipschitz cell. -/
theorem isBoundedLipschitzCell_realGraph_singleton (f : ℝ → ℝ) (r : ℝ) :
    IsBoundedLipschitzCell 2 (OneDim.realGraph f {r}) 0 := by
  have hcell : IsBoundedLipschitzCell 2
      {p : Space 2 | init p ∈ {x : Space 1 | x 0 = r} ∧
        lastCoord p = (fun _ : Space 1 => f r) (init p)} 0 :=
    IsBoundedLipschitzCell.graph (IsBoundedLipschitzCell.point r)
      (LipschitzWith.const (f r)).lipschitzOnWith
  have hset : OneDim.realGraph f {r} =
      {p : Space 2 | init p ∈ {x : Space 1 | x 0 = r} ∧
        lastCoord p = (fun _ : Space 1 => f r) (init p)} := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_singleton_iff] at hx
      subst x
      exact ⟨rfl, rfl⟩
    · intro hp
      refine ⟨r, rfl, ?_⟩
      funext i
      fin_cases i
      · exact hp.1.symm
      · exact hp.2.symm
  rw [hset]
  exact hcell

/-- A scalar Lipschitz graph on a bounded open real interval is a bounded
Lipschitz cell, without any coordinate permutation. -/
theorem isBoundedLipschitzCell_realGraph_of_lipschitzOnWith
    {f : ℝ → ℝ} {a b : ℝ} {K : NNReal} (hab : a < b)
    (hf : LipschitzOnWith K f (Ioo a b)) :
    IsBoundedLipschitzCell 2 (OneDim.realGraph f (Ioo a b)) 1 := by
  have hG : LipschitzOnWith K (fun x : Space 1 => f (x 0))
      {x : Space 1 | a < x 0 ∧ x 0 < b} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hf.dist_le_mul (x 0) hx (y 0) hy
    rw [dist_spaceOne]
    simpa only [Real.dist_eq] using h
  rw [realGraph_eq_spaceOne_graph]
  exact IsBoundedLipschitzCell.graph (IsBoundedLipschitzCell.interval a b hab) hG

/-- The small-derivative branch: `‖f'‖₊ ≤ K` on the open interval. -/
theorem isBoundedLipschitzCell_realGraph_of_nnnorm_deriv_le
    {f : ℝ → ℝ} {a b : ℝ} {K : NNReal} (hab : a < b)
    (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, ‖deriv f x‖₊ ≤ K) :
    IsBoundedLipschitzCell 2 (OneDim.realGraph f (Ioo a b)) 1 := by
  have hfdAt : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x := fun x hx =>
    (hfd x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  exact isBoundedLipschitzCell_realGraph_of_lipschitzOnWith hab
    ((convex_Ioo a b).lipschitzOnWith_of_nnNorm_deriv_le hfdAt hderiv)


/-- A bounded connected subset of the real line with no infimum or supremum
is exactly the corresponding open interval. -/
theorem eq_Ioo_csInf_csSup_of_isConnected_of_not_mem {A : Set ℝ}
    (hconn : IsConnected A) (hAbove : BddAbove A) (hBelow : BddBelow A)
    (hInf : sInf A ∉ A) (hSup : sSup A ∉ A) :
    A = Ioo (sInf A) (sSup A) := by
  apply Set.Subset.antisymm
  · intro y hy
    have hb := subset_Icc_csInf_csSup hBelow hAbove hy
    refine ⟨lt_of_le_of_ne hb.1 ?_, lt_of_le_of_ne hb.2 ?_⟩
    · intro heq
      apply hInf
      rw [heq]
      exact hy
    · intro heq
      apply hSup
      rw [← heq]
      exact hy
  · exact hconn.Ioo_csInf_csSup_subset hBelow hAbove

/-- Bounded continuous strictly monotone image of a bounded open interval. -/
theorem image_Ioo_eq_Ioo_csInf_csSup_of_strictMonoOn
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfc : ContinuousOn f (Ioo a b))
    (hmono : StrictMonoOn f (Ioo a b))
    (hAbove : BddAbove (f '' Ioo a b)) (hBelow : BddBelow (f '' Ioo a b)) :
    f '' Ioo a b = Ioo (sInf (f '' Ioo a b)) (sSup (f '' Ioo a b)) := by
  let A := f '' Ioo a b
  have hconn : IsConnected A := (isConnected_Ioo hab).image f hfc
  have hInf : sInf A ∉ A := by
    intro hmem
    obtain ⟨x, hx, hfx⟩ := hmem
    obtain ⟨u, hau, hux⟩ := exists_between hx.1
    have hu : u ∈ Ioo a b := ⟨hau, hux.trans hx.2⟩
    have hlt := hmono hu hx hux
    have hle := csInf_le hBelow ⟨u, hu, rfl⟩
    have hle' : f x ≤ f u := by rw [hfx]; exact hle
    exact (not_le_of_gt hlt) hle'
  have hSup : sSup A ∉ A := by
    intro hmem
    obtain ⟨x, hx, hfx⟩ := hmem
    obtain ⟨v, hxv, hvb⟩ := exists_between hx.2
    have hv : v ∈ Ioo a b := ⟨hx.1.trans hxv, hvb⟩
    have hlt := hmono hx hv hxv
    have hle := le_csSup hAbove ⟨v, hv, rfl⟩
    have hle' : f v ≤ f x := by rw [hfx]; exact hle
    exact (not_le_of_gt hlt) hle'
  exact eq_Ioo_csInf_csSup_of_isConnected_of_not_mem hconn hAbove hBelow hInf hSup

/-- Bounded continuous strictly antitone image of a bounded open interval. -/
theorem image_Ioo_eq_Ioo_csInf_csSup_of_strictAntiOn
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfc : ContinuousOn f (Ioo a b))
    (hanti : StrictAntiOn f (Ioo a b))
    (hAbove : BddAbove (f '' Ioo a b)) (hBelow : BddBelow (f '' Ioo a b)) :
    f '' Ioo a b = Ioo (sInf (f '' Ioo a b)) (sSup (f '' Ioo a b)) := by
  let A := f '' Ioo a b
  have hconn : IsConnected A := (isConnected_Ioo hab).image f hfc
  have hInf : sInf A ∉ A := by
    intro hmem
    obtain ⟨x, hx, hfx⟩ := hmem
    obtain ⟨v, hxv, hvb⟩ := exists_between hx.2
    have hv : v ∈ Ioo a b := ⟨hx.1.trans hxv, hvb⟩
    have hlt := hanti hx hv hxv
    have hle := csInf_le hBelow ⟨v, hv, rfl⟩
    have hle' : f x ≤ f v := by rw [hfx]; exact hle
    exact (not_le_of_gt hlt) hle'
  have hSup : sSup A ∉ A := by
    intro hmem
    obtain ⟨x, hx, hfx⟩ := hmem
    obtain ⟨u, hau, hux⟩ := exists_between hx.1
    have hu : u ∈ Ioo a b := ⟨hau, hux.trans hx.2⟩
    have hlt := hanti hu hx hux
    have hle := le_csSup hAbove ⟨u, hu, rfl⟩
    have hle' : f u ≤ f x := by rw [hfx]; exact hle
    exact (not_le_of_gt hlt) hle'
  exact eq_Ioo_csInf_csSup_of_isConnected_of_not_mem hconn hAbove hBelow hInf hSup

/-- **Positive-derivative coordinate choice.**  If `f'` is at least one on an
open interval and `f` is continuous through its endpoints, then the graph is a
bounded Lipschitz graph cell after swapping the two coordinates. -/
theorem isPermutedBoundedLipschitzCellPiece_realGraph_of_one_le_deriv
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, 1 ≤ deriv f x) :
    IsPermutedBoundedLipschitzCellPiece (OneDim.realGraph f (Ioo a b)) 1 := by
  let g : ℝ → ℝ := invFunOn f (Icc a b)
  have hfd' : DifferentiableOn ℝ f (interior (Icc a b)) := by
    simpa only [interior_Icc] using hfd
  have hderiv' : ∀ x ∈ interior (Icc a b), 1 ≤ deriv f x := by
    simpa only [interior_Icc] using hderiv
  have hmono : StrictMonoOn f (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hf fun x hx => (by linarith [hderiv' x hx])
  have himage : f '' Ioo a b = Ioo (f a) (f b) :=
    hf.image_Ioo_of_strictMonoOn hab.le hmono
  have hInv : LipschitzOnWith 1 g (f '' Icc a b) := by
    exact lipschitzOnWith_invFunOn_of_one_le_deriv (convex_Icc a b) hf hfd' hderiv'
  have hInvIoo : LipschitzOnWith 1 g (Ioo (f a) (f b)) := by
    rw [← himage]
    exact hInv.mono (image_mono Ioo_subset_Icc_self)
  have hG : LipschitzOnWith 1 (fun x : Space 1 => g (x 0))
      {x : Space 1 | f a < x 0 ∧ x 0 < f b} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hInvIoo.dist_le_mul (x 0) hx (y 0) hy
    simp only [NNReal.coe_one, one_mul] at h ⊢
    rw [dist_spaceOne]
    simpa only [Real.dist_eq] using h
  have hgf : LeftInvOn g f (Ioo a b) := by
    intro x hx
    exact hmono.injOn.leftInvOn_invFunOn (Ioo_subset_Icc_self hx)
  have hIJ : MapsTo f (Ioo a b) (Ioo (f a) (f b)) := by
    intro x hx
    refine ⟨hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1,
      hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2⟩
  have hJI : MapsTo g (Ioo (f a) (f b)) (Ioo a b) := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [hgf hx] using hx
  have hright : RightInvOn g f (Ioo (f a) (f b)) := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hgf hx]
  have hcd : f a < f b :=
    hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  exact isPermutedBoundedLipschitzCellPiece_realGraph_of_inverse
    hcd hIJ hJI hgf hright hG


/-- Open-ended positive-derivative coordinate choice.  Boundedness of the
range replaces continuity at the two omitted endpoints. -/
theorem isPermutedBoundedLipschitzCellPiece_realGraph_of_one_le_deriv_bounded
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hAbove : BddAbove (f '' Ioo a b)) (hBelow : BddBelow (f '' Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, 1 ≤ deriv f x) :
    IsPermutedBoundedLipschitzCellPiece (OneDim.realGraph f (Ioo a b)) 1 := by
  let g : ℝ → ℝ := invFunOn f (Ioo a b)
  let c := sInf (f '' Ioo a b)
  let d := sSup (f '' Ioo a b)
  have hfc : ContinuousOn f (Ioo a b) := hfd.continuousOn
  have hfd' : DifferentiableOn ℝ f (interior (Ioo a b)) := by
    simpa only [interior_Ioo] using hfd
  have hderiv' : ∀ x ∈ interior (Ioo a b), 1 ≤ deriv f x := by
    simpa only [interior_Ioo] using hderiv
  have hmono : StrictMonoOn f (Ioo a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo a b) hfc
    intro x hx
    rw [interior_Ioo] at hx
    exact lt_of_lt_of_le zero_lt_one (hderiv x hx)
  have himage : f '' Ioo a b = Ioo c d :=
    image_Ioo_eq_Ioo_csInf_csSup_of_strictMonoOn hab hfc hmono hAbove hBelow
  have hInv : LipschitzOnWith 1 g (Ioo c d) := by
    rw [← himage]
    exact lipschitzOnWith_invFunOn_of_one_le_deriv (convex_Ioo a b) hfc hfd' hderiv'
  have hG : LipschitzOnWith 1 (fun x : Space 1 => g (x 0))
      {x : Space 1 | c < x 0 ∧ x 0 < d} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hInv.dist_le_mul (x 0) hx (y 0) hy
    simp only [NNReal.coe_one, one_mul] at h ⊢
    rw [dist_spaceOne]
    simpa only [Real.dist_eq] using h
  have hgf : LeftInvOn g f (Ioo a b) := by
    intro x hx
    exact hmono.injOn.leftInvOn_invFunOn hx
  have hIJ : MapsTo f (Ioo a b) (Ioo c d) := by
    intro x hx
    rw [← himage]
    exact ⟨x, hx, rfl⟩
  have hJI : MapsTo g (Ioo c d) (Ioo a b) := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [hgf hx] using hx
  have hright : RightInvOn g f (Ioo c d) := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hgf hx]
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hcd : c < d := (hIJ hmid).1.trans (hIJ hmid).2
  exact isPermutedBoundedLipschitzCellPiece_realGraph_of_inverse
    hcd hIJ hJI hgf hright hG

/-- **Negative-derivative coordinate choice.**  The decreasing counterpart:
`f' ≤ -1` makes the inverse `1`-Lipschitz on `(f b, f a)`. -/
theorem isPermutedBoundedLipschitzCellPiece_realGraph_of_deriv_le_neg_one
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, deriv f x ≤ -1) :
    IsPermutedBoundedLipschitzCellPiece (OneDim.realGraph f (Ioo a b)) 1 := by
  let g : ℝ → ℝ := invFunOn f (Icc a b)
  have hfd' : DifferentiableOn ℝ f (interior (Icc a b)) := by
    simpa only [interior_Icc] using hfd
  have hderiv' : ∀ x ∈ interior (Icc a b), deriv f x ≤ -1 := by
    simpa only [interior_Icc] using hderiv
  have hanti : StrictAntiOn f (Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hf fun x hx => (by linarith [hderiv' x hx])
  have himage : f '' Ioo a b = Ioo (f b) (f a) :=
    hf.image_Ioo_of_strictAntiOn hab.le hanti
  have hInv : LipschitzOnWith 1 g (f '' Icc a b) := by
    exact lipschitzOnWith_invFunOn_of_deriv_le_neg_one (convex_Icc a b) hf hfd' hderiv'
  have hInvIoo : LipschitzOnWith 1 g (Ioo (f b) (f a)) := by
    rw [← himage]
    exact hInv.mono (image_mono Ioo_subset_Icc_self)
  have hG : LipschitzOnWith 1 (fun x : Space 1 => g (x 0))
      {x : Space 1 | f b < x 0 ∧ x 0 < f a} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hInvIoo.dist_le_mul (x 0) hx (y 0) hy
    simp only [NNReal.coe_one, one_mul] at h ⊢
    rw [dist_spaceOne]
    simpa only [Real.dist_eq] using h
  have hgf : LeftInvOn g f (Ioo a b) := by
    intro x hx
    exact hanti.injOn.leftInvOn_invFunOn (Ioo_subset_Icc_self hx)
  have hIJ : MapsTo f (Ioo a b) (Ioo (f b) (f a)) := by
    intro x hx
    refine ⟨hanti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2,
      hanti (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1⟩
  have hJI : MapsTo g (Ioo (f b) (f a)) (Ioo a b) := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [hgf hx] using hx
  have hright : RightInvOn g f (Ioo (f b) (f a)) := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hgf hx]
  have hcd : f b < f a :=
    hanti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  exact isPermutedBoundedLipschitzCellPiece_realGraph_of_inverse
    hcd hIJ hJI hgf hright hG


/-- Open-ended negative-derivative coordinate choice. -/
theorem isPermutedBoundedLipschitzCellPiece_realGraph_of_deriv_le_neg_one_bounded
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfd : DifferentiableOn ℝ f (Ioo a b))
    (hAbove : BddAbove (f '' Ioo a b)) (hBelow : BddBelow (f '' Ioo a b))
    (hderiv : ∀ x ∈ Ioo a b, deriv f x ≤ -1) :
    IsPermutedBoundedLipschitzCellPiece (OneDim.realGraph f (Ioo a b)) 1 := by
  let g : ℝ → ℝ := invFunOn f (Ioo a b)
  let c := sInf (f '' Ioo a b)
  let d := sSup (f '' Ioo a b)
  have hfc : ContinuousOn f (Ioo a b) := hfd.continuousOn
  have hfd' : DifferentiableOn ℝ f (interior (Ioo a b)) := by
    simpa only [interior_Ioo] using hfd
  have hderiv' : ∀ x ∈ interior (Ioo a b), deriv f x ≤ -1 := by
    simpa only [interior_Ioo] using hderiv
  have hanti : StrictAntiOn f (Ioo a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo a b) hfc
    intro x hx
    rw [interior_Ioo] at hx
    exact lt_of_le_of_lt (hderiv x hx) (by norm_num)
  have himage : f '' Ioo a b = Ioo c d :=
    image_Ioo_eq_Ioo_csInf_csSup_of_strictAntiOn hab hfc hanti hAbove hBelow
  have hInv : LipschitzOnWith 1 g (Ioo c d) := by
    rw [← himage]
    exact lipschitzOnWith_invFunOn_of_deriv_le_neg_one
      (convex_Ioo a b) hfc hfd' hderiv'
  have hG : LipschitzOnWith 1 (fun x : Space 1 => g (x 0))
      {x : Space 1 | c < x 0 ∧ x 0 < d} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hInv.dist_le_mul (x 0) hx (y 0) hy
    simp only [NNReal.coe_one, one_mul] at h ⊢
    rw [dist_spaceOne]
    simpa only [Real.dist_eq] using h
  have hgf : LeftInvOn g f (Ioo a b) := by
    intro x hx
    exact hanti.injOn.leftInvOn_invFunOn hx
  have hIJ : MapsTo f (Ioo a b) (Ioo c d) := by
    intro x hx
    rw [← himage]
    exact ⟨x, hx, rfl⟩
  have hJI : MapsTo g (Ioo c d) (Ioo a b) := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [hgf hx] using hx
  have hright : RightInvOn g f (Ioo c d) := by
    intro y hy
    rw [← himage] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hgf hx]
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hcd : c < d := (hIJ hmid).1.trans (hIJ hmid).2
  exact isPermutedBoundedLipschitzCellPiece_realGraph_of_inverse
    hcd hIJ hJI hgf hright hG

/-- **Finite coordinate-choice cover on a closed-continuous branch.**
For a definable scalar function continuous on `[a,b]` and differentiable on
`(a,b)`, its graph has a finite exact cover by bounded Lipschitz cells, with an
independent coordinate permutation allowed on each piece. -/
theorem finitePermutedBoundedLipschitzCellCover_realGraph_of_differentiableOn
    (S : OMinStructure) {f : ℝ → ℝ} (hfdef : S.Definable 2 (graphF f))
    {a b : ℝ} (hfc : ContinuousOn f (Icc a b))
    (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    FinitePermutedBoundedLipschitzCellCover (OneDim.realGraph f (Ioo a b)) 1 := by
  classical
  let A0 : Set (Space 1) :=
    {x | deriv f (x 0) ≤ 1} ∩ {x | -1 ≤ deriv f (x 0)}
  let A1 : Set (Space 1) := {x | 1 ≤ deriv f (x 0)}
  let I : Set (Space 1) := {x | a < x 0 ∧ x 0 < b}
  have hder : S.Definable 2 (graphF (deriv f)) := by
    exact DefinableDeriv.definable_deriv_graph S hfdef
  have hA0 : S.Definable 1 A0 := by
    exact lemma_3_1_i_proof S (definable_le_graphF S hder 1)
      (definable_ge_graphF S hder (-1))
  have hA1 : S.Definable 1 A1 := by
    exact definable_ge_graphF S hder 1
  have hI : S.Definable 1 I := by
    exact lemma_3_1_i_proof S (def_coord_const_lt S (n := 1) a 0)
      (def_coord_lt_const S (n := 1) 0 b)
  let As : Finset (Set (Space 1)) := {A0, A1, I}
  have hAs : ∀ A ∈ As, S.Definable 1 A := by
    intro A hA
    simp only [As, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact hA0
    · exact hA1
    · exact hI
  obtain ⟨D, hDcell, _hDdisj, hDcover, hDadapt⟩ :=
    cellDecompositionFam_one (S := S) As hAs
  let V : Set (Set (Space 1)) := {C | C ∈ D ∧ C ⊆ I}
  let T : Set (Set (Space 2)) :=
    (fun C => OneDim.realGraph f (realView C)) '' V
  have hVf : V.Finite := D.finite_toSet.subset (fun C hC => hC.1)
  have hTf : T.Finite := hVf.image _
  refine ⟨T, hTf, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxI : (fun _ : Fin 1 => x) ∈ I := hx
      obtain ⟨C, hCD, hxC⟩ := hDcover (fun _ : Fin 1 => x)
      have hCI : C ⊆ I := by
        rcases hDadapt I (by simp [As]) C hCD with hsub | hdisj
        · exact hsub
        · exact (Set.disjoint_left.mp hdisj hxC hxI).elim
      apply Set.mem_sUnion.mpr
      refine ⟨OneDim.realGraph f (realView C), ⟨C, ⟨hCD, hCI⟩, rfl⟩, ?_⟩
      exact ⟨x, (mem_realView).2 hxC, rfl⟩
    · intro hp
      obtain ⟨B, hBT, hpB⟩ := Set.mem_sUnion.mp hp
      obtain ⟨C, hCV, rfl⟩ := hBT
      obtain ⟨x, hxC, rfl⟩ := hpB
      have hxI : (fun _ : Fin 1 => x) ∈ I := hCV.2 ((mem_realView).1 hxC)
      exact ⟨x, hxI, rfl⟩
  · intro B hBT
    obtain ⟨C, hCV, rfl⟩ := hBT
    obtain ⟨e, hCe⟩ := hDcell C hCV.1
    rcases isCell_one_cases hCe with ⟨r, rfl⟩ | ⟨l, u, hlu, rfl⟩
    · have hrv : realView (singl r) = {r} := by
        ext t
        simp [realView, singl]
      change IsPermutedBoundedLipschitzCellPiece
        (OneDim.realGraph f (realView (singl r))) 1
      rw [hrv]
      exact IsBoundedLipschitzCell.toPermutedPiece
        (isBoundedLipschitzCell_realGraph_singleton f r) (Nat.zero_le 1)
    · have hAbove : BddAbove {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u} := by
        refine ⟨b, ?_⟩
        intro t ht
        have htI := hCV.2 (show (fun _ : Fin 1 => t) ∈ eivl l u from ht)
        exact htI.2.le
      have hBelow : BddBelow {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u} := by
        refine ⟨a, ?_⟩
        intro t ht
        have htI := hCV.2 (show (fun _ : Fin 1 => t) ∈ eivl l u from ht)
        exact htI.1.le
      obtain ⟨c, d, hl, hu, hcd⟩ :=
        OneDim.exists_real_endpoints_of_bdd hlu hAbove hBelow
      subst l
      subst u
      have hrv : realView (eivl (c : EReal) (d : EReal)) = Ioo c d := by
        ext t
        simp [realView, eivl]
      have hsubOpen : Ioo c d ⊆ Ioo a b := by
        intro x hx
        have hxRv : x ∈ realView (eivl (c : EReal) (d : EReal)) := by
          rw [hrv]
          exact hx
        exact hCV.2 ((mem_realView (x := fun _ : Fin 1 => x)).1 hxRv)
      have hsubIcc : Icc c d ⊆ Icc a b := by
        rw [← closure_Ioo hcd.ne]
        apply closure_minimal _ isClosed_Icc
        intro x hx
        exact ⟨(hsubOpen hx).1.le, (hsubOpen hx).2.le⟩
      change IsPermutedBoundedLipschitzCellPiece
        (OneDim.realGraph f (realView (eivl (c : EReal) (d : EReal)))) 1
      rw [hrv]
      rcases hDadapt A0 (by simp [As]) _ hCV.1 with hC0 | hC0
      · have hcell : IsBoundedLipschitzCell 2 (OneDim.realGraph f (Ioo c d)) 1 := by
          apply isBoundedLipschitzCell_realGraph_of_nnnorm_deriv_le (K := 1) hcd
            (hfd.mono hsubOpen)
          intro x hx
          have hxRv : x ∈ realView (eivl (c : EReal) (d : EReal)) := by
            rw [hrv]
            exact hx
          have hxC : (fun _ : Fin 1 => x) ∈ eivl (c : EReal) (d : EReal) :=
            (mem_realView (x := fun _ : Fin 1 => x)).1 hxRv
          have hx0 := hC0 hxC
          change deriv f x ≤ 1 ∧ -1 ≤ deriv f x at hx0
          rw [← NNReal.coe_le_coe]
          simpa only [coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, abs_le] using hx0.symm
        exact IsBoundedLipschitzCell.toPermutedPiece hcell le_rfl
      · rcases hDadapt A1 (by simp [As]) _ hCV.1 with hC1 | hC1
        · apply isPermutedBoundedLipschitzCellPiece_realGraph_of_one_le_deriv
            hcd (hfc.mono hsubIcc) (hfd.mono hsubOpen)
          intro x hx
          have hxRv : x ∈ realView (eivl (c : EReal) (d : EReal)) := by
            rw [hrv]
            exact hx
          have hxC : (fun _ : Fin 1 => x) ∈ eivl (c : EReal) (d : EReal) :=
            (mem_realView (x := fun _ : Fin 1 => x)).1 hxRv
          have hx1 := hC1 hxC
          change 1 ≤ deriv f x at hx1
          exact hx1
        · apply isPermutedBoundedLipschitzCellPiece_realGraph_of_deriv_le_neg_one
            hcd (hfc.mono hsubIcc) (hfd.mono hsubOpen)
          intro x hx
          have hxRv : x ∈ realView (eivl (c : EReal) (d : EReal)) := by
            rw [hrv]
            exact hx
          have hxC : (fun _ : Fin 1 => x) ∈ eivl (c : EReal) (d : EReal) :=
            (mem_realView (x := fun _ : Fin 1 => x)).1 hxRv
          have hx0 : (fun _ : Fin 1 => x) ∉ A0 :=
            fun hmem => Set.disjoint_left.mp hC0 hxC hmem
          have hx1 : (fun _ : Fin 1 => x) ∉ A1 :=
            fun hmem => Set.disjoint_left.mp hC1 hxC hmem
          have hnot0 : ¬ (deriv f x ≤ 1 ∧ -1 ≤ deriv f x) := by
            intro hmem
            exact hx0 hmem
          have hnot1 : ¬ 1 ≤ deriv f x := by
            intro hmem
            exact hx1 hmem
          have hlt : deriv f x < 1 := lt_of_not_ge hnot1
          by_contra hneg
          have hl : -1 < deriv f x := lt_of_not_ge hneg
          exact hnot0 ⟨hlt.le, hl.le⟩

/-- **Finite coordinate-choice cover of a bounded definable scalar graph.**
There is no regularity hypothesis on the defining function. -/
theorem finitePermutedBoundedLipschitzCellCover_realGraph_of_isBounded
    (S : OMinStructure) {f : ℝ → ℝ} (hfdef : S.Definable 2 (graphF f))
    {a b : ℝ} (hab : a < b)
    (hbdd : Bornology.IsBounded (OneDim.realGraph f (Ioo a b))) :
    FinitePermutedBoundedLipschitzCellCover (OneDim.realGraph f (Ioo a b)) 1 := by
  classical
  obtain ⟨M, hM⟩ := OneDim.exists_abs_bound_of_realGraph_isBounded hbdd
  let A0 : Set (Space 1) :=
    {x | deriv f (x 0) ≤ 1} ∩ {x | -1 ≤ deriv f (x 0)}
  let A1 : Set (Space 1) := {x | 1 ≤ deriv f (x 0)}
  let Bad : Set (Space 1) := {x | ¬ DifferentiableAt ℝ f (x 0)}
  let I : Set (Space 1) := {x | a < x 0 ∧ x 0 < b}
  have hder : S.Definable 2 (graphF (deriv f)) := by
    exact DefinableDeriv.definable_deriv_graph S hfdef
  have hA0 : S.Definable 1 A0 := by
    exact lemma_3_1_i_proof S (definable_le_graphF S hder 1)
      (definable_ge_graphF S hder (-1))
  have hA1 : S.Definable 1 A1 := by
    exact definable_ge_graphF S hder 1
  have hBad : S.Definable 1 Bad := by
    have h := S.definable_compl 1 (DefinableDeriv.definable_differentiableAt_locus S hfdef)
    convert h using 2
  have hI : S.Definable 1 I := by
    exact lemma_3_1_i_proof S (def_coord_const_lt S (n := 1) a 0)
      (def_coord_lt_const S (n := 1) 0 b)
  have hbadFinite : {x : ℝ | x ∈ Ioo a b ∧ ¬ DifferentiableAt ℝ f x}.Finite :=
    DefinableDeriv.finite_nondifferentiableOn_Ioo S hfdef hab
  let As : Finset (Set (Space 1)) := {A0, A1, I, Bad}
  have hAs : ∀ A ∈ As, S.Definable 1 A := by
    intro A hA
    simp only [As, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact hA0
    · exact hA1
    · exact hI
    · exact hBad
  obtain ⟨D, hDcell, _hDdisj, hDcover, hDadapt⟩ :=
    cellDecompositionFam_one (S := S) As hAs
  let V : Set (Set (Space 1)) := {C | C ∈ D ∧ C ⊆ I}
  let T : Set (Set (Space 2)) :=
    (fun C => OneDim.realGraph f (realView C)) '' V
  have hVf : V.Finite := D.finite_toSet.subset (fun C hC => hC.1)
  have hTf : T.Finite := hVf.image _
  refine ⟨T, hTf, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxI : (fun _ : Fin 1 => x) ∈ I := hx
      obtain ⟨C, hCD, hxC⟩ := hDcover (fun _ : Fin 1 => x)
      have hCI : C ⊆ I := by
        rcases hDadapt I (by simp [As]) C hCD with hsub | hdisj
        · exact hsub
        · exact (Set.disjoint_left.mp hdisj hxC hxI).elim
      apply Set.mem_sUnion.mpr
      refine ⟨OneDim.realGraph f (realView C), ⟨C, ⟨hCD, hCI⟩, rfl⟩, ?_⟩
      exact ⟨x, (mem_realView).2 hxC, rfl⟩
    · intro hp
      obtain ⟨B, hBT, hpB⟩ := Set.mem_sUnion.mp hp
      obtain ⟨C, hCV, rfl⟩ := hBT
      obtain ⟨x, hxC, rfl⟩ := hpB
      have hxI : (fun _ : Fin 1 => x) ∈ I := hCV.2 ((mem_realView).1 hxC)
      exact ⟨x, hxI, rfl⟩
  · intro B hBT
    obtain ⟨C, hCV, rfl⟩ := hBT
    obtain ⟨e, hCe⟩ := hDcell C hCV.1
    rcases isCell_one_cases hCe with ⟨r, rfl⟩ | ⟨l, u, hlu, rfl⟩
    · have hrv : realView (singl r) = {r} := by
        ext t
        simp [realView, singl]
      change IsPermutedBoundedLipschitzCellPiece
        (OneDim.realGraph f (realView (singl r))) 1
      rw [hrv]
      exact IsBoundedLipschitzCell.toPermutedPiece
        (isBoundedLipschitzCell_realGraph_singleton f r) (Nat.zero_le 1)
    · have hAbove : BddAbove {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u} := by
        refine ⟨b, ?_⟩
        intro t ht
        have htI := hCV.2 (show (fun _ : Fin 1 => t) ∈ eivl l u from ht)
        exact htI.2.le
      have hBelow : BddBelow {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u} := by
        refine ⟨a, ?_⟩
        intro t ht
        have htI := hCV.2 (show (fun _ : Fin 1 => t) ∈ eivl l u from ht)
        exact htI.1.le
      obtain ⟨c, d, hl, hu, hcd⟩ :=
        OneDim.exists_real_endpoints_of_bdd hlu hAbove hBelow
      subst l
      subst u
      have hrv : realView (eivl (c : EReal) (d : EReal)) = Ioo c d := by
        ext t
        simp [realView, eivl]
      have hsubOpen : Ioo c d ⊆ Ioo a b := by
        intro x hx
        have hxRv : x ∈ realView (eivl (c : EReal) (d : EReal)) := by
          rw [hrv]
          exact hx
        exact hCV.2 ((mem_realView (x := fun _ : Fin 1 => x)).1 hxRv)
      have hnotBad : ¬ eivl (c : EReal) (d : EReal) ⊆ Bad := by
        intro hsub
        have hfin : (Ioo c d).Finite := by
          apply hbadFinite.subset
          intro x hx
          have hxRv : x ∈ realView (eivl (c : EReal) (d : EReal)) := by
            rw [hrv]
            exact hx
          have hxC : (fun _ : Fin 1 => x) ∈ eivl (c : EReal) (d : EReal) :=
            (mem_realView (x := fun _ : Fin 1 => x)).1 hxRv
          have hxbad := hsub hxC
          change ¬ DifferentiableAt ℝ f x at hxbad
          exact ⟨hsubOpen hx, hxbad⟩
        exact (Set.Ioo_infinite hcd) hfin
      have hCBad : Disjoint (eivl (c : EReal) (d : EReal)) Bad := by
        rcases hDadapt Bad (by simp [As]) _ hCV.1 with hsub | hdisj
        · exact (hnotBad hsub).elim
        · exact hdisj
      have hfdCell : DifferentiableOn ℝ f (Ioo c d) := by
        intro x hx
        have hxRv : x ∈ realView (eivl (c : EReal) (d : EReal)) := by
          rw [hrv]
          exact hx
        have hxC : (fun _ : Fin 1 => x) ∈ eivl (c : EReal) (d : EReal) :=
          (mem_realView (x := fun _ : Fin 1 => x)).1 hxRv
        have hxgood : DifferentiableAt ℝ f x := by
          by_contra hxbad
          exact Set.disjoint_left.mp hCBad hxC hxbad
        exact hxgood.differentiableWithinAt
      have hAboveCell : BddAbove (f '' Ioo c d) := by
        refine ⟨M, ?_⟩
        rintro y ⟨x, hx, rfl⟩
        exact (abs_le.mp (hM x (hsubOpen hx))).2
      have hBelowCell : BddBelow (f '' Ioo c d) := by
        refine ⟨-M, ?_⟩
        rintro y ⟨x, hx, rfl⟩
        exact (abs_le.mp (hM x (hsubOpen hx))).1
      change IsPermutedBoundedLipschitzCellPiece
        (OneDim.realGraph f (realView (eivl (c : EReal) (d : EReal)))) 1
      rw [hrv]
      rcases hDadapt A0 (by simp [As]) _ hCV.1 with hC0 | hC0
      · have hcell : IsBoundedLipschitzCell 2 (OneDim.realGraph f (Ioo c d)) 1 := by
          apply isBoundedLipschitzCell_realGraph_of_nnnorm_deriv_le (K := 1) hcd hfdCell
          intro x hx
          have hxRv : x ∈ realView (eivl (c : EReal) (d : EReal)) := by
            rw [hrv]
            exact hx
          have hxC : (fun _ : Fin 1 => x) ∈ eivl (c : EReal) (d : EReal) :=
            (mem_realView (x := fun _ : Fin 1 => x)).1 hxRv
          have hx0 := hC0 hxC
          change deriv f x ≤ 1 ∧ -1 ≤ deriv f x at hx0
          rw [← NNReal.coe_le_coe]
          simpa only [coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, abs_le] using hx0.symm
        exact IsBoundedLipschitzCell.toPermutedPiece hcell le_rfl
      · rcases hDadapt A1 (by simp [As]) _ hCV.1 with hC1 | hC1
        · apply isPermutedBoundedLipschitzCellPiece_realGraph_of_one_le_deriv_bounded
            hcd hfdCell hAboveCell hBelowCell
          intro x hx
          have hxRv : x ∈ realView (eivl (c : EReal) (d : EReal)) := by
            rw [hrv]
            exact hx
          have hxC : (fun _ : Fin 1 => x) ∈ eivl (c : EReal) (d : EReal) :=
            (mem_realView (x := fun _ : Fin 1 => x)).1 hxRv
          have hx1 := hC1 hxC
          change 1 ≤ deriv f x at hx1
          exact hx1
        · apply isPermutedBoundedLipschitzCellPiece_realGraph_of_deriv_le_neg_one_bounded
            hcd hfdCell hAboveCell hBelowCell
          intro x hx
          have hxRv : x ∈ realView (eivl (c : EReal) (d : EReal)) := by
            rw [hrv]
            exact hx
          have hxC : (fun _ : Fin 1 => x) ∈ eivl (c : EReal) (d : EReal) :=
            (mem_realView (x := fun _ : Fin 1 => x)).1 hxRv
          have hx0 : (fun _ : Fin 1 => x) ∉ A0 :=
            fun hmem => Set.disjoint_left.mp hC0 hxC hmem
          have hx1 : (fun _ : Fin 1 => x) ∉ A1 :=
            fun hmem => Set.disjoint_left.mp hC1 hxC hmem
          have hnot0 : ¬ (deriv f x ≤ 1 ∧ -1 ≤ deriv f x) := by
            intro hmem
            exact hx0 hmem
          have hnot1 : ¬ 1 ≤ deriv f x := by
            intro hmem
            exact hx1 hmem
          have hlt : deriv f x < 1 := lt_of_not_ge hnot1
          by_contra hneg
          have hl : -1 < deriv f x := lt_of_not_ge hneg
          exact hnot0 ⟨hlt.le, hl.le⟩


/-- Finite coordinate-choice cover for a bounded graph cell over an open
`EReal` interval. -/
theorem finitePermutedBoundedLipschitzCellCover_graph_interval_cell
    (S : OMinStructure) {l u : EReal} {f : Space 1 → ℝ} (hlu : l < u)
    (hdef : S.Definable 2
      {p : Space 2 | init p ∈ {x : Space 1 | l < (x 0 : EReal) ∧ (x 0 : EReal) < u} ∧
        lastCoord p = f (init p)})
    (hbdd : Bornology.IsBounded
      {p : Space 2 | init p ∈ {x : Space 1 | l < (x 0 : EReal) ∧ (x 0 : EReal) < u} ∧
        lastCoord p = f (init p)}) :
    FinitePermutedBoundedLipschitzCellCover
      {p : Space 2 | init p ∈ {x : Space 1 | l < (x 0 : EReal) ∧ (x 0 : EReal) < u} ∧
        lastCoord p = f (init p)} 1 := by
  let X : Set (Space 1) := {x : Space 1 | l < (x 0 : EReal) ∧ (x 0 : EReal) < u}
  let T : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ X}
  let g : ℝ → ℝ := OneDim.scalarExtension X f
  have hset : {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} =
      OneDim.realGraph g T := (OneDim.realGraph_scalarExtension X f).symm
  change S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} at hdef
  change Bornology.IsBounded {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} at hbdd
  change FinitePermutedBoundedLipschitzCellCover
    {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} 1
  rw [hset] at hbdd ⊢
  have hXdef : S.Definable 1 X := IsCell.definable S (IsCell.interval l u hlu)
  have hfon : DRealOn S 1 X f := (dRealOn_iff (S := S)).mpr hdef
  have hgOn : S.Definable 2 (graphOn (extendReal X f)) :=
    definable_graphOn_extendReal hXdef hfon
  have hgF : S.Definable 2 (graphF g) := by
    change S.Definable 2 (graphF (OneDim.scalarExtension X f))
    rw [OneDim.graphF_scalarExtension]
    exact hgOn
  have heval : LipschitzWith 1 (fun p : Space 2 => p 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa using dist_le_pi_dist p q (0 : Fin 2)
  have hbT : Bornology.IsBounded T := by
    have hb := heval.isBounded_image hbdd
    have himage : (fun p : Space 2 => p 0) '' OneDim.realGraph g T = T := by
      ext t
      constructor
      · rintro ⟨p, ⟨s, hs, rfl⟩, rfl⟩
        exact hs
      · intro ht
        exact ⟨![t, g t], ⟨t, ht, rfl⟩, rfl⟩
    rwa [himage] at hb
  obtain ⟨a, b, ha, hb, hab⟩ := OneDim.exists_real_endpoints_of_bdd hlu hbT.bddAbove hbT.bddBelow
  have hT : T = Ioo a b := by
    ext t
    change (l < (t : EReal) ∧ (t : EReal) < u) ↔ t ∈ Ioo a b
    rw [ha, hb]
    exact and_congr EReal.coe_lt_coe_iff EReal.coe_lt_coe_iff
  rw [hT] at hbdd ⊢
  exact finitePermutedBoundedLipschitzCellCover_realGraph_of_isBounded S hgF hab hbdd

/-- Every function is `0`-Lipschitz on a singleton cell of `Space 1`. -/
theorem lipschitzOnWith_zero_singl (q : Space 1 → ℝ) (r : ℝ) :
    LipschitzOnWith 0 q (singl r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change x 0 = r at hx
  change y 0 = r at hy
  have hxy : x = y := by
    funext i
    fin_cases i
    exact hx.trans hy.symm
  subst y
  simp

/-- An index-zero cell of `Space 1` is a point. -/
theorem exists_singl_of_isCell_one_index_zero {S : OMinStructure}
    {X : Set (Space 1)} (hX : IsCell S 1 X 0) : ∃ r : ℝ, X = singl r := by
  cases hX with
  | point r => exact ⟨r, rfl⟩
  | graph hX' _ _ => cases hX'

/-- **Planar low-index base case.** Every bounded cell in `Space 2` of index
at most one has a finite permuted bounded-Lipschitz-cell cover. -/
theorem finitePermutedBoundedLipschitzCellCover_cell_two_of_index_le_one
    (S : OMinStructure) {C : Set (Space 2)} {e : ℕ} (hC : IsCell S 2 C e)
    (he : e ≤ 1) (hbdd : Bornology.IsBounded C) :
    FinitePermutedBoundedLipschitzCellCover C 1 := by
  cases hC with
  | @graph _ X d f hX hf hdef =>
      rcases isCell_one_cases hX with ⟨r, rfl⟩ | ⟨l, u, hlu, rfl⟩
      · have hbase0 := IsBoundedLipschitzCell.finiteCover (IsBoundedLipschitzCell.point r)
        have hbase := FiniteBoundedLipschitzCellCover.toPermuted hbase0
        have hg := FinitePermutedBoundedLipschitzCellCover.graph hbase
          (lipschitzOnWith_zero_singl f r)
        exact FinitePermutedBoundedLipschitzCellCover.mono hg (Nat.zero_le 1)
      · exact finitePermutedBoundedLipschitzCellCover_graph_interval_cell S hlu hdef hbdd
  | @ivl _ X d f g hX hf hg hfd hgd hfg =>
      have hd : d = 0 := by omega
      subst d
      obtain ⟨r, rfl⟩ := exists_singl_of_isCell_one_index_zero hX
      have hbase0 := IsBoundedLipschitzCell.finiteCover (IsBoundedLipschitzCell.point r)
      have hbase := FiniteBoundedLipschitzCellCover.toPermuted hbase0
      exact FinitePermutedBoundedLipschitzCellCover.ereBand hbase
        (lipschitzOnWith_zero_singl (fun x => (f x).toReal) r)
        (lipschitzOnWith_zero_singl (fun x => (g x).toReal) r) hfg hbdd

/-- Assemble independently chosen finite permuted covers of a finite exact
family of sets. -/
theorem finitePermutedBoundedLipschitzCellCover_sUnion_of_finite
    {n d : ℕ} {T : Set (Set (Space n))} (hTf : T.Finite)
    (hT : ∀ B ∈ T, FinitePermutedBoundedLipschitzCellCover B d) :
    FinitePermutedBoundedLipschitzCellCover (⋃₀ T) d := by
  classical
  choose U hUf hBU hU using hT
  let V : Set (Set (Space n)) := ⋃ B, ⋃ (hB : B ∈ T), U B hB
  have hVf : V.Finite := hTf.biUnion' fun B hB => hUf B hB
  refine ⟨V, hVf, ?_, ?_⟩
  · ext x
    simp only [mem_sUnion]
    constructor
    · rintro ⟨B, hBT, hxB⟩
      have hxCover : x ∈ ⋃₀ (U B hBT) := by
        rw [← hBU B hBT]
        exact hxB
      obtain ⟨C, hCU, hxC⟩ := Set.mem_sUnion.mp hxCover
      refine ⟨C, ?_, hxC⟩
      simp only [V, Set.mem_iUnion]
      exact ⟨B, hBT, hCU⟩
    · rintro ⟨C, hCV, hxC⟩
      simp only [V, Set.mem_iUnion] at hCV
      obtain ⟨B, hBT, hCU⟩ := hCV
      refine ⟨B, hBT, ?_⟩
      rw [hBU B hBT]
      exact Set.mem_sUnion.mpr ⟨C, hCU, hxC⟩
  · intro C hCV
    simp only [V, Set.mem_iUnion] at hCV
    obtain ⟨B, hBT, hCU⟩ := hCV
    exact hU B hBT C hCU

/-- **Planar dimension-one capstone.** Every bounded definable planar set of
dimension at most one has a finite permuted bounded-Lipschitz-cell cover. -/
theorem finitePermutedBoundedLipschitzCellCover_of_dim_le_one_two
    (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S 2 A ≤ (1 : WithBot ℕ)) :
    FinitePermutedBoundedLipschitzCellCover A 1 := by
  classical
  obtain ⟨D, hD⟩ := cellDecomposition_pos_unconditional (S := S) 2 (by omega) A hA
  let V : Set (Set (Space 2)) := {C | C ∈ D ∧ C ⊆ A}
  have hVf : V.Finite := D.finite_toSet.subset (fun C hC => hC.1)
  have hAV : A = ⋃₀ V := by
    ext x
    constructor
    · intro hxA
      obtain ⟨C, hCD, hxC⟩ := hD.2.2.1 x
      rcases hD.2.2.2 C hCD with hCA | hdisj
      · exact Set.mem_sUnion.mpr ⟨C, ⟨hCD, hCA⟩, hxC⟩
      · exact (Set.disjoint_left.mp hdisj hxC hxA).elim
    · intro hx
      obtain ⟨C, hCV, hxC⟩ := Set.mem_sUnion.mp hx
      exact hCV.2 hxC
  have hpiece : ∀ C ∈ V, FinitePermutedBoundedLipschitzCellCover C 1 := by
    intro C hCV
    obtain ⟨e, hCe⟩ := hD.1 C hCV.1
    have he : e ≤ 1 := (dim_le_iff (S := S)).mp hdim C e hCe hCV.2
    exact finitePermutedBoundedLipschitzCellCover_cell_two_of_index_le_one
      S hCe he (hbdd.subset hCV.2)
  rw [hAV]
  exact finitePermutedBoundedLipschitzCellCover_sUnion_of_finite hVf hpiece

/-- Consequently every such planar set is exactly finitely `1`-rectifiable. -/
theorem isHJRctifiable_of_dim_le_one_two
    (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S 2 A ≤ (1 : WithBot ℕ)) :
    IsHJRctifiable A 1 :=
  isHJRctifiable_of_finite_permutedBoundedLipschitzCellCover
    (finitePermutedBoundedLipschitzCellCover_of_dim_le_one_two S hA hbdd hdim)

end

end MCellCoordinateChoice
end CountingOMinimal

#print axioms CountingOMinimal.MCellCoordinateChoice.dist_le_dist_of_one_le_deriv
#print axioms CountingOMinimal.MCellCoordinateChoice.dist_le_dist_of_deriv_le_neg_one
#print axioms CountingOMinimal.MCellCoordinateChoice.lipschitzOnWith_invFunOn_of_dist_le_dist
#print axioms CountingOMinimal.MCellCoordinateChoice.lipschitzOnWith_invFunOn_of_one_le_deriv
#print axioms CountingOMinimal.MCellCoordinateChoice.lipschitzOnWith_invFunOn_of_deriv_le_neg_one

#print axioms CountingOMinimal.MCellCoordinateChoice.planarSwap_apply
#print axioms CountingOMinimal.MCellCoordinateChoice.realGraph_eq_spaceOne_graph
#print axioms CountingOMinimal.MCellCoordinateChoice.realGraph_eq_planarSwap_inverse
#print axioms CountingOMinimal.MCellCoordinateChoice.isPermutedBoundedLipschitzCellPiece_realGraph_of_inverse

#print axioms CountingOMinimal.MCellCoordinateChoice.isPermutedBoundedLipschitzCellPiece_realGraph_of_one_le_deriv

#print axioms CountingOMinimal.MCellCoordinateChoice.isPermutedBoundedLipschitzCellPiece_realGraph_of_deriv_le_neg_one

#print axioms CountingOMinimal.MCellCoordinateChoice.isBoundedLipschitzCell_realGraph_of_lipschitzOnWith
#print axioms CountingOMinimal.MCellCoordinateChoice.isBoundedLipschitzCell_realGraph_of_nnnorm_deriv_le

#print axioms CountingOMinimal.MCellCoordinateChoice.isBoundedLipschitzCell_realGraph_singleton

#print axioms CountingOMinimal.MCellCoordinateChoice.IsBoundedLipschitzCell.toPermutedPiece
#print axioms CountingOMinimal.MCellCoordinateChoice.finitePermutedBoundedLipschitzCellCover_realGraph_of_differentiableOn

#print axioms CountingOMinimal.MCellCoordinateChoice.eq_Ioo_csInf_csSup_of_isConnected_of_not_mem
#print axioms CountingOMinimal.MCellCoordinateChoice.image_Ioo_eq_Ioo_csInf_csSup_of_strictMonoOn
#print axioms CountingOMinimal.MCellCoordinateChoice.image_Ioo_eq_Ioo_csInf_csSup_of_strictAntiOn

#print axioms CountingOMinimal.MCellCoordinateChoice.isPermutedBoundedLipschitzCellPiece_realGraph_of_one_le_deriv_bounded

#print axioms CountingOMinimal.MCellCoordinateChoice.isPermutedBoundedLipschitzCellPiece_realGraph_of_deriv_le_neg_one_bounded

#print axioms CountingOMinimal.MCellCoordinateChoice.finitePermutedBoundedLipschitzCellCover_realGraph_of_isBounded

#print axioms CountingOMinimal.MCellCoordinateChoice.IsPermutedBoundedLipschitzCellPiece.mono
#print axioms CountingOMinimal.MCellCoordinateChoice.FinitePermutedBoundedLipschitzCellCover.mono
#print axioms CountingOMinimal.MCellCoordinateChoice.finitePermutedBoundedLipschitzCellCover_graph_interval_cell

#print axioms CountingOMinimal.MCellCoordinateChoice.lipschitzOnWith_zero_singl
#print axioms CountingOMinimal.MCellCoordinateChoice.exists_singl_of_isCell_one_index_zero
#print axioms CountingOMinimal.MCellCoordinateChoice.finitePermutedBoundedLipschitzCellCover_cell_two_of_index_le_one

#print axioms CountingOMinimal.MCellCoordinateChoice.finitePermutedBoundedLipschitzCellCover_sUnion_of_finite
#print axioms CountingOMinimal.MCellCoordinateChoice.finitePermutedBoundedLipschitzCellCover_of_dim_le_one_two
#print axioms CountingOMinimal.MCellCoordinateChoice.isHJRctifiable_of_dim_le_one_two
