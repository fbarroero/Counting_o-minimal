/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: an independent proof of planar `H²`-finiteness for definable graph cells

Paper context: §5, Proposition 5.6, and `docs/plan.md` §5w.  The primary proof is
`Section5/PlanarGraphFiniteness.lean` (`PlanarBoundedGraphCellTwoExactMeasureFinite`, sign-adapted
refinement plus the coordinate swap).  This file is a **second, independent** proof of the same
theorem, with a different engine, kept the way the two Minkowski proofs and the two C¹-density proofs
are kept:

* `H_graph_cell_two_ne_top_of_continuous_definableOn` — index-two `B ⊆ Space 2`, `Continuity` on
  `B`, restricted definable bounded graph ⇒ `H 3 2 (graph) ≠ ⊤`; with wrappers that drop the unused
  continuity hypothesis;
* the engine: `H_graphOn_ne_top_of_constSign_partials` and `H_surface_ne_top_of_constSign_partials`
  (constant partial signs plus ordered slices), `H_graphOn_ne_top_realBand_of_monotone_boundaries`
  (a band between *monotone* boundary functions), `H_graphOn_ne_top_erealBand_cell_of_constSign_partials`,
  `H_graphOn_ne_top_planarBand_of_constSign_partials` (the planar-band normal form of a bounded
  index-two cell), and the signed-monotonicity variants
  `H_graphOn_ne_top_of_coordinateMonoOrAnti`/`H_surface_ne_top_of_coordinateMonoOrAnti` (where each
  slice may be monotone *or* antitone, the choice varying with the slice).

Where the primary proof uses the coordinate swap for the dominant region, this one cuts the band's
base into *ordered monotone-boundary* pieces instead — a genuinely different route to the same
statement.

Not proved here, as the member states: the arbitrary-ambient case (bases in `Space n`, `n ≥ 3`).

Provenance: swarm `smxena9sl`, member m4; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.FinitenessTwo
import CountingOMinimal.Section3.C1Band
import CountingOMinimal.Section3.FamilyContinuity
import CountingOMinimal.Section5.LowerIndexGraphNull
import CountingOMinimal.Section5.TwoDim

namespace CountingOMinimal.FinitenessTwo

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Pointwise decreasing horizontal sections. -/
def HorizontalAntiOn (f : Plane → ℝ) (B : Set Plane) : Prop :=
  ∀ y, AntitoneOn (fun x => f ![x, y]) {x | ![x, y] ∈ B}

/-- Pointwise decreasing vertical sections. -/
def VerticalAntiOn (f : Plane → ℝ) (B : Set Plane) : Prop :=
  ∀ x, AntitoneOn (fun y => f ![x, y]) {y | ![x, y] ∈ B}

lemma injOn_heightFirst_neg {f : Plane → ℝ} {U : Set Plane}
    (h : InjOn (heightFirst (-f)) U) : InjOn (heightFirst f) U := by
  intro p hp q hq heq
  apply h hp hq
  have h0 := congrArg (fun r : Plane => r 0) heq
  have h1 := congrArg (fun r : Plane => r 1) heq
  funext i
  fin_cases i
  · change -f p = -f q
    change f p = f q at h0
    rw [h0]
  · exact h1

lemma injOn_sideFirst_neg {f : Plane → ℝ} {U : Set Plane}
    (h : InjOn (sideFirst (-f)) U) : InjOn (sideFirst f) U := by
  intro p hp q hq heq
  apply h hp hq
  have h0 := congrArg (fun r : Plane => r 0) heq
  have h1 := congrArg (fun r : Plane => r 1) heq
  funext i
  fin_cases i
  · exact h0
  · change -f p = -f q
    change f p = f q at h1
    rw [h1]

/-- The decreasing analogue of `injOn_heightFirst_large_of_horizontalMono`. -/
lemma injOn_heightFirst_large_of_horizontalAnti {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hanti : HorizontalAntiOn f B) (hconn : OrdConnectedHorizontal B) :
    InjOn (heightFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![1, 0]‖}) := by
  apply injOn_heightFirst_neg
  have hmono : HorizontalMonoOn (-f) B := by
    intro y
    exact (hanti y).neg
  simpa only [fderiv_neg, ContinuousLinearMap.neg_apply, norm_neg] using
    injOn_heightFirst_large_of_horizontalMono (f := -f) hB hf.neg hmono hconn

/-- The decreasing analogue of `injOn_sideFirst_large_of_verticalMono`. -/
lemma injOn_sideFirst_large_of_verticalAnti {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hanti : VerticalAntiOn f B) (hconn : OrdConnectedVertical B) :
    InjOn (sideFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖}) := by
  apply injOn_sideFirst_neg
  have hmono : VerticalMonoOn (-f) B := by
    intro x
    exact (hanti x).neg
  simpa only [fderiv_neg, ContinuousLinearMap.neg_apply, norm_neg] using
    injOn_sideFirst_large_of_verticalMono (f := -f) hB hf.neg hmono hconn

/-- Finite area with each coordinate family either increasing or decreasing.
No derivative bound or strict monotonicity is assumed. -/
theorem H_surface_ne_top_of_coordinateMonoOrAnti
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hmonoX : HorizontalMonoOn f B ∨ HorizontalAntiOn f B)
    (hmonoY : VerticalMonoOn f B ∨ VerticalAntiOn f B)
    (hconnX : OrdConnectedHorizontal B) (hconnY : OrdConnectedVertical B) :
    H 3 2 (surfaceParam f '' B) ≠ ⊤ := by
  apply H_surface_ne_top_of_large_injective_coordinate_projections
    hB hBbdd hf hfbbdd
  · rcases hmonoX with hmono | hanti
    · exact injOn_heightFirst_large_of_horizontalMono hB hf hmono hconnX
    · exact injOn_heightFirst_large_of_horizontalAnti hB hf hanti hconnX
  · rcases hmonoY with hmono | hanti
    · exact injOn_sideFirst_large_of_verticalMono hB hf hmono hconnY
    · exact injOn_sideFirst_large_of_verticalAnti hB hf hanti hconnY

/-- `graphOn` form of signed coordinate-monotone finite area. -/
theorem H_graphOn_ne_top_of_coordinateMonoOrAnti
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hmonoX : HorizontalMonoOn f B ∨ HorizontalAntiOn f B)
    (hmonoY : VerticalMonoOn f B ∨ VerticalAntiOn f B)
    (hconnX : OrdConnectedHorizontal B) (hconnY : OrdConnectedVertical B) :
    H 3 2 (graphOn f ∩ {p | init p ∈ B}) ≠ ⊤ := by
  rw [← surfaceParam_image_eq_graphOn]
  exact H_surface_ne_top_of_coordinateMonoOrAnti
    hB hBbdd hf hfbbdd hmonoX hmonoY hconnX hconnY

lemma horizontalMonoOn_of_deriv_nonneg {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (hconn : OrdConnectedHorizontal B)
    (hsign : ∀ p ∈ B, 0 ≤ (fderiv ℝ f p) ![1, 0]) : HorizontalMonoOn f B := by
  intro y
  let S : Set ℝ := {x | ![x, y] ∈ B}
  have hc : Continuous (fun x : ℝ => (![x, y] : Plane)) := by fun_prop
  have hSo : IsOpen S := hB.preimage hc
  have hderiv (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (fun x => f ![x, y]) ((fderiv ℝ f ![x, y]) ![1, 0]) x :=
    hasDerivAt_horizontalSlice
      ((hf.contDiffAt (hB.mem_nhds hx)).differentiableAt one_ne_zero)
  apply monotoneOn_of_deriv_nonneg (hconn y).convex
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · rw [hSo.interior_eq]
    intro x hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [hSo.interior_eq]
    intro x hx
    rw [(hderiv x hx).deriv]
    exact hsign _ hx

lemma horizontalAntiOn_of_deriv_nonpos {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (hconn : OrdConnectedHorizontal B)
    (hsign : ∀ p ∈ B, (fderiv ℝ f p) ![1, 0] ≤ 0) : HorizontalAntiOn f B := by
  intro y
  let S : Set ℝ := {x | ![x, y] ∈ B}
  have hc : Continuous (fun x : ℝ => (![x, y] : Plane)) := by fun_prop
  have hSo : IsOpen S := hB.preimage hc
  have hderiv (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (fun x => f ![x, y]) ((fderiv ℝ f ![x, y]) ![1, 0]) x :=
    hasDerivAt_horizontalSlice
      ((hf.contDiffAt (hB.mem_nhds hx)).differentiableAt one_ne_zero)
  apply antitoneOn_of_deriv_nonpos (hconn y).convex
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · rw [hSo.interior_eq]
    intro x hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [hSo.interior_eq]
    intro x hx
    rw [(hderiv x hx).deriv]
    exact hsign _ hx

lemma verticalMonoOn_of_deriv_nonneg {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (hconn : OrdConnectedVertical B)
    (hsign : ∀ p ∈ B, 0 ≤ (fderiv ℝ f p) ![0, 1]) : VerticalMonoOn f B := by
  intro x
  let S : Set ℝ := {y | ![x, y] ∈ B}
  have hc : Continuous (fun y : ℝ => (![x, y] : Plane)) := by fun_prop
  have hSo : IsOpen S := hB.preimage hc
  have hderiv (y : ℝ) (hy : y ∈ S) :
      HasDerivAt (fun y => f ![x, y]) ((fderiv ℝ f ![x, y]) ![0, 1]) y :=
    hasDerivAt_verticalSlice
      ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt one_ne_zero)
  apply monotoneOn_of_deriv_nonneg (hconn x).convex
  · intro y hy
    exact (hderiv y hy).continuousAt.continuousWithinAt
  · rw [hSo.interior_eq]
    intro y hy
    exact (hderiv y hy).differentiableAt.differentiableWithinAt
  · rw [hSo.interior_eq]
    intro y hy
    rw [(hderiv y hy).deriv]
    exact hsign _ hy

lemma verticalAntiOn_of_deriv_nonpos {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (hconn : OrdConnectedVertical B)
    (hsign : ∀ p ∈ B, (fderiv ℝ f p) ![0, 1] ≤ 0) : VerticalAntiOn f B := by
  intro x
  let S : Set ℝ := {y | ![x, y] ∈ B}
  have hc : Continuous (fun y : ℝ => (![x, y] : Plane)) := by fun_prop
  have hSo : IsOpen S := hB.preimage hc
  have hderiv (y : ℝ) (hy : y ∈ S) :
      HasDerivAt (fun y => f ![x, y]) ((fderiv ℝ f ![x, y]) ![0, 1]) y :=
    hasDerivAt_verticalSlice
      ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt one_ne_zero)
  apply antitoneOn_of_deriv_nonpos (hconn x).convex
  · intro y hy
    exact (hderiv y hy).continuousAt.continuousWithinAt
  · rw [hSo.interior_eq]
    intro y hy
    exact (hderiv y hy).differentiableAt.differentiableWithinAt
  · rw [hSo.interior_eq]
    intro y hy
    rw [(hderiv y hy).deriv]
    exact hsign _ hy



/-- A function has one non-strict sign on a set. -/
def HasConstSignOn {n : ℕ} (g : Space n → ℝ) (C : Set (Space n)) : Prop :=
  (∀ p ∈ C, 0 ≤ g p) ∨ (∀ p ∈ C, g p ≤ 0)

lemma hasConstSignOn_of_partitions {n : ℕ} {g : Space n → ℝ}
    {D : Finset (Set (Space n))} {C : Set (Space n)} (hCD : C ∈ D)
    (hpos : Partitions D {p | 0 < g p}) (hneg : Partitions D {p | g p < 0}) :
    HasConstSignOn g C := by
  rcases hpos C hCD with hp | hp
  · exact Or.inl fun p hpC => (hp hpC).le
  · rcases hneg C hCD with hn | hn
    · exact Or.inr fun p hpC => (hn hpC).le
    · refine Or.inl fun p hpC => le_of_not_gt ?_
      intro hpn
      exact Set.disjoint_left.mp hn hpC hpn

lemma fderivCoord_plane_zero (f : Plane → ℝ) (p : Plane) :
    DefinableFDeriv.fderivCoord f p 0 = (fderiv ℝ f p) ![1, 0] := by
  simp only [DefinableFDeriv.fderivCoord, DefinableFDeriv.clmCoords]
  congr 1
  funext i
  fin_cases i <;> simp [Pi.single_apply]

lemma fderivCoord_plane_one (f : Plane → ℝ) (p : Plane) :
    DefinableFDeriv.fderivCoord f p 1 = (fderiv ℝ f p) ![0, 1] := by
  simp only [DefinableFDeriv.fderivCoord, DefinableFDeriv.clmCoords]
  congr 1
  funext i
  fin_cases i <;> simp [Pi.single_apply]

/-- Finite area from one constant sign for each coordinate partial. -/
theorem H_graphOn_ne_top_of_constSign_partials
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hx : HasConstSignOn (fun p => (fderiv ℝ f p) ![1, 0]) B)
    (hy : HasConstSignOn (fun p => (fderiv ℝ f p) ![0, 1]) B)
    (hconnX : OrdConnectedHorizontal B) (hconnY : OrdConnectedVertical B) :
    H 3 2 (graphOn f ∩ {p | init p ∈ B}) ≠ ⊤ := by
  apply H_graphOn_ne_top_of_coordinateMonoOrAnti hB hBbdd hf hfbbdd
  · rcases hx with hx | hx
    · exact Or.inl (horizontalMonoOn_of_deriv_nonneg hB hf hconnX hx)
    · exact Or.inr (horizontalAntiOn_of_deriv_nonpos hB hf hconnX hx)
  · rcases hy with hy | hy
    · exact Or.inl (verticalMonoOn_of_deriv_nonneg hB hf hconnY hy)
    · exact Or.inr (verticalAntiOn_of_deriv_nonpos hB hf hconnY hy)
  · exact hconnX
  · exact hconnY

/-- Surface-image form of `H_graphOn_ne_top_of_constSign_partials`. -/
theorem H_surface_ne_top_of_constSign_partials
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hx : HasConstSignOn (fun p => (fderiv ℝ f p) ![1, 0]) B)
    (hy : HasConstSignOn (fun p => (fderiv ℝ f p) ![0, 1]) B)
    (hconnX : OrdConnectedHorizontal B) (hconnY : OrdConnectedVertical B) :
    H 3 2 (surfaceParam f '' B) ≠ ⊤ := by
  rw [surfaceParam_image_eq_graphOn]
  exact H_graphOn_ne_top_of_constSign_partials
    hB hBbdd hf hfbbdd hx hy hconnX hconnY



lemma graphOn_inter_cyl {n : ℕ} (f : Space n → ℝ) (C : Set (Space n)) :
    graphOn f ∩ {p | init p ∈ C} =
      {p | init p ∈ C ∧ lastCoord p = f (init p)} := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, graphOn, and_comm, eq_comm]

lemma graphOn_inter_cyl_mono {n : ℕ} {f : Space n → ℝ} {C D : Set (Space n)}
    (h : C ⊆ D) : graphOn f ∩ {p | init p ∈ C} ⊆ graphOn f ∩ {p | init p ∈ D} := by
  intro p hp
  exact ⟨hp.1, h hp.2⟩

lemma HasConstSignOn.mono {n : ℕ} {g : Space n → ℝ} {C D : Set (Space n)}
    (h : HasConstSignOn g D) (hCD : C ⊆ D) : HasConstSignOn g C := by
  rcases h with h | h
  · exact Or.inl fun p hp => h p (hCD hp)
  · exact Or.inr fun p hp => h p (hCD hp)

lemma isBounded_graphOn_inter_cyl_of_surface {C : Set Plane} {f : Plane → ℝ}
    (hCbdd : Bornology.IsBounded C) (hfbbdd : Bornology.IsBounded (f '' C)) :
    Bornology.IsBounded (graphOn f ∩ {p | init p ∈ C}) := by
  rw [← surfaceParam_image_eq_graphOn, ← Bornology.forall_isBounded_image_eval_iff]
  intro i
  fin_cases i
  · convert hCbdd.image_eval (0 : Fin 2) using 1
    simp [surfaceParam, image_image, Function.comp_def]
  · convert hCbdd.image_eval (1 : Fin 2) using 1
    simp [surfaceParam, image_image, Function.comp_def]
  · convert hfbbdd using 1
    simp [surfaceParam, image_image, Function.comp_def]

lemma definable_graphOn_cyl {S : OMinStructure} {n : ℕ} {f : Space n → ℝ}
    (hfdef : S.Definable (n + 1) (graphOn f)) {C : Set (Space n)}
    (hC : S.Definable n C) : S.Definable (n + 1) (graphOn f ∩ {p | init p ∈ C}) :=
  definable_inter' (S := S) hfdef (definable_cylinder (S := S) hC)


lemma definable_pos_of_graphOn {S : OMinStructure} {n : ℕ} {g : Space n → ℝ}
    (hg : S.Definable (n + 1) (graphOn g)) : S.Definable n {x | 0 < g x} := by
  have hp : S.Definable (n + 1) {p : Space (n + 1) | 0 < lastCoord p} :=
    def_coord_const_lt S (n := n + 1) 0 (Fin.last n)
  have hi : S.Definable (n + 1) (graphOn g ∩ {p : Space (n + 1) | 0 < lastCoord p}) :=
    definable_inter' (S := S) hg hp
  have hproj := definable_projLast S 1 hi
  convert hproj using 2
  ext x
  change 0 < g x ↔ ∃ z : Space 1, g (init (pair x z)) = lastCoord (pair x z) ∧
    0 < lastCoord (pair x z)
  constructor
  · intro hx
    refine ⟨(fun _ : Fin 1 => g x), ?_, ?_⟩
    · simp
    · simpa using hx
  · rintro ⟨z, hz, hzpos⟩
    simp only [init_pair_one, lastCoord_pair_one] at hz hzpos
    rw [hz]
    exact hzpos

lemma definable_neg_of_graphOn {S : OMinStructure} {n : ℕ} {g : Space n → ℝ}
    (hg : S.Definable (n + 1) (graphOn g)) : S.Definable n {x | g x < 0} := by
  have hp : S.Definable (n + 1) {p : Space (n + 1) | lastCoord p < 0} :=
    def_coord_lt_const S (n := n + 1) (Fin.last n) 0
  have hi : S.Definable (n + 1) (graphOn g ∩ {p : Space (n + 1) | lastCoord p < 0}) :=
    definable_inter' (S := S) hg hp
  have hproj := definable_projLast S 1 hi
  convert hproj using 2
  ext x
  change g x < 0 ↔ ∃ z : Space 1, g (init (pair x z)) = lastCoord (pair x z) ∧
    lastCoord (pair x z) < 0
  constructor
  · intro hx
    refine ⟨(fun _ : Fin 1 => g x), ?_, ?_⟩
    · simp
    · simpa using hx
  · rintro ⟨z, hz, hzneg⟩
    simp only [init_pair_one, lastCoord_pair_one] at hz hzneg
    rw [hz]
    exact hzneg


lemma isBounded_base_of_bounded_graph {n : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (h : Bornology.IsBounded {q : Space (n + 1) | init q ∈ X ∧ lastCoord q = f (init q)}) :
    Bornology.IsBounded X := by
  have hb := Ruled.lipschitzWith_init_eval.isBounded_image h
  have himage : init '' {q : Space (n + 1) | init q ∈ X ∧ lastCoord q = f (init q)} = X := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq.1
    · intro hx
      exact ⟨snocPt x (f x), ⟨by simpa using hx, by simp⟩, by simp⟩
  rwa [himage] at hb

lemma isBounded_image_of_bounded_graph {n : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (h : Bornology.IsBounded {q : Space (n + 1) | init q ∈ X ∧ lastCoord q = f (init q)}) :
    Bornology.IsBounded (f '' X) := by
  have heval : LipschitzWith 1 (fun q : Space (n + 1) => lastCoord q) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa [lastCoord] using dist_le_pi_dist p q (Fin.last n)
  have hb := heval.isBounded_image h
  have himage : lastCoord '' {q : Space (n + 1) | init q ∈ X ∧ lastCoord q = f (init q)} =
      f '' X := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨init q, hq.1, hq.2.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨snocPt x (f x), ⟨by simpa using hx, by simp⟩, by simp⟩
  rwa [himage] at hb

/-- Real-valued cell bands are cells in the interface's EReal-band sense. -/
theorem IsCell.realBand {S : OMinStructure} {n d : ℕ} {X : Set (Space n)}
    (hX : IsCell S n X d) {l u : Space n → ℝ}
    (hl : ContinuousOn l X) (hu : ContinuousOn u X)
    (hld : S.Definable (n + 1) {p | init p ∈ X ∧ lastCoord p = l (init p)})
    (hud : S.Definable (n + 1) {p | init p ∈ X ∧ lastCoord p = u (init p)})
    (hlu : ∀ x ∈ X, l x < u x) :
    IsCell S (n + 1) (TwoDim.realBand X l u) (d + 1) := by
  have hld' : S.Definable (n + 1)
      {p | init p ∈ X ∧ (l (init p) : EReal) = (lastCoord p : EReal)} := by
    convert hld using 1
    ext p
    simp only [Set.mem_setOf_eq, EReal.coe_eq_coe_iff]
    exact and_congr_right fun _ => eq_comm
  have hud' : S.Definable (n + 1)
      {p | init p ∈ X ∧ (u (init p) : EReal) = (lastCoord p : EReal)} := by
    convert hud using 1
    ext p
    simp only [Set.mem_setOf_eq, EReal.coe_eq_coe_iff]
    exact and_congr_right fun _ => eq_comm
  have h := IsCell.ivl hX
    (continuous_coe_real_ereal.comp_continuousOn hl)
    (continuous_coe_real_ereal.comp_continuousOn hu) hld' hud'
    (fun x hx => by
      change (l x : EReal) < (u x : EReal)
      exact_mod_cast hlu x hx)
  convert h using 1
  ext p
  simp only [TwoDim.realBand, Set.mem_setOf_eq, Function.comp_apply, EReal.coe_lt_coe_iff]

lemma definable_graphF_scalarExtension {S : OMinStructure} {X : Set (Space 1)}
    (hX : S.Definable 1 X) {l : Space 1 → ℝ}
    (hlg : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = l (init p)}) :
    S.Definable 2 (graphF (OneDim.scalarExtension X l)) := by
  have hOn : S.Definable 2 (graphOn (extendReal X l)) :=
    definable_graphOn_extendReal hX ((dRealOn_iff (S := S)).mpr hlg)
  rw [OneDim.graphF_scalarExtension]
  exact hOn

/-- A planar band in the usual Cartesian coordinates. -/
def planarBand (I : Set ℝ) (l u : ℝ → ℝ) : Set Plane :=
  {p | p 0 ∈ I ∧ l (p 0) < p 1 ∧ p 1 < u (p 0)}



lemma ordConnected_realView_of_isCell_one {S : OMinStructure}
    {E : Set (Space 1)} (hE : IsCell S 1 E 1) : OrdConnected (realView E) := by
  cases hE with
  | interval a b hab =>
      have h : realView {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} =
          ((↑) : ℝ → EReal) ⁻¹' Ioo a b := rfl
      rw [h]
      exact ordConnected_Ioo.preimage_mono EReal.coe_strictMono.monotone
  | graph hX hf hd => cases hX
  | ivl hX hf hg hfd hgd hfg => cases hX

lemma realBand_eq_planarBand {X E : Set (Space 1)} (l u : Space 1 → ℝ)
    (hEX : E ⊆ X) :
    TwoDim.realBand E l u = planarBand (realView E)
      (OneDim.scalarExtension X l) (OneDim.scalarExtension X u) := by
  have hi (p : Plane) : init p = OneDim.oneReal (p 0) := by
    funext i
    fin_cases i
    rfl
  have hlast (p : Plane) : lastCoord p = p 1 := rfl
  ext p
  rw [show TwoDim.realBand E l u = {p | init p ∈ E ∧ l (init p) < lastCoord p ∧
    lastCoord p < u (init p)} from rfl]
  simp only [Set.mem_setOf_eq, planarBand]
  rw [hi p, hlast p, ← mem_realView]
  constructor
  · rintro ⟨hpE, hpl, hpu⟩
    have hpX : (fun _ : Fin 1 => p 0) ∈ X := hEX hpE
    refine ⟨hpE, ?_, ?_⟩
    · change extendReal X l (fun _ : Fin 1 => p 0) < p 1
      rw [extendReal_of_mem hpX]
      exact hpl
    · change p 1 < extendReal X u (fun _ : Fin 1 => p 0)
      rw [extendReal_of_mem hpX]
      exact hpu
  · rintro ⟨hpE, hpl, hpu⟩
    have hpX : (fun _ : Fin 1 => p 0) ∈ X := hEX hpE
    change extendReal X l (fun _ : Fin 1 => p 0) < p 1 at hpl
    change p 1 < extendReal X u (fun _ : Fin 1 => p 0) at hpu
    rw [extendReal_of_mem hpX] at hpl
    rw [extendReal_of_mem hpX] at hpu
    exact ⟨hpE, hpl, hpu⟩

lemma ordConnectedVertical_planarBand (I : Set ℝ) (l u : ℝ → ℝ) :
    OrdConnectedVertical (planarBand I l u) := by
  intro x
  constructor
  intro a ha b hb z hz
  change x ∈ I ∧ l x < a ∧ a < u x at ha
  change x ∈ I ∧ l x < b ∧ b < u x at hb
  change x ∈ I ∧ l x < z ∧ z < u x
  exact ⟨ha.1, lt_of_lt_of_le ha.2.1 hz.1, lt_of_le_of_lt hz.2 hb.2.2⟩

lemma ordConnectedHorizontal_planarBand {I : Set ℝ} {l u : ℝ → ℝ}
    (hI : OrdConnected I)
    (hl : MonotoneOn l I ∨ AntitoneOn l I)
    (hu : MonotoneOn u I ∨ AntitoneOn u I) :
    OrdConnectedHorizontal (planarBand I l u) := by
  intro y
  constructor
  intro a ha b hb x hx
  change a ∈ I ∧ l a < y ∧ y < u a at ha
  change b ∈ I ∧ l b < y ∧ y < u b at hb
  have hxI : x ∈ I := hI.out ha.1 hb.1 hx
  change x ∈ I ∧ l x < y ∧ y < u x
  refine ⟨hxI, ?_, ?_⟩
  · rcases le_total a b with hab | hba
    · rcases hl with hl | hl
      · exact (hl hxI hb.1 hx.2).trans_lt hb.2.1
      · exact (hl ha.1 hxI hx.1).trans_lt ha.2.1
    · have hab' : a = b := le_antisymm (hx.1.trans hx.2) hba
      subst b
      have hax : x = a := le_antisymm hx.2 hx.1
      subst x
      exact ha.2.1
  · rcases le_total a b with hab | hba
    · rcases hu with hu | hu
      · exact ha.2.2.trans_le (hu ha.1 hxI hx.1)
      · exact hb.2.2.trans_le (hu hxI hb.1 hx.2)
    · have hab' : a = b := le_antisymm (hx.1.trans hx.2) hba
      subst b
      have hax : x = a := le_antisymm hx.2 hx.1
      subst x
      exact ha.2.2

/-- Finite area on a monotone-boundary planar band with signed partials. -/
theorem H_graphOn_ne_top_planarBand_of_constSign_partials
    {f : Plane → ℝ} {I : Set ℝ} {l u : ℝ → ℝ}
    (hB : IsOpen (planarBand I l u)) (hBbdd : Bornology.IsBounded (planarBand I l u))
    (hf : ContDiffOn ℝ 1 f (planarBand I l u))
    (hfbbdd : Bornology.IsBounded (f '' planarBand I l u))
    (hx : HasConstSignOn (fun p => (fderiv ℝ f p) ![1, 0]) (planarBand I l u))
    (hy : HasConstSignOn (fun p => (fderiv ℝ f p) ![0, 1]) (planarBand I l u))
    (hI : OrdConnected I) (hl : MonotoneOn l I ∨ AntitoneOn l I)
    (hu : MonotoneOn u I ∨ AntitoneOn u I) :
    H 3 2 (graphOn f ∩ {p | init p ∈ planarBand I l u}) ≠ ⊤ :=
  H_graphOn_ne_top_of_constSign_partials hB hBbdd hf hfbbdd hx hy
    (ordConnectedHorizontal_planarBand hI hl hu) (ordConnectedVertical_planarBand I l u)



/-- Graph finiteness on a band over an index-one subcell with monotone sides. -/
theorem H_graphOn_ne_top_realBand_of_monotone_boundaries
    (S : OMinStructure) {X E : Set (Space 1)} {l u : Space 1 → ℝ}
    (hE : IsCell S 1 E 1) (hEX : E ⊆ X)
    (hl : ContinuousOn l X) (hu : ContinuousOn u X)
    (hld : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = l (init p)})
    (hud : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = u (init p)})
    (hlu : ∀ x ∈ X, l x < u x) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ 1 f (TwoDim.realBand X l u))
    (hCbdd : Bornology.IsBounded (TwoDim.realBand X l u))
    (hfbbdd : Bornology.IsBounded (f '' TwoDim.realBand X l u))
    (hx : HasConstSignOn (fun p => (fderiv ℝ f p) ![1, 0]) (TwoDim.realBand X l u))
    (hy : HasConstSignOn (fun p => (fderiv ℝ f p) ![0, 1]) (TwoDim.realBand X l u))
    (hlm : MonotoneOn (OneDim.scalarExtension X l) (realView E) ∨
      AntitoneOn (OneDim.scalarExtension X l) (realView E))
    (hum : MonotoneOn (OneDim.scalarExtension X u) (realView E) ∨
      AntitoneOn (OneDim.scalarExtension X u) (realView E)) :
    H 3 2 (graphOn f ∩ {p | init p ∈ TwoDim.realBand E l u}) ≠ ⊤ := by
  have hEd : S.Definable 1 E := IsCell.definable S hE
  have hband : IsCell S 2 (TwoDim.realBand E l u) 2 := by
    apply IsCell.realBand hE (hl.mono hEX) (hu.mono hEX)
    · exact definable_graphOn_subset hEX hld hEd
    · exact definable_graphOn_subset hEX hud hEd
    · exact fun x hx => hlu x (hEX hx)
  have hsub : TwoDim.realBand E l u ⊆ TwoDim.realBand X l u := by
    rintro p ⟨hpE, hpl, hpu⟩
    exact ⟨hEX hpE, hpl, hpu⟩
  rw [realBand_eq_planarBand l u hEX]
  apply H_graphOn_ne_top_planarBand_of_constSign_partials
  · rw [← realBand_eq_planarBand l u hEX]
    exact IsCell.isOpen_of_index_eq hband rfl
  · apply hCbdd.subset
    rw [← realBand_eq_planarBand l u hEX]
    exact hsub
  · rw [← realBand_eq_planarBand l u hEX]
    exact hf.mono hsub
  · rw [← realBand_eq_planarBand l u hEX]
    exact hfbbdd.subset (image_mono hsub)
  · rw [← realBand_eq_planarBand l u hEX]
    exact hx.mono hsub
  · rw [← realBand_eq_planarBand l u hEX]
    exact hy.mono hsub
  · exact ordConnected_realView_of_isCell_one hE
  · exact hlm
  · exact hum

/-- The graph over a band based on an index-zero subcell is H²-null. -/
theorem measure_eq_zero_graphOn_realBand_of_base_index_zero
    (S : OMinStructure) {X E : Set (Space 1)} {l u : Space 1 → ℝ}
    (hE : IsCell S 1 E 0) (hEX : E ⊆ X)
    (hl : ContinuousOn l X) (hu : ContinuousOn u X)
    (hld : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = l (init p)})
    (hud : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = u (init p)})
    (hlu : ∀ x ∈ X, l x < u x) {f : Plane → ℝ}
    (hfdef : S.Definable 3 (graphOn f))
    (hf : ContDiffOn ℝ 1 f (TwoDim.realBand X l u))
    (hCbdd : Bornology.IsBounded (TwoDim.realBand X l u))
    (hfbbdd : Bornology.IsBounded (f '' TwoDim.realBand X l u)) :
    H 3 2 (graphOn f ∩ {p | init p ∈ TwoDim.realBand E l u}) = 0 := by
  have hEd : S.Definable 1 E := IsCell.definable S hE
  have hband : IsCell S 2 (TwoDim.realBand E l u) 1 := by
    apply IsCell.realBand hE (hl.mono hEX) (hu.mono hEX)
    · exact definable_graphOn_subset hEX hld hEd
    · exact definable_graphOn_subset hEX hud hEd
    · exact fun x hx => hlu x (hEX hx)
  have hsub : TwoDim.realBand E l u ⊆ TwoDim.realBand X l u := by
    rintro p ⟨hpE, hpl, hpu⟩
    exact ⟨hEX hpE, hpl, hpu⟩
  have hGbdd : Bornology.IsBounded (graphOn f ∩ {p | init p ∈ TwoDim.realBand X l u}) :=
    isBounded_graphOn_inter_cyl_of_surface hCbdd hfbbdd
  rw [graphOn_inter_cyl]
  apply measure_eq_zero_graph_cell_of_index_le_one S hband (by omega)
    (hf.continuousOn.mono hsub)
  · rw [← graphOn_inter_cyl]
    exact definable_graphOn_cyl hfdef (IsCell.definable S hband)
  · rw [← graphOn_inter_cyl]
    exact hGbdd.subset (graphOn_inter_cyl_mono hsub)


/-- **Finite graph area over every bounded real-endpoint band on a one-cell.**
No derivative bound is assumed; the two coordinate partials only need constant signs. -/
theorem H_graphOn_ne_top_realBand_cell_of_constSign_partials
    (S : OMinStructure) {X : Set (Space 1)} (hX : IsCell S 1 X 1)
    {l u : Space 1 → ℝ} (hl : ContinuousOn l X) (hu : ContinuousOn u X)
    (hld : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = l (init p)})
    (hud : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = u (init p)})
    (hlu : ∀ x ∈ X, l x < u x) {f : Plane → ℝ}
    (hfdef : S.Definable 3 (graphOn f))
    (hf : ContDiffOn ℝ 1 f (TwoDim.realBand X l u))
    (hCbdd : Bornology.IsBounded (TwoDim.realBand X l u))
    (hfbbdd : Bornology.IsBounded (f '' TwoDim.realBand X l u))
    (hx : HasConstSignOn (fun p => (fderiv ℝ f p) ![1, 0]) (TwoDim.realBand X l u))
    (hy : HasConstSignOn (fun p => (fderiv ℝ f p) ![0, 1]) (TwoDim.realBand X l u)) :
    H 3 2 (graphOn f ∩ {p | init p ∈ TwoDim.realBand X l u}) ≠ ⊤ := by
  classical
  have hXd : S.Definable 1 X := IsCell.definable S hX
  cases hX with
  | graph hbase hcont hdef => cases hbase
  | ivl hbase hcont1 hcont2 hdef1 hdef2 hlt => cases hbase
  | interval A B hAB =>
    let X : Set (Space 1) := {x : Space 1 | A < (x 0 : EReal) ∧ (x 0 : EReal) < B}
    let T : Set ℝ := {t : ℝ | A < (t : EReal) ∧ (t : EReal) < B}
    have heval : LipschitzWith 1 (fun p : Plane => p 0) := by
      apply LipschitzWith.of_dist_le_mul
      intro p q
      simpa using dist_le_pi_dist p q (0 : Fin 2)
    have hbT : Bornology.IsBounded T := by
      have hb := heval.isBounded_image hCbdd
      have himage : (fun p : Plane => p 0) '' TwoDim.realBand X l u = T := by
        ext t
        constructor
        · rintro ⟨p, ⟨hpX, -, -⟩, rfl⟩
          exact hpX
        · intro ht
          let x : Space 1 := OneDim.oneReal t
          let y : ℝ := (l x + u x) / 2
          have hxy := hlu x ht
          refine ⟨![t, y], ?_, by simp⟩
          refine ⟨ht, ?_, ?_⟩
          · have hmid : l x < y := by dsimp [y]; linarith
            have hi : init (![t, y] : Plane) = x := by
              funext j
              fin_cases j
              rfl
            rw [hi]
            exact hmid
          · have hmid : y < u x := by dsimp [y]; linarith
            have hi : init (![t, y] : Plane) = x := by
              funext j
              fin_cases j
              rfl
            rw [hi]
            exact hmid
      rwa [himage] at hb
    obtain ⟨a, b, hA, hB, hab⟩ :=
      OneDim.exists_real_endpoints_of_bdd hAB hbT.bddAbove hbT.bddBelow
    subst A
    subst B
    have hBV : realView X = Ioo a b := by
      ext t
      change ((a : EReal) < (t : EReal) ∧ (t : EReal) < (b : EReal)) ↔ t ∈ Ioo a b
      exact and_congr EReal.coe_lt_coe_iff EReal.coe_lt_coe_iff
    have hbdFin : (bdSet (realView X)).Finite := by
      rw [← frontier_eq_bdSet, hBV, frontier_Ioo hab]
      simp
    have hlF : S.Definable 2 (graphF (OneDim.scalarExtension X l)) :=
      definable_graphF_scalarExtension hXd hld
    have huF : S.Definable 2 (graphF (OneDim.scalarExtension X u)) :=
      definable_graphF_scalarExtension hXd hud
    obtain ⟨Fl, hFlin, hFl⟩ := exists_breakpoints S hlF hab
    obtain ⟨Fu, hFuin, hFu⟩ := exists_breakpoints S huF hab
    let Ebreak : Finset ℝ := Fl ∪ Fu ∪ hbdFin.toFinset
    let c : Fin Ebreak.card → ℝ := Ebreak.orderEmbOfFin rfl
    have hc : StrictMono c := (Ebreak.orderEmbOfFin rfl).strictMono
    have hcrange : Set.range c = (Ebreak : Set ℝ) := by
      exact Finset.range_orderEmbOfFin Ebreak rfl
    have hbdsub : bdSet (realView X) ⊆ Set.range c := by
      intro z hz
      rw [hcrange]
      have hz' := hbdFin.mem_toFinset.mpr hz
      change z ∈ Ebreak
      exact Finset.mem_union.mpr (Or.inr hz')
    have hpart : Partitions (cellsOfCut c) X := partitions_cellsOfCut hc hbdsub
    let V : Set (Set (Space 1)) := {E | E ∈ cellsOfCut c ∧ E ⊆ X}
    have hVf : V.Finite := (cellsOfCut c).finite_toSet.subset fun E hE => hE.1
    have hcover : graphOn f ∩ {p | init p ∈ TwoDim.realBand X l u} ⊆
        ⋃ E ∈ V, graphOn f ∩ {p | init p ∈ TwoDim.realBand E l u} := by
      intro q hq
      have hpC : init q ∈ TwoDim.realBand X l u := hq.2
      have hxX : init (init q) ∈ X := hpC.1
      obtain ⟨E, hED, hxE⟩ := cellsOfCut_cover hc (init (init q))
      have hEX : E ⊆ X := by
        rcases hpart E hED with hsub | hdisj
        · exact hsub
        · exact (Set.disjoint_left.mp hdisj hxE hxX).elim
      have hpE : init q ∈ TwoDim.realBand E l u := ⟨hxE, hpC.2.1, hpC.2.2⟩
      simp only [Set.mem_iUnion]
      exact ⟨E, ⟨hED, hEX⟩, hq.1, hpE⟩
    apply ne_top_of_le_ne_top ?_ (measure_mono hcover)
    apply measure_biUnion_ne_top hVf
    intro E hEV
    rcases hEV with ⟨hED, hEX⟩
    rcases mem_cellsOfCut.mp hED with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hE : IsCell S 1 (cutIvl c i) 1 := isCell_cutIvl S hc i
      have hsubI : realView (cutIvl c i) ⊆ Ioo a b := by
        intro t ht
        have htE : OneDim.oneReal t ∈ cutIvl c i :=
          (mem_realView (x := OneDim.oneReal t)).mp ht
        have htX : t ∈ realView X :=
          (mem_realView (x := OneDim.oneReal t)).mpr (hEX htE)
        rwa [hBV] at htX
      have hAbove : BddAbove {t : ℝ | decompEndLeft c i < (t : EReal) ∧
          (t : EReal) < decompEndRight c i} := by
        refine ⟨b, fun t ht => ?_⟩
        have ht' : t ∈ realView (cutIvl c i) := ht
        exact (hsubI ht').2.le
      have hBelow : BddBelow {t : ℝ | decompEndLeft c i < (t : EReal) ∧
          (t : EReal) < decompEndRight c i} := by
        refine ⟨a, fun t ht => ?_⟩
        have ht' : t ∈ realView (cutIvl c i) := ht
        exact (hsubI ht').1.le
      obtain ⟨x, y, hxLeft, hyRight, hxy⟩ := OneDim.exists_real_endpoints_of_bdd
        (decompEndLeft_lt_decompEndRight c hc i) hAbove hBelow
      have hEV : realView (cutIvl c i) = Ioo x y := by
        ext t
        change (decompEndLeft c i < (t : EReal) ∧
          (t : EReal) < decompEndRight c i) ↔ t ∈ Ioo x y
        rw [hxLeft, hyRight]
        exact and_congr EReal.coe_lt_coe_iff EReal.coe_lt_coe_iff
      have hIcc : Icc x y ⊆ Icc a b := by
        rw [← closure_Ioo hxy.ne]
        apply closure_minimal _ isClosed_Icc
        intro t ht
        have ht' : t ∈ realView (cutIvl c i) := by rw [hEV]; exact ht
        exact ⟨(hsubI ht').1.le, (hsubI ht').2.le⟩
      have hxab : a ≤ x ∧ x ≤ b := hIcc ⟨le_rfl, hxy.le⟩
      have hyab : a ≤ y ∧ y ≤ b := hIcc ⟨hxy.le, le_rfl⟩
      have havoidL : ∀ z ∈ Fl, ¬ (x < z ∧ z < y) := by
        intro z hzF hz
        have hzrange : z ∈ Set.range c := by
          rw [hcrange]
          simp [Ebreak, hzF]
        have hzview : z ∈ realView (cutIvl c i) := by rw [hEV]; exact hz
        have hzE : OneDim.oneReal z ∈ cutIvl c i :=
          (mem_realView (x := OneDim.oneReal z)).mp hzview
        exact (cutIvl_prop hc hzE).1 hzrange
      have havoidU : ∀ z ∈ Fu, ¬ (x < z ∧ z < y) := by
        intro z hzF hz
        have hzrange : z ∈ Set.range c := by
          rw [hcrange]
          simp [Ebreak, hzF]
        have hzview : z ∈ realView (cutIvl c i) := by rw [hEV]; exact hz
        have hzE : OneDim.oneReal z ∈ cutIvl c i :=
          (mem_realView (x := OneDim.oneReal z)).mp hzview
        exact (cutIvl_prop hc hzE).1 hzrange
      have hregL := (hFl x y hxab.1 hxy hyab.2 havoidL).2
      have hregU := (hFu x y hxab.1 hxy hyab.2 havoidU).2
      have hlm : MonotoneOn (OneDim.scalarExtension X l) (realView (cutIvl c i)) ∨
          AntitoneOn (OneDim.scalarExtension X l) (realView (cutIvl c i)) := by
        rw [hEV]
        rcases hregL with hconst | hmono | hanti
        · exact Or.inl fun u hu v hv _ => le_of_eq (hconst u hu v hv)
        · exact Or.inl hmono.monotoneOn
        · exact Or.inr hanti.antitoneOn
      have hum : MonotoneOn (OneDim.scalarExtension X u) (realView (cutIvl c i)) ∨
          AntitoneOn (OneDim.scalarExtension X u) (realView (cutIvl c i)) := by
        rw [hEV]
        rcases hregU with hconst | hmono | hanti
        · exact Or.inl fun u hu v hv _ => le_of_eq (hconst u hu v hv)
        · exact Or.inl hmono.monotoneOn
        · exact Or.inr hanti.antitoneOn
      exact H_graphOn_ne_top_realBand_of_monotone_boundaries S hE hEX hl hu hld hud hlu
        hf hCbdd hfbbdd hx hy hlm hum
    · rw [measure_eq_zero_graphOn_realBand_of_base_index_zero S (isCell_cutPt S i)
        hEX hl hu hld hud hlu hfdef hf hCbdd hfbbdd]
      exact ENNReal.zero_ne_top


/-- EReal-cell form of `H_graphOn_ne_top_realBand_cell_of_constSign_partials`. -/
theorem H_graphOn_ne_top_erealBand_cell_of_constSign_partials
    (S : OMinStructure) {X : Set (Space 1)} (hX : IsCell S 1 X 1)
    {F G : Space 1 → EReal} (hFc : ContinuousOn F X) (hGc : ContinuousOn G X)
    (hFd : S.Definable 2 {p : Space 2 | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)})
    (hGd : S.Definable 2 {p : Space 2 | init p ∈ X ∧ G (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, F x < G x) {f : Plane → ℝ}
    (hfdef : S.Definable 3 (graphOn f))
    (hf : ContDiffOn ℝ 1 f (TwoDim.erealBand X F G))
    (hCbdd : Bornology.IsBounded (TwoDim.erealBand X F G))
    (hfbbdd : Bornology.IsBounded (f '' TwoDim.erealBand X F G))
    (hx : HasConstSignOn (fun p => (fderiv ℝ f p) ![1, 0]) (TwoDim.erealBand X F G))
    (hy : HasConstSignOn (fun p => (fderiv ℝ f p) ![0, 1]) (TwoDim.erealBand X F G)) :
    H 3 2 (graphOn f ∩ {p | init p ∈ TwoDim.erealBand X F G}) ≠ ⊤ := by
  let l : Space 1 → ℝ := fun x => (F x).toReal
  let u : Space 1 → ℝ := fun x => (G x).toReal
  have hfinite := TwoDim.finite_endpoints_of_bounded_erealBand hfg hCbdd
  have hset : TwoDim.erealBand X F G = TwoDim.realBand X l u := by
    ext p
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite (init p) hx
      have hfl : (l (init p) : EReal) = F (init p) := EReal.coe_toReal hFt hFb
      have hgu : (u (init p) : EReal) = G (init p) := EReal.coe_toReal hGt hGb
      rw [← hfl] at hlo
      rw [← hgu] at hhi
      exact ⟨hx, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · rintro ⟨hx, hlo, hhi⟩
      obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite (init p) hx
      have hfl : (l (init p) : EReal) = F (init p) := EReal.coe_toReal hFt hFb
      have hgu : (u (init p) : EReal) = G (init p) := EReal.coe_toReal hGt hGb
      refine ⟨hx, ?_, ?_⟩
      · rw [← hfl]
        exact_mod_cast hlo
      · rw [← hgu]
        exact_mod_cast hhi
  have hld : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = l (init p)} := by
    have hsetl : {p : Space 2 | init p ∈ X ∧ lastCoord p = l (init p)} =
        {p : Space 2 | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)} := by
      ext p
      constructor
      · rintro ⟨hx, hval⟩
        obtain ⟨hFt, hFb, -⟩ := hfinite (init p) hx
        have hc := congrArg (fun r : ℝ => (r : EReal)) hval
        rw [show (l (init p) : EReal) = F (init p) from EReal.coe_toReal hFt hFb] at hc
        exact ⟨hx, hc.symm⟩
      · rintro ⟨hx, hval⟩
        obtain ⟨hFt, hFb, -⟩ := hfinite (init p) hx
        refine ⟨hx, ?_⟩
        have hc : (lastCoord p : EReal) = (l (init p) : EReal) := by
          rw [EReal.coe_toReal hFt hFb, hval]
        exact_mod_cast hc
    rw [hsetl]
    exact hFd
  have hud : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = u (init p)} := by
    have hsetu : {p : Space 2 | init p ∈ X ∧ lastCoord p = u (init p)} =
        {p : Space 2 | init p ∈ X ∧ G (init p) = (lastCoord p : EReal)} := by
      ext p
      constructor
      · rintro ⟨hx, hval⟩
        obtain ⟨-, -, hGt, hGb⟩ := hfinite (init p) hx
        have hc := congrArg (fun r : ℝ => (r : EReal)) hval
        rw [show (u (init p) : EReal) = G (init p) from EReal.coe_toReal hGt hGb] at hc
        exact ⟨hx, hc.symm⟩
      · rintro ⟨hx, hval⟩
        obtain ⟨-, -, hGt, hGb⟩ := hfinite (init p) hx
        refine ⟨hx, ?_⟩
        have hc : (lastCoord p : EReal) = (u (init p) : EReal) := by
          rw [EReal.coe_toReal hGt hGb, hval]
        exact_mod_cast hc
    rw [hsetu]
    exact hGd
  have hlc : ContinuousOn l X := by
    apply EReal.continuousOn_toReal.comp hFc
    intro x hx
    obtain ⟨hFt, hFb, -⟩ := hfinite x hx
    simp [hFt, hFb]
  have huc : ContinuousOn u X := by
    apply EReal.continuousOn_toReal.comp hGc
    intro x hx
    obtain ⟨-, -, hGt, hGb⟩ := hfinite x hx
    simp [hGt, hGb]
  have hlu : ∀ x ∈ X, l x < u x := by
    intro x hx
    obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite x hx
    have hfl : (l x : EReal) = F x := EReal.coe_toReal hFt hFb
    have hgu : (u x : EReal) = G x := EReal.coe_toReal hGt hGb
    have hlt := hfg x hx
    rw [← hfl, ← hgu] at hlt
    exact_mod_cast hlt
  rw [hset] at hf hCbdd hfbbdd hx hy ⊢
  exact H_graphOn_ne_top_realBand_cell_of_constSign_partials S hX hlc huc hld hud hlu
    hfdef hf hCbdd hfbbdd hx hy


/-- Constant-partial-sign finite area over an arbitrary planar index-two cell. -/
theorem H_graphOn_ne_top_cell_two_of_constSign_partials
    (S : OMinStructure) {C : Set Plane} (hC : IsCell S 2 C 2) {f : Plane → ℝ}
    (hfdef : S.Definable 3 (graphOn f))
    (hf : ContDiffOn ℝ 1 f C)
    (hCbdd : Bornology.IsBounded C) (hfbbdd : Bornology.IsBounded (f '' C))
    (hx : HasConstSignOn (fun p => (fderiv ℝ f p) ![1, 0]) C)
    (hy : HasConstSignOn (fun p => (fderiv ℝ f p) ![0, 1]) C) :
    H 3 2 (graphOn f ∩ {p | init p ∈ C}) ≠ ⊤ := by
  cases hC with
  | graph hbase hcont hdef =>
      have hle := IsCell.index_le hbase
      omega
  | ivl hbase hFc hGc hFd hGd hfg =>
      exact H_graphOn_ne_top_erealBand_cell_of_constSign_partials S hbase hFc hGc hFd hGd hfg
        hfdef hf hCbdd hfbbdd hx hy


/-- **H²-finiteness of a bounded definable graph over a planar index-two cell.**
The C¹ refinement and all lower-dimensional contributions are included. -/
theorem H_graph_cell_two_ne_top_of_definable
    (S : OMinStructure) {B : Set Plane} (hB : IsCell S 2 B 2) {f : Plane → ℝ}
    (hfdef : S.Definable 3 (graphOn f))
    (hCbdd : Bornology.IsBounded B) (hfbbdd : Bornology.IsBounded (f '' B)) :
    H 3 2 {q : Space 3 | init q ∈ B ∧ lastCoord q = f (init q)} ≠ ⊤ := by
  classical
  rw [← graphOn_inter_cyl]
  let dx : Plane → ℝ := fun p => DefinableFDeriv.fderivCoord f p 0
  let dy : Plane → ℝ := fun p => DefinableFDeriv.fderivCoord f p 1
  let Axp : Set Plane := {p | 0 < dx p}
  let Axn : Set Plane := {p | dx p < 0}
  let Ayp : Set Plane := {p | 0 < dy p}
  let Ayn : Set Plane := {p | dy p < 0}
  let As : Finset (Set Plane) := {Axp, Axn, Ayp, Ayn}
  have hdx : S.Definable 3 (graphOn dx) :=
    DefinableFDeriv.definable_fderivCoord_apply_graph S hfdef 0
  have hdy : S.Definable 3 (graphOn dy) :=
    DefinableFDeriv.definable_fderivCoord_apply_graph S hfdef 1
  have hAs : ∀ A ∈ As, S.Definable 2 A := by
    intro A hA
    simp only [As, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact definable_pos_of_graphOn hdx
    · exact definable_neg_of_graphOn hdx
    · exact definable_pos_of_graphOn hdy
    · exact definable_neg_of_graphOn hdy
  obtain ⟨D, hDadapt, hDsign, hDcont⟩ :=
    BandStep.c1RefinedBase_pos_all_proved S 2 (by omega) As {f} B hAs
      (by simpa using hfdef) (IsCell.definable S hB)
  let V : Set (Set Plane) := {C | C ∈ D ∧ C ⊆ B}
  have hVf : V.Finite := D.finite_toSet.subset fun C hC => hC.1
  have hGbdd : Bornology.IsBounded (graphOn f ∩ {p | init p ∈ B}) :=
    isBounded_graphOn_inter_cyl_of_surface hCbdd hfbbdd
  have hcover : graphOn f ∩ {p | init p ∈ B} ⊆
      ⋃ C ∈ V, graphOn f ∩ {p | init p ∈ C} := by
    intro q hq
    obtain ⟨C, hCD, hqC⟩ := hDadapt.2.2.1 (init q)
    have hCB : C ⊆ B := by
      rcases hDadapt.2.2.2 C hCD with hsub | hdisj
      · exact hsub
      · exact (Set.disjoint_left.mp hdisj hqC hq.2).elim
    simp only [Set.mem_iUnion]
    exact ⟨C, ⟨hCD, hCB⟩, hq.1, hqC⟩
  apply ne_top_of_le_ne_top ?_ (measure_mono hcover)
  apply measure_biUnion_ne_top hVf
  intro C hCV
  rcases hCV with ⟨hCD, hCB⟩
  obtain ⟨e, hC⟩ := hDadapt.1 C hCD
  have hfC : ContDiffOn ℝ 1 f C := hDcont C hCD f (by simp)
  by_cases he : e = 2
  · subst e
    have hx' : HasConstSignOn dx C :=
      hasConstSignOn_of_partitions hCD (hDsign Axp (by simp [As]))
        (hDsign Axn (by simp [As]))
    have hy' : HasConstSignOn dy C :=
      hasConstSignOn_of_partitions hCD (hDsign Ayp (by simp [As]))
        (hDsign Ayn (by simp [As]))
    have hx : HasConstSignOn (fun p => (fderiv ℝ f p) ![1, 0]) C := by
      simpa only [dx, fderivCoord_plane_zero] using hx'
    have hy : HasConstSignOn (fun p => (fderiv ℝ f p) ![0, 1]) C := by
      simpa only [dy, fderivCoord_plane_one] using hy'
    exact H_graphOn_ne_top_cell_two_of_constSign_partials S hC hfdef hfC
      (hCbdd.subset hCB) (hfbbdd.subset (image_mono hCB)) hx hy
  · have he1 : e ≤ 1 := by have := IsCell.index_le hC; omega
    rw [graphOn_inter_cyl]
    rw [measure_eq_zero_graph_cell_of_index_le_one S hC he1 hfC.continuousOn]
    · exact ENNReal.zero_ne_top
    · rw [← graphOn_inter_cyl]
      exact definable_graphOn_cyl hfdef (IsCell.definable S hC)
    · rw [← graphOn_inter_cyl]
      exact hGbdd.subset (graphOn_inter_cyl_mono hCB)


/-- Restricted-definable-graph form of the planar H²-finiteness theorem. -/
theorem H_graph_cell_two_ne_top_of_definableOn
    (S : OMinStructure) {B : Set Plane} (hB : IsCell S 2 B 2) {f : Plane → ℝ}
    (hfdef : S.Definable 3 {q : Space 3 | init q ∈ B ∧ lastCoord q = f (init q)})
    (hgbdd : Bornology.IsBounded {q : Space 3 | init q ∈ B ∧ lastCoord q = f (init q)}) :
    H 3 2 {q : Space 3 | init q ∈ B ∧ lastCoord q = f (init q)} ≠ ⊤ := by
  let g : Plane → ℝ := extendReal B f
  have hgdef : S.Definable 3 (graphOn g) := definable_graphOn_extendReal
    (IsCell.definable S hB) ((dRealOn_iff (S := S)).mpr hfdef)
  have hCbdd : Bornology.IsBounded B := isBounded_base_of_bounded_graph hgbdd
  have hfbbdd : Bornology.IsBounded (f '' B) := isBounded_image_of_bounded_graph hgbdd
  have hgimg : g '' B = f '' B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have heq : g x = f x := extendReal_of_mem (A := B) (f := f) (x := x) hx
      exact ⟨x, hx, heq.symm⟩
    · rintro ⟨x, hx, rfl⟩
      have heq : g x = f x := extendReal_of_mem (A := B) (f := f) (x := x) hx
      exact ⟨x, hx, heq⟩
  have hset : {q : Space 3 | init q ∈ B ∧ lastCoord q = g (init q)} =
      {q : Space 3 | init q ∈ B ∧ lastCoord q = f (init q)} := by
    ext q
    constructor
    · rintro ⟨hx, hval⟩
      have heq : g (init q) = f (init q) :=
        extendReal_of_mem (A := B) (f := f) (x := init q) hx
      exact ⟨hx, by rwa [heq] at hval⟩
    · rintro ⟨hx, hval⟩
      have heq : g (init q) = f (init q) :=
        extendReal_of_mem (A := B) (f := f) (x := init q) hx
      exact ⟨hx, by rwa [heq]⟩
  rw [← hset]
  exact H_graph_cell_two_ne_top_of_definable S hB hgdef hCbdd (hgimg ▸ hfbbdd)

/-- Exact target interface for the planar-base bounded graph-cell theorem. -/
theorem H_graph_cell_two_ne_top_of_continuous_definableOn
    (S : OMinStructure) {B : Set Plane} (hB : IsCell S 2 B 2) {f : Plane → ℝ}
    (_hf : ContinuousOn f B)
    (hfdef : S.Definable 3 {q : Space 3 | init q ∈ B ∧ lastCoord q = f (init q)})
    (hgbdd : Bornology.IsBounded {q : Space 3 | init q ∈ B ∧ lastCoord q = f (init q)}) :
    H 3 2 {q : Space 3 | init q ∈ B ∧ lastCoord q = f (init q)} ≠ ⊤ :=
  H_graph_cell_two_ne_top_of_definableOn S hB hfdef hgbdd

#print axioms CountingOMinimal.FinitenessTwo.H_graph_cell_two_ne_top_of_continuous_definableOn
#print axioms CountingOMinimal.FinitenessTwo.H_graph_cell_two_ne_top_of_definableOn
#print axioms CountingOMinimal.FinitenessTwo.H_graph_cell_two_ne_top_of_definable
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_cell_two_of_constSign_partials
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_erealBand_cell_of_constSign_partials
#print axioms CountingOMinimal.FinitenessTwo.IsCell.realBand
#print axioms CountingOMinimal.FinitenessTwo.realBand_eq_planarBand
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_realBand_of_monotone_boundaries
#print axioms CountingOMinimal.FinitenessTwo.measure_eq_zero_graphOn_realBand_of_base_index_zero
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_realBand_cell_of_constSign_partials
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_of_constSign_partials
#print axioms CountingOMinimal.FinitenessTwo.H_surface_ne_top_of_constSign_partials
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_planarBand_of_constSign_partials
#print axioms CountingOMinimal.FinitenessTwo.ordConnectedVertical_planarBand
#print axioms CountingOMinimal.FinitenessTwo.ordConnectedHorizontal_planarBand

#print axioms CountingOMinimal.FinitenessTwo.injOn_heightFirst_large_of_horizontalAnti
#print axioms CountingOMinimal.FinitenessTwo.injOn_sideFirst_large_of_verticalAnti
#print axioms CountingOMinimal.FinitenessTwo.H_surface_ne_top_of_coordinateMonoOrAnti
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_of_coordinateMonoOrAnti
#print axioms CountingOMinimal.FinitenessTwo.horizontalMonoOn_of_deriv_nonneg
#print axioms CountingOMinimal.FinitenessTwo.horizontalAntiOn_of_deriv_nonpos
#print axioms CountingOMinimal.FinitenessTwo.verticalMonoOn_of_deriv_nonneg
#print axioms CountingOMinimal.FinitenessTwo.verticalAntiOn_of_deriv_nonpos

end
end CountingOMinimal.FinitenessTwo
