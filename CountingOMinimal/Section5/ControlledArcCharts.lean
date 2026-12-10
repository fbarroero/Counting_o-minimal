/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: exact Lipschitz-graph covers for planar graphs, from controlled arcs

Paper context: §5, Proposition 5.6.  `Section5/GraphCharts.lean` turns a finite exact cover of every
bounded cell by bounded Lipschitz graph pieces into Proposition 5.6.  This file attacks that cover at
the planar level and reduces it to two named inputs.

Proved unconditionally:

* `WhitneyArcs.lipschitzOnWith_of_controlledLipschitzArcs_of_contDiffOn` (and the
  `differentiableOn` form) — a `C¹` function with bounded derivative on an **open** set carrying
  controlled Lipschitz arcs is globally Lipschitz with constant `N*K`.  This is the missing analytic
  link between the landed `Section5/WhitneyArcs.lean` (arcs) and Lipschitz charts;
* `finitePermutedBoundedLipschitzCellCover_mCellGraph_two` — the exact structured case: a graph over a
  bounded Lipschitz cell of dimension 2, with bounded derivative, has a finite permuted bounded
  Lipschitz-cell cover;
* `isBoundedLipschitzGraphPiece_inverseY_of_controlledLipschitzArcs` — the dominant-`y` hypotheses
  plus controlled arcs on the inverse parameter image give a bounded Lipschitz graph piece.

The reduction:

* `ControlledArcCharts.finiteGraphCoverTwo_of_definable_isBounded` — for **every** definable planar
  base `B`, continuous `f`, with definable bounded graph, there is an **exact** finite cover
  (`FiniteGraphCoverTwo`) by `IsBoundedLipschitzGraphPiece (d := 2)` pieces, assuming exactly two
  named inputs: `OpenDefinableControlledArcCover S` (finite open controlled-arc covers of the
  gradient regions) and `LowerIndexPlanarGraphCover S` (the lower-index graph cover).  The three
  regions (small gradient, dominant `x`, dominant `y`) are handled separately: sign-adapted `C¹`
  refinement and inverse charts for the dominant regions, the bounded-derivative arc theorem for the
  small one, coordinate swap for the `x`-dominant transport.

This is stronger than finiteness — it gives the *cover* — and it makes the planar part of the
`M`-cell route depend on two explicit regularity statements rather than on an open-ended argument.
Neither named input is proved here.

Provenance: swarm `smxfd0g23`, member m3; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.MCellArcs
import CountingOMinimal.Section5.PlanarGraphFiniteness

namespace CountingOMinimal
namespace WhitneyArcs

open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology

noncomputable section

/-- A differentiable function with bounded derivative on an open set carrying
controlled Lipschitz arcs is Lipschitz.  The arcs need not be differentiable
everywhere: convex balls give Lipschitz restrictions near their images,
compactness gives one on each whole arc image, and absolute continuity gives
the fundamental theorem of calculus. -/
theorem lipschitzOnWith_of_controlledLipschitzArcs_of_differentiableOn
    {n : ℕ} {C : Set (Space n)} {K N : NNReal} {f : Space n → ℝ}
    (hC : ControlledLipschitzArcs K C) (hopen : IsOpen C)
    (hf : DifferentiableOn ℝ f C)
    (hN : ∀ x ∈ C, ‖fderivWithin ℝ f C x‖₊ ≤ N) :
    LipschitzOnWith (N * K) f C := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  obtain ⟨γ, hγ0, hγ1, hmaps, hγlip⟩ := hC p hp q hq
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hγlipU : LipschitzOnWith (K * nnDist p q) γ (uIcc 0 1) := by
    simpa only [huIcc] using hγlip
  have hγac : AbsolutelyContinuousOnInterval γ 0 1 :=
    hγlipU.absolutelyContinuousOnInterval
  have himageCompact : IsCompact (γ '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn hγlip.continuousOn
  have hloc : LocallyLipschitzOn (γ '' Icc 0 1) f := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hx
    have hxC : x ∈ C := hxt ▸ hmaps ht
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hxC
    have hLball : LipschitzOnWith N f (Metric.ball x r) := by
      apply (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      · intro y hy
        exact (hf y (hball hy)).differentiableAt (hopen.mem_nhds (hball hy))
      · intro y hy
        have h := hN y (hball hy)
        rw [fderivWithin_of_isOpen hopen (hball hy)] at h
        exact h
    exact ⟨N, Metric.ball x r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr),
      hLball⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact himageCompact
  have hmapsImage : MapsTo γ (uIcc 0 1) (γ '' Icc 0 1) := by
    rw [huIcc]
    exact mapsTo_image γ (Icc 0 1)
  have hcompAC : AbsolutelyContinuousOnInterval (f ∘ γ) 0 1 :=
    hL.comp_absolutelyContinuousOnInterval hmapsImage hγac
  let A : ℝ := (N : ℝ) * ((K * nnDist p q : NNReal) : ℝ)
  have hderiv : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 →
      ‖deriv (f ∘ γ) t‖ ≤ A := by
    filter_upwards [hcompAC.ae_differentiableAt,
      hγlip.ae_differentiableWithinAt_of_mem_real] with t hct hγt
    intro ht
    have htU : t ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by simpa only [huIcc] using htU
    have hu : UniqueDiffWithinAt ℝ (Icc 0 1) t :=
      uniqueDiffOn_Icc_zero_one t htI
    have hγd : DifferentiableWithinAt ℝ γ (Icc 0 1) t := hγt htI
    have hfd : DifferentiableAt ℝ f (γ t) :=
      (hf (γ t) (hmaps htI)).differentiableAt (hopen.mem_nhds (hmaps htI))
    have hchain := hfd.hasFDerivAt.comp_hasDerivWithinAt t hγd.hasDerivWithinAt
    have hwithin : derivWithin (f ∘ γ) (Icc 0 1) t =
        (fderiv ℝ f (γ t)) (derivWithin γ (Icc 0 1) t) :=
      hchain.derivWithin hu
    have hglobal : derivWithin (f ∘ γ) (Icc 0 1) t = deriv (f ∘ γ) t := by
      rw [(hct htU).hasDerivAt.hasDerivWithinAt.derivWithin hu]
    have hformula : deriv (f ∘ γ) t =
        (fderiv ℝ f (γ t)) (derivWithin γ (Icc 0 1) t) := by
      rw [← hglobal, hwithin]
    have hγnorm : ‖derivWithin γ (Icc 0 1) t‖ ≤
        ((K * nnDist p q : NNReal) : ℝ) :=
      MCellArcs.norm_hasDerivWithinAt_le_of_lipschitzOn hγd.hasDerivWithinAt
        (uniqueDiffWithinAt_iff_accPt.mp hu) hγlip htI
    have hfnorm : ‖fderiv ℝ f (γ t)‖ ≤ (N : ℝ) := by
      have h := hN (γ t) (hmaps htI)
      rw [fderivWithin_of_isOpen hopen (hmaps htI)] at h
      exact h
    rw [hformula]
    calc
      ‖(fderiv ℝ f (γ t)) (derivWithin γ (Icc 0 1) t)‖ ≤
          ‖fderiv ℝ f (γ t)‖ * ‖derivWithin γ (Icc 0 1) t‖ :=
        (fderiv ℝ f (γ t)).le_opNorm _
      _ ≤ (N : ℝ) * ((K * nnDist p q : NNReal) : ℝ) :=
        mul_le_mul hfnorm hγnorm (norm_nonneg _) (by positivity)
      _ = A := rfl
  calc
    dist (f p) (f q) = ‖f q - f p‖ := by rw [dist_eq_norm, norm_sub_rev]
    _ = ‖(f ∘ γ) 1 - (f ∘ γ) 0‖ := by
      simp only [Function.comp_apply, hγ0, hγ1]
    _ = ‖∫ t in (0 : ℝ)..1, deriv (f ∘ γ) t‖ := by
      rw [hcompAC.integral_deriv_eq_sub]
    _ ≤ A * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const_ae hderiv
    _ = ((N * K : NNReal) : ℝ) * dist p q := by
      simp only [A, NNReal.coe_mul, coe_nnDist, abs_one, sub_zero, mul_one]
      ring

/-- C¹ special case of the controlled-Lipschitz-arc theorem. -/
theorem lipschitzOnWith_of_controlledLipschitzArcs_of_contDiffOn
    {n : ℕ} {C : Set (Space n)} {K N : NNReal} {f : Space n → ℝ}
    (hC : ControlledLipschitzArcs K C) (hopen : IsOpen C)
    (hf : ContDiffOn ℝ 1 f C)
    (hN : ∀ x ∈ C, ‖fderivWithin ℝ f C x‖₊ ≤ N) :
    LipschitzOnWith (N * K) f C :=
  lipschitzOnWith_of_controlledLipschitzArcs_of_differentiableOn hC hopen
    (hf.differentiableOn (by norm_num)) hN

/-- Scalar and `Space 1`-valued Lipschitz bounds are the same. -/
theorem lipschitzOnWith_spaceOne {n : ℕ} {C : Set (Space n)} {f : Space n → ℝ}
    {K : NNReal} (hf : LipschitzOnWith K f C) :
    LipschitzOnWith K (fun x : Space n => (fun _ : Fin 1 => f x)) C := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [dist_pi_const] using hf.dist_le_mul x hx y hy

/-- The restricted `graphOf` of the scalar-height lift is `mCellGraph`. -/
theorem graphOf_spaceOne_inter_mCellGraph {n : ℕ} (C : Set (Space n))
    (f : Space n → ℝ) :
    graphOf (fun x : Space n => (fun _ : Fin 1 => f x)) ∩ {p | fst p ∈ C} =
      mCellGraph C f := by
  rw [graphOf_fin1_eq_graphOn]
  ext p
  constructor
  · rintro ⟨hval, hC⟩
    change f (init p) = lastCoord p at hval
    change init p ∈ C at hC
    exact ⟨hC, hval.symm⟩
  · rintro ⟨hC, hval⟩
    change lastCoord p = f (init p) at hval
    exact ⟨hval.symm, hC⟩

/-- Package a controlled-arc differentiable graph in the exact finite-graph-chart
interface.  The parameter set is only required to be bounded, not itself a
Lipschitz cell. -/
theorem isBoundedLipschitzGraphPiece_mCellGraph_of_controlledLipschitzArcs
    {n : ℕ} {C : Set (Space n)} {K N : NNReal} {f : Space n → ℝ}
    (hC : ControlledLipschitzArcs K C) (hopen : IsOpen C)
    (hf : DifferentiableOn ℝ f C)
    (hN : ∀ x ∈ C, ‖fderivWithin ℝ f C x‖₊ ≤ N)
    (hCbdd : Bornology.IsBounded C) :
    IsBoundedLipschitzGraphPiece (d := n) (mCellGraph C f) := by
  have hfLip := lipschitzOnWith_of_controlledLipschitzArcs_of_differentiableOn
    hC hopen hf hN
  refine ⟨1, IsometryEquiv.refl _, C, N * K,
    (fun x : Space n => (fun _ : Fin 1 => f x)), hCbdd,
    lipschitzOnWith_spaceOne hfLip, ?_⟩
  change id '' (graphOf (fun x : Space n => (fun _ : Fin 1 => f x)) ∩
    {p | fst p ∈ C}) = mCellGraph C f
  rw [Set.image_id, graphOf_spaceOne_inter_mCellGraph]

end
end WhitneyArcs

/-- A bounded Lipschitz cell in `Space n` has index at most `n`. -/
theorem IsBoundedLipschitzCell.index_le {n d : ℕ} {C : Set (Space n)}
    (hC : IsBoundedLipschitzCell n C d) : d ≤ n := by
  induction hC with
  | point r => exact Nat.zero_le 1
  | interval a b hab => exact le_rfl
  | graph hX hf ih => exact ih.trans (Nat.le_succ _)
  | band hX hf hg hfb hgb hfg ih => exact Nat.add_le_add_right ih 1

/-- A full-index bounded Lipschitz cell is open.  The index bound rules out
all graph constructors; the remaining band constructors are open. -/
theorem IsBoundedLipschitzCell.isOpen_of_index_eq {n d : ℕ} {C : Set (Space n)}
    (hC : IsBoundedLipschitzCell n C d) (hd : d = n) : IsOpen C := by
  induction hC with
  | point r => simp at hd
  | interval a b hab =>
      exact (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
  | @graph m e X f K hX hf ih =>
      have hle := hX.index_le
      omega
  | @band m e X f g Kf Kg R hX hf hg hfb hgb hfg ih =>
      have he : e = m := by omega
      have hXopen := ih he
      rw [isOpen_iff_mem_nhds]
      intro p hp
      change init p ∈ X ∧ f (init p) < lastCoord p ∧
        lastCoord p < g (init p) at hp
      have hinit : ContinuousAt (@init m) p := lipschitzWith_init.continuous.continuousAt
      have hlast : ContinuousAt (@lastCoord m) p :=
        lipschitzWith_lastCoord.continuous.continuousAt
      have hfC : ContinuousAt (fun q : Space (m + 1) => f (init q)) p :=
        (hf.continuousOn.continuousAt (hXopen.mem_nhds hp.1)).comp hinit
      have hgC : ContinuousAt (fun q : Space (m + 1) => g (init q)) p :=
        (hg.continuousOn.continuousAt (hXopen.mem_nhds hp.1)).comp hinit
      have hnX : {q : Space (m + 1) | init q ∈ X} ∈ nhds p :=
        hinit (hXopen.mem_nhds hp.1)
      filter_upwards [hnX, hfC.eventually_lt hlast hp.2.1,
        hlast.eventually_lt hgC hp.2.2] with q hqX hqfg hqgf
      exact ⟨hqX, hqfg, hqgf⟩

/-- On a full-index bounded Lipschitz cell, a uniformly bounded derivative is
enough to make a differentiable scalar function Lipschitz. -/
theorem IsBoundedLipschitzCell.lipschitzOnWith_of_differentiableOn
    {n : ℕ} {C : Set (Space n)} {N : NNReal} {f : Space n → ℝ}
    (hC : IsBoundedLipschitzCell n C n) (hf : DifferentiableOn ℝ f C)
    (hN : ∀ x ∈ C, ‖fderivWithin ℝ f C x‖₊ ≤ N) :
    ∃ L : NNReal, LipschitzOnWith L f C := by
  obtain ⟨K, hK⟩ := WhitneyArcs.IsBoundedLipschitzCell.exists_controlledLipschitzArcs hC
  exact ⟨N * K, WhitneyArcs.lipschitzOnWith_of_controlledLipschitzArcs_of_differentiableOn
    hK (hC.isOpen_of_index_eq rfl) hf hN⟩

/-- Bounded-derivative graphs over full-index bounded Lipschitz cells are
themselves bounded Lipschitz cells at the same index. -/
theorem isBoundedLipschitzCell_mCellGraph_of_differentiableOn
    {n : ℕ} {C : Set (Space n)} {N : NNReal} {f : Space n → ℝ}
    (hC : IsBoundedLipschitzCell n C n) (hf : DifferentiableOn ℝ f C)
    (hN : ∀ x ∈ C, ‖fderivWithin ℝ f C x‖₊ ≤ N) :
    IsBoundedLipschitzCell (n + 1) (mCellGraph C f) n := by
  obtain ⟨L, hL⟩ := hC.lipschitzOnWith_of_differentiableOn hf hN
  exact hC.graph hL

/-- Exact T2-shaped cover in the bounded-derivative, planar Lipschitz-base
case.  This does not cover an arbitrary planar definable two-cell base. -/
theorem finitePermutedBoundedLipschitzCellCover_mCellGraph_two
    {C : Set (Space 2)} {N : NNReal} {f : Space 2 → ℝ}
    (hC : IsBoundedLipschitzCell 2 C 2) (hf : DifferentiableOn ℝ f C)
    (hN : ∀ x ∈ C, ‖fderivWithin ℝ f C x‖₊ ≤ N) :
    FinitePermutedBoundedLipschitzCellCover (mCellGraph C f) 2 :=
  (isBoundedLipschitzCell_mCellGraph_of_differentiableOn hC hf hN).finiteCover.toPermuted

namespace ControlledArcCharts

open Set Function Filter MeasureTheory
open FinitenessTwo
open scoped ENNReal NNReal Topology

noncomputable section

/-- Swap the second and third coordinates. -/
def swapYZ : Space 3 ≃ᵢ Space 3 := spacePermIsometry (Equiv.swap 1 2)

@[simp] theorem swapYZ_apply (x : Space 3) : swapYZ x = ![x 0, x 2, x 1] := by
  funext i
  fin_cases i <;> simp [swapYZ, spacePermIsometry, Equiv.swap_apply_of_ne_of_ne]

@[simp] theorem swapYZ_snoc (q : Plane) (z : ℝ) :
    swapYZ (snocPt q z) = ![q 0, z, q 1] := by
  rw [swapYZ_apply]
  funext i
  fin_cases i <;> simp [snocPt]

/-- Swap the first and third coordinates. -/
def swapXZ : Space 3 ≃ᵢ Space 3 := spacePermIsometry (Equiv.swap 0 2)

@[simp] theorem swapXZ_apply (x : Space 3) : swapXZ x = ![x 2, x 1, x 0] := by
  funext i
  fin_cases i <;> simp [swapXZ, spacePermIsometry, Equiv.swap_apply_of_ne_of_ne]

@[simp] theorem swapXZ_snoc (q : Plane) (z : ℝ) :
    swapXZ (snocPt q z) = ![z, q 1, q 0] := by
  rw [swapXZ_apply]
  funext i
  fin_cases i <;> simp [snocPt]

/-- The inverse-side-first parametrization is the inverse height graph after
swapping its last two ambient coordinates. -/
theorem swapYZ_image_mCellGraph_eq_inverseSurfaceParamY
    {g : Plane → Plane} {D : Set Plane}
    (hfirst : ∀ q ∈ D, g q 0 = q 0) :
    swapYZ '' mCellGraph D (fun q => g q 1) =
      FinitenessTwo.inverseSurfaceParamY g '' D := by
  ext r
  constructor
  · rintro ⟨a, ha, rfl⟩
    change init a ∈ D ∧ lastCoord a = g (init a) 1 at ha
    have hs : swapYZ a = ![init a 0, lastCoord a, init a 1] := by
      conv_lhs => rw [← snocPt_init_lastCoord a]
      exact swapYZ_snoc _ _
    refine ⟨init a, ha.1, ?_⟩
    rw [hs]
    simp only [FinitenessTwo.inverseSurfaceParamY, hfirst (init a) ha.1, ← ha.2]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨snocPt q (g q 1), ?_, ?_⟩
    · exact ⟨by simpa using hq, by simp⟩
    · rw [swapYZ_snoc]
      simp only [FinitenessTwo.inverseSurfaceParamY, hfirst q hq]

/-- The inverse-height-first parametrization is the inverse first-coordinate
graph after swapping its first and third ambient coordinates. -/
theorem swapXZ_image_mCellGraph_eq_inverseSurfaceParam
    {g : Plane → Plane} {D : Set Plane}
    (hsecond : ∀ q ∈ D, g q 1 = q 1) :
    swapXZ '' mCellGraph D (fun q => g q 0) =
      FinitenessTwo.inverseSurfaceParam g '' D := by
  ext r
  constructor
  · rintro ⟨a, ha, rfl⟩
    change init a ∈ D ∧ lastCoord a = g (init a) 0 at ha
    have hs : swapXZ a = ![lastCoord a, init a 1, init a 0] := by
      conv_lhs => rw [← snocPt_init_lastCoord a]
      exact swapXZ_snoc _ _
    refine ⟨init a, ha.1, ?_⟩
    rw [hs]
    simp only [FinitenessTwo.inverseSurfaceParam, hsecond (init a) ha.1, ← ha.2]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨snocPt q (g q 0), ?_, ?_⟩
    · exact ⟨by simpa using hq, by simp⟩
    · rw [swapXZ_snoc]
      simp only [FinitenessTwo.inverseSurfaceParam, hsecond q hq]

/-- A dominant-second-partial surface patch is a bounded Lipschitz graph
piece whenever its side-first parameter domain carries controlled arcs. -/
theorem isBoundedLipschitzGraphPiece_inverseY_of_controlledLipschitzArcs
    {f : Plane → ℝ} {U : Set Plane} {K : NNReal}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) (hf : ContDiffOn ℝ 1 f U)
    (hF : InjOn (sideFirst f) U) (hfbbdd : Bornology.IsBounded (f '' U))
    (hb1 : ∀ p ∈ U, 1 ≤ |(fderiv ℝ f p) ![0, 1]|)
    (hab : ∀ p ∈ U, |(fderiv ℝ f p) ![1, 0]| ≤
      2 * |(fderiv ℝ f p) ![0, 1]|)
    (hpar : WhitneyArcs.ControlledLipschitzArcs K (sideFirst f '' U)) :
    IsBoundedLipschitzGraphPiece (d := 2) (FinitenessTwo.surfaceParam f '' U) := by
  let F := sideFirst f
  let g := preimageOn F U
  have hb : ∀ p ∈ U, (fderiv ℝ f p) ![0, 1] ≠ 0 := by
    intro p hp hzero
    have h := hb1 p hp
    rw [hzero] at h
    norm_num at h
  have hVopen : IsOpen (F '' U) := isOpen_image_sideFirst hU hf hb
  have hVbdd : Bornology.IsBounded (F '' U) := by
    rw [← Bornology.forall_isBounded_image_eval_iff]
    intro i
    fin_cases i
    · exact (hUbdd.image_eval (0 : Fin 2)).subset (by
        rintro r ⟨q, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, by simp [F, sideFirst]⟩)
    · convert hfbbdd using 1
      simp [F, sideFirst, image_image]
  have hder (p : Plane) (hp : p ∈ U) : HasFDerivAt g
      (((sideEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) (hb p hp)).symm :
        Plane →L[ℝ] Plane)) (F p) := by
    exact hasFDerivAt_preimageOn_sideFirst hU hf hF hp (hb p hp)
  have hdiff : DifferentiableOn ℝ (fun q => g q 1) (F '' U) := by
    rintro q ⟨p, hp, rfl⟩
    exact ((ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp
      (F p) (hder p hp)).differentiableAt.differentiableWithinAt
  have hN : ∀ q ∈ F '' U, ‖fderivWithin ℝ (fun q => g q 1) (F '' U) q‖₊ ≤ 3 := by
    rintro q ⟨p, hp, rfl⟩
    let D := ((sideEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1])
      (hb p hp)).symm : Plane →L[ℝ] Plane)
    have hgD : HasFDerivAt g D (F p) := hder p hp
    have hhD : HasFDerivAt (fun q => g q 1)
        ((ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) ∘L D) (F p) :=
      (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp (F p) hgD
    have hu : UniqueDiffWithinAt ℝ (F '' U) (F p) :=
      hVopen.uniqueDiffWithinAt ⟨p, hp, rfl⟩
    have hnormD : ‖D‖₊ ≤ 3 := by
      exact sideEquiv_symm_nnnorm_le_three (hb p hp) (hb1 p hp) (hab p hp)
    have hnormDR : ‖D‖ ≤ (3 : ℝ) := by exact_mod_cast hnormD
    rw [hhD.differentiableAt.fderivWithin hu, hhD.fderiv, ← NNReal.coe_le_coe]
    push_cast
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 3)
    intro v
    change ‖(D v) 1‖ ≤ 3 * ‖v‖
    calc
      ‖(D v) 1‖ ≤ ‖D v‖ := norm_le_pi_norm (D v) (1 : Fin 2)
      _ ≤ ‖D‖ * ‖v‖ := D.le_opNorm v
      _ ≤ 3 * ‖v‖ := mul_le_mul_of_nonneg_right hnormDR (norm_nonneg _)
  have hLip : LipschitzOnWith (3 * K) (fun q => g q 1) (F '' U) :=
    WhitneyArcs.lipschitzOnWith_of_controlledLipschitzArcs_of_differentiableOn
      hpar hVopen hdiff hN
  have hfirst : ∀ q ∈ F '' U, g q 0 = q 0 := by
    rintro q ⟨p, hp, rfl⟩
    have hg : g (F p) = p := preimageOn_image hF hp
    rw [hg]
    rfl
  refine ⟨1, swapYZ, F '' U, 3 * K,
    (fun x : Plane => (fun _ : Fin 1 => g x 1)), hVbdd,
    WhitneyArcs.lipschitzOnWith_spaceOne hLip, ?_⟩
  rw [WhitneyArcs.graphOf_spaceOne_inter_mCellGraph]
  calc
    swapYZ '' mCellGraph (F '' U) (fun q => g q 1) =
        FinitenessTwo.inverseSurfaceParamY g '' (F '' U) :=
      swapYZ_image_mCellGraph_eq_inverseSurfaceParamY hfirst
    _ = FinitenessTwo.surfaceParam f '' U :=
      FinitenessTwo.inverseSurfaceParamY_image hF

/-- The symmetric dominant-first-partial surface patch, using height-first
parameters and the first/third coordinate swap. -/
theorem isBoundedLipschitzGraphPiece_inverseX_of_controlledLipschitzArcs
    {f : Plane → ℝ} {U : Set Plane} {K : NNReal}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) (hf : ContDiffOn ℝ 1 f U)
    (hF : InjOn (heightFirst f) U) (hfbbdd : Bornology.IsBounded (f '' U))
    (hb1 : ∀ p ∈ U, 1 ≤ |(fderiv ℝ f p) ![1, 0]|)
    (hab : ∀ p ∈ U, |(fderiv ℝ f p) ![0, 1]| ≤
      2 * |(fderiv ℝ f p) ![1, 0]|)
    (hpar : WhitneyArcs.ControlledLipschitzArcs K (heightFirst f '' U)) :
    IsBoundedLipschitzGraphPiece (d := 2) (FinitenessTwo.surfaceParam f '' U) := by
  let F := heightFirst f
  let g := preimageOn F U
  have hb : ∀ p ∈ U, (fderiv ℝ f p) ![1, 0] ≠ 0 := by
    intro p hp hzero
    have h := hb1 p hp
    rw [hzero] at h
    norm_num at h
  have hVopen : IsOpen (F '' U) := isOpen_image_heightFirst hU hf hb
  have hVbdd : Bornology.IsBounded (F '' U) := by
    rw [← Bornology.forall_isBounded_image_eval_iff]
    intro i
    fin_cases i
    · convert hfbbdd using 1
      simp [F, heightFirst, image_image]
    · exact (hUbdd.image_eval (1 : Fin 2)).subset (by
        rintro r ⟨q, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, by simp [F, heightFirst]⟩)
  have hder (p : Plane) (hp : p ∈ U) : HasFDerivAt g
      (((floorEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1]) (hb p hp)).symm :
        Plane →L[ℝ] Plane)) (F p) := by
    exact hasFDerivAt_preimageOn_heightFirst hU hf hF hp (hb p hp)
  have hdiff : DifferentiableOn ℝ (fun q => g q 0) (F '' U) := by
    rintro q ⟨p, hp, rfl⟩
    exact ((ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp
      (F p) (hder p hp)).differentiableAt.differentiableWithinAt
  have hN : ∀ q ∈ F '' U, ‖fderivWithin ℝ (fun q => g q 0) (F '' U) q‖₊ ≤ 3 := by
    rintro q ⟨p, hp, rfl⟩
    let D := ((floorEquiv ((fderiv ℝ f p) ![1, 0]) ((fderiv ℝ f p) ![0, 1])
      (hb p hp)).symm : Plane →L[ℝ] Plane)
    have hgD : HasFDerivAt g D (F p) := hder p hp
    have hhD : HasFDerivAt (fun q => g q 0)
        ((ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) ∘L D) (F p) :=
      (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp (F p) hgD
    have hu : UniqueDiffWithinAt ℝ (F '' U) (F p) :=
      hVopen.uniqueDiffWithinAt ⟨p, hp, rfl⟩
    have hnormD : ‖D‖₊ ≤ 3 := by
      exact floorEquiv_symm_nnnorm_le_three (hb p hp) (hb1 p hp) (hab p hp)
    have hnormDR : ‖D‖ ≤ (3 : ℝ) := by exact_mod_cast hnormD
    rw [hhD.differentiableAt.fderivWithin hu, hhD.fderiv, ← NNReal.coe_le_coe]
    push_cast
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 3)
    intro v
    change ‖(D v) 0‖ ≤ 3 * ‖v‖
    calc
      ‖(D v) 0‖ ≤ ‖D v‖ := norm_le_pi_norm (D v) (0 : Fin 2)
      _ ≤ ‖D‖ * ‖v‖ := D.le_opNorm v
      _ ≤ 3 * ‖v‖ := mul_le_mul_of_nonneg_right hnormDR (norm_nonneg _)
  have hLip : LipschitzOnWith (3 * K) (fun q => g q 0) (F '' U) :=
    WhitneyArcs.lipschitzOnWith_of_controlledLipschitzArcs_of_differentiableOn
      hpar hVopen hdiff hN
  have hsecond : ∀ q ∈ F '' U, g q 1 = q 1 := by
    rintro q ⟨p, hp, rfl⟩
    have hg : g (F p) = p := preimageOn_image hF hp
    rw [hg]
    rfl
  refine ⟨1, swapXZ, F '' U, 3 * K,
    (fun x : Plane => (fun _ : Fin 1 => g x 0)), hVbdd,
    WhitneyArcs.lipschitzOnWith_spaceOne hLip, ?_⟩
  rw [WhitneyArcs.graphOf_spaceOne_inter_mCellGraph]
  calc
    swapXZ '' mCellGraph (F '' U) (fun q => g q 0) =
        FinitenessTwo.inverseSurfaceParam g '' (F '' U) :=
      swapXZ_image_mCellGraph_eq_inverseSurfaceParam hsecond
    _ = FinitenessTwo.surfaceParam f '' U :=
      FinitenessTwo.inverseSurfaceParam_image hF

/-- The ordinary scalar graph form of a planar surface parametrization. -/
theorem surfaceParam_image_eq_mCellGraph (f : Plane → ℝ) (B : Set Plane) :
    FinitenessTwo.surfaceParam f '' B = mCellGraph B f := by
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [FinitenessTwo.surfaceParam_eq_snocPt]
    exact ⟨by simpa using hp, by simp⟩
  · intro hr
    refine ⟨init r, hr.1, ?_⟩
    rw [FinitenessTwo.surfaceParam_eq_snocPt, ← hr.2, snocPt_init_lastCoord]

/-- A bounded-partials patch is a bounded Lipschitz graph piece when its
parameter set carries controlled arcs. -/
theorem isBoundedLipschitzGraphPiece_of_bounded_partials_controlledLipschitzArcs
    {f : Plane → ℝ} {B : Set Plane} {K N : NNReal}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hbound : ∀ p ∈ B, ‖(fderiv ℝ f p) ![1, 0]‖ +
      ‖(fderiv ℝ f p) ![0, 1]‖ ≤ (N : ℝ))
    (hpar : WhitneyArcs.ControlledLipschitzArcs K B) :
    IsBoundedLipschitzGraphPiece (d := 2) (FinitenessTwo.surfaceParam f '' B) := by
  have hN : ∀ p ∈ B, ‖fderivWithin ℝ f B p‖₊ ≤ N := by
    intro p hp
    rw [fderivWithin_of_isOpen hB hp, ← NNReal.coe_le_coe]
    push_cast
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hb := hbound p hp
    let a := (fderiv ℝ f p) ![1, 0]
    let b := (fderiv ℝ f p) ![0, 1]
    have hv0 : |v 0| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (0 : Fin 2)
    have hv1 : |v 1| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v (1 : Fin 2)
    have heq : fderiv ℝ f p v = a * v 0 + b * v 1 := by
      have hD := FinitenessTwo.eq_row_partials (fderiv ℝ f p)
      rw [hD, FinitenessTwo.row_apply]
    rw [heq, Real.norm_eq_abs]
    calc
      |a * v 0 + b * v 1| ≤ |a * v 0| + |b * v 1| := abs_add_le _ _
      _ = |a| * |v 0| + |b| * |v 1| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * ‖v‖ + |b| * ‖v‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hv0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hv1 (abs_nonneg _))
      _ = (|a| + |b|) * ‖v‖ := by ring
      _ ≤ (N : ℝ) * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [a, b, Real.norm_eq_abs] using hb
  rw [surfaceParam_image_eq_mCellGraph]
  exact WhitneyArcs.isBoundedLipschitzGraphPiece_mCellGraph_of_controlledLipschitzArcs
    hpar hB (hf.differentiableOn one_ne_zero) hN hBbdd

/-- Three-patch finite Lipschitz graph decomposition.  This is the exact
controlled-arc strengthening of the landed three-patch area argument. -/
theorem finite_lipschitzGraph_cover_of_controlledLipschitzArcs
    {f : Plane → ℝ} {B : Set Plane} {Ks Kx Ky : NNReal}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hFX : InjOn (heightFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![1, 0]‖}))
    (hFY : InjOn (sideFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖}))
    (hsmall : WhitneyArcs.ControlledLipschitzArcs Ks (smallBothRegion f B))
    (hlargeX : WhitneyArcs.ControlledLipschitzArcs Kx
      (heightFirst f '' dominantXRegion f B))
    (hlargeY : WhitneyArcs.ControlledLipschitzArcs Ky
      (sideFirst f '' dominantYRegion f B)) :
    ∃ T : Set (Set (Space 3)), T.Finite ∧
      FinitenessTwo.surfaceParam f '' B = ⋃₀ T ∧
      ∀ A ∈ T, IsBoundedLipschitzGraphPiece (d := 2) A := by
  classical
  have hDx : ContinuousOn (fun p => ((fderiv ℝ f p) ![1, 0])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hDy : ContinuousOn (fun p => ((fderiv ℝ f p) ![0, 1])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hsmallOpen : IsOpen (smallBothRegion f B) :=
    isOpen_inter_gt_of_continuousOn
      (isOpen_inter_gt_of_continuousOn hB hDx.norm 2) (hDy.norm.mono inter_subset_left) 2
  have hlargeXOpen : IsOpen (dominantXRegion f B) :=
    isOpen_inter_lt_of_continuousOn₂
      (isOpen_inter_lt_of_continuousOn hB hDx.norm 1) (hDy.norm.mono inter_subset_left)
      ((continuousOn_const.mul hDx.norm).mono inter_subset_left)
  have hlargeYOpen : IsOpen (dominantYRegion f B) :=
    isOpen_inter_lt_of_continuousOn₂
      (isOpen_inter_lt_of_continuousOn hB hDy.norm 1) (hDx.norm.mono inter_subset_left)
      ((continuousOn_const.mul hDy.norm).mono inter_subset_left)
  have hsmallB : smallBothRegion f B ⊆ B := fun p hp => hp.1.1
  have hlargeXB : dominantXRegion f B ⊆ B := fun p hp => hp.1.1
  have hlargeYB : dominantYRegion f B ⊆ B := fun p hp => hp.1.1
  have hlargeXInj : InjOn (heightFirst f) (dominantXRegion f B) := by
    apply hFX.mono
    rintro p ⟨⟨hpB, hx⟩, hxy⟩
    exact ⟨hpB, hx⟩
  have hlargeYInj : InjOn (sideFirst f) (dominantYRegion f B) := by
    apply hFY.mono
    rintro p ⟨⟨hpB, hy⟩, hyx⟩
    exact ⟨hpB, hy⟩
  have hpieceSmall : IsBoundedLipschitzGraphPiece (d := 2)
      (surfaceParam f '' smallBothRegion f B) := by
    apply isBoundedLipschitzGraphPiece_of_bounded_partials_controlledLipschitzArcs
      hsmallOpen (hBbdd.subset hsmallB) (hf.mono hsmallB) (N := 4) _ hsmall
    rintro p ⟨⟨hpB, hx⟩, hy⟩
    change ‖(fderiv ℝ f p) ![1, 0]‖ < 2 at hx
    change ‖(fderiv ℝ f p) ![0, 1]‖ < 2 at hy
    change ‖(fderiv ℝ f p) ![1, 0]‖ + ‖(fderiv ℝ f p) ![0, 1]‖ ≤ (4 : ℝ)
    linarith
  have hpieceX : IsBoundedLipschitzGraphPiece (d := 2)
      (surfaceParam f '' dominantXRegion f B) := by
    apply isBoundedLipschitzGraphPiece_inverseX_of_controlledLipschitzArcs
      hlargeXOpen (hBbdd.subset hlargeXB) (hf.mono hlargeXB) hlargeXInj
      (hfbbdd.subset (image_mono hlargeXB)) _ _ hlargeX
    · rintro p ⟨⟨hpB, hx⟩, hxy⟩
      change 1 < ‖(fderiv ℝ f p) ![1, 0]‖ at hx
      simpa only [Real.norm_eq_abs] using hx.le
    · rintro p ⟨⟨hpB, hx⟩, hxy⟩
      change ‖(fderiv ℝ f p) ![0, 1]‖ < 2 * ‖(fderiv ℝ f p) ![1, 0]‖ at hxy
      simpa only [Real.norm_eq_abs] using hxy.le
  have hpieceY : IsBoundedLipschitzGraphPiece (d := 2)
      (surfaceParam f '' dominantYRegion f B) := by
    apply isBoundedLipschitzGraphPiece_inverseY_of_controlledLipschitzArcs
      hlargeYOpen (hBbdd.subset hlargeYB) (hf.mono hlargeYB) hlargeYInj
      (hfbbdd.subset (image_mono hlargeYB)) _ _ hlargeY
    · rintro p ⟨⟨hpB, hy⟩, hyx⟩
      change 1 < ‖(fderiv ℝ f p) ![0, 1]‖ at hy
      simpa only [Real.norm_eq_abs] using hy.le
    · rintro p ⟨⟨hpB, hy⟩, hyx⟩
      change ‖(fderiv ℝ f p) ![1, 0]‖ < 2 * ‖(fderiv ℝ f p) ![0, 1]‖ at hyx
      simpa only [Real.norm_eq_abs] using hyx.le
  have hcover : B = smallBothRegion f B ∪ dominantXRegion f B ∪ dominantYRegion f B := by
    ext p
    simp only [smallBothRegion, dominantXRegion, dominantYRegion, mem_union,
      mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hpB
      by_cases hx0 : ‖(fderiv ℝ f p) ![1, 0]‖ < 2
      · by_cases hy0 : ‖(fderiv ℝ f p) ![0, 1]‖ < 2
        · exact Or.inl (Or.inl ⟨⟨hpB, hx0⟩, hy0⟩)
        · refine Or.inr ⟨⟨hpB, ?_⟩, ?_⟩
          · push_neg at hy0
            linarith
          · push_neg at hy0
            nlinarith [norm_nonneg ((fderiv ℝ f p) ![0, 1])]
      · by_cases hxy : ‖(fderiv ℝ f p) ![0, 1]‖ <
            2 * ‖(fderiv ℝ f p) ![1, 0]‖
        · exact Or.inl (Or.inr ⟨⟨hpB, by push_neg at hx0; linarith⟩, hxy⟩)
        · refine Or.inr ⟨⟨hpB, ?_⟩, ?_⟩
          · push_neg at hx0 hxy
            nlinarith [norm_nonneg ((fderiv ℝ f p) ![1, 0])]
          · push_neg at hx0 hxy
            nlinarith [norm_nonneg ((fderiv ℝ f p) ![0, 1])]
    · rintro (h | h)
      · rcases h with h | h
        · exact h.1.1
        · exact h.1.1
      · exact h.1.1
  refine ⟨{surfaceParam f '' smallBothRegion f B,
    surfaceParam f '' dominantXRegion f B,
    surfaceParam f '' dominantYRegion f B}, by simp, ?_, ?_⟩
  · conv_lhs => rw [hcover]
    rw [image_union, image_union]
    simp only [sUnion_insert, sUnion_singleton]
    exact union_assoc _ _ _
  · intro A hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl
    · exact hpieceSmall
    · exact hpieceX
    · exact hpieceY

/-- A finite exact cover of a planar set by open sets carrying controlled arcs. -/
def OpenControlledArcCover (U : Set Plane) : Prop :=
  ∃ T : Set (Set Plane), T.Finite ∧ U = ⋃₀ T ∧
    ∀ V ∈ T, IsOpen V ∧ ∃ K : NNReal, WhitneyArcs.ControlledLipschitzArcs K V

/-- The finite Lipschitz graph-cover target used in the three-patch assembly. -/
def FiniteGraphCoverTwo (A : Set (Space 3)) : Prop :=
  ∃ T : Set (Set (Space 3)), T.Finite ∧ A = ⋃₀ T ∧
    ∀ B ∈ T, IsBoundedLipschitzGraphPiece (d := 2) B

/-- Finite graph covers are closed under unions. -/
theorem FiniteGraphCoverTwo.union {A B : Set (Space 3)}
    (hA : FiniteGraphCoverTwo A) (hB : FiniteGraphCoverTwo B) :
    FiniteGraphCoverTwo (A ∪ B) := by
  obtain ⟨T, hTf, hAT, hT⟩ := hA
  obtain ⟨U, hUf, hBU, hU⟩ := hB
  refine ⟨T ∪ U, hTf.union hUf, ?_, ?_⟩
  · rw [hAT, hBU, Set.sUnion_union]
  · intro C hC
    rcases hC with hC | hC
    · exact hT C hC
    · exact hU C hC

/-- Preimages of open sets under a map continuous on an open set. -/
theorem isOpen_inter_preimage_of_continuousOn {U V : Set Plane} {F : Plane → Plane}
    (hU : IsOpen U) (hF : ContinuousOn F U) (hV : IsOpen V) :
    IsOpen (U ∩ F ⁻¹' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpU, hpV⟩
  exact inter_mem (hU.mem_nhds hpU)
    ((hF.continuousAt (hU.mem_nhds hpU)) (hV.mem_nhds hpV))

/-- The side-first map is continuous on an open C¹ patch. -/
theorem continuousOn_sideFirst {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (sideFirst f) U := by
  apply continuousOn_pi'
  intro i
  fin_cases i
  · exact (ContinuousLinearMap.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.continuousOn
  · exact hf.continuousOn

/-- The height-first map is continuous on an open C¹ patch. -/
theorem continuousOn_heightFirst {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (heightFirst f) U := by
  apply continuousOn_pi'
  intro i
  fin_cases i
  · exact hf.continuousOn
  · exact (ContinuousLinearMap.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.continuousOn

/-- Bounded-partial patches lift any finite open controlled-arc cover. -/
theorem finiteGraphCoverTwo_of_bounded_partials_openControlledArcCover
    {f : Plane → ℝ} {B : Set Plane} {N : NNReal}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hbound : ∀ p ∈ B, ‖(fderiv ℝ f p) ![1, 0]‖ +
      ‖(fderiv ℝ f p) ![0, 1]‖ ≤ (N : ℝ))
    (hcover : OpenControlledArcCover B) :
    FiniteGraphCoverTwo (FinitenessTwo.surfaceParam f '' B) := by
  classical
  obtain ⟨T, hTf, hBT, hT⟩ := hcover
  have hsub : ∀ V ∈ T, V ⊆ B := by
    intro V hVT p hp
    rw [hBT]
    exact Set.mem_sUnion.mpr ⟨V, hVT, hp⟩
  refine ⟨(fun V => surfaceParam f '' V) '' T, hTf.image _, ?_, ?_⟩
  · ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpT : p ∈ ⋃₀ T := by rw [← hBT]; exact hp
      obtain ⟨V, hVT, hpV⟩ := Set.mem_sUnion.mp hpT
      exact Set.mem_sUnion.mpr ⟨surfaceParam f '' V,
        ⟨V, hVT, rfl⟩, ⟨p, hpV, rfl⟩⟩
    · intro hr
      obtain ⟨A, ⟨V, hVT, rfl⟩, hr⟩ := Set.mem_sUnion.mp hr
      obtain ⟨p, hpV, rfl⟩ := hr
      exact ⟨p, hsub V hVT hpV, rfl⟩
  · rintro A ⟨V, hVT, rfl⟩
    obtain ⟨hVopen, K, hK⟩ := hT V hVT
    exact isBoundedLipschitzGraphPiece_of_bounded_partials_controlledLipschitzArcs
      hVopen (hBbdd.subset (hsub V hVT)) (hf.mono (hsub V hVT))
      (fun p hp => hbound p (hsub V hVT hp)) hK

/-- Lift a finite open controlled-arc cover of side-first parameters to the
corresponding dominant-second-partial surface patch. -/
theorem finiteGraphCoverTwo_inverseY_of_openControlledArcCover
    {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) (hf : ContDiffOn ℝ 1 f U)
    (hF : InjOn (sideFirst f) U) (hfbbdd : Bornology.IsBounded (f '' U))
    (hb1 : ∀ p ∈ U, 1 ≤ |(fderiv ℝ f p) ![0, 1]|)
    (hab : ∀ p ∈ U, |(fderiv ℝ f p) ![1, 0]| ≤
      2 * |(fderiv ℝ f p) ![0, 1]|)
    (hcover : OpenControlledArcCover (sideFirst f '' U)) :
    FiniteGraphCoverTwo (FinitenessTwo.surfaceParam f '' U) := by
  classical
  obtain ⟨T, hTf, hFT, hT⟩ := hcover
  have hsub : ∀ V ∈ T, V ⊆ sideFirst f '' U := by
    intro V hVT q hq
    rw [hFT]
    exact Set.mem_sUnion.mpr ⟨V, hVT, hq⟩
  have hcont : ContinuousOn (sideFirst f) U := continuousOn_sideFirst hU hf
  let patch : Set Plane → Set Plane := fun V => U ∩ sideFirst f ⁻¹' V
  have hsubPatch : ∀ V, patch V ⊆ U := fun V => inter_subset_left
  have himage (V : Set Plane) (hVT : V ∈ T) : sideFirst f '' patch V = V := by
    apply Set.Subset.antisymm
    · rintro q ⟨p, ⟨hpU, hpV⟩, rfl⟩
      exact hpV
    · intro q hqV
      obtain ⟨p, hpU, hpq⟩ := hsub V hVT hqV
      refine ⟨p, ⟨hpU, ?_⟩, hpq⟩
      change sideFirst f p ∈ V
      rw [hpq]
      exact hqV
  refine ⟨(fun V => surfaceParam f '' patch V) '' T, hTf.image _, ?_, ?_⟩
  · ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpT : sideFirst f p ∈ ⋃₀ T := by
        rw [← hFT]
        exact ⟨p, hp, rfl⟩
      obtain ⟨V, hVT, hpV⟩ := Set.mem_sUnion.mp hpT
      exact Set.mem_sUnion.mpr ⟨surfaceParam f '' patch V,
        ⟨V, hVT, rfl⟩, ⟨p, ⟨hp, hpV⟩, rfl⟩⟩
    · intro hr
      obtain ⟨A, ⟨V, hVT, rfl⟩, hr⟩ := Set.mem_sUnion.mp hr
      obtain ⟨p, hp, rfl⟩ := hr
      exact ⟨p, hsubPatch V hp, rfl⟩
  · rintro A ⟨V, hVT, rfl⟩
    obtain ⟨hVopen, K, hK⟩ := hT V hVT
    have hopenPatch : IsOpen (patch V) :=
      isOpen_inter_preimage_of_continuousOn hU hcont hVopen
    have hpar : WhitneyArcs.ControlledLipschitzArcs K (sideFirst f '' patch V) := by
      rw [himage V hVT]
      exact hK
    exact isBoundedLipschitzGraphPiece_inverseY_of_controlledLipschitzArcs
      hopenPatch (hUbdd.subset (hsubPatch V)) (hf.mono (hsubPatch V))
      (hF.mono (hsubPatch V)) (hfbbdd.subset (image_mono (hsubPatch V)))
      (fun p hp => hb1 p (hsubPatch V hp)) (fun p hp => hab p (hsubPatch V hp)) hpar

/-- The corresponding lift through height-first parameters. -/
theorem finiteGraphCoverTwo_inverseX_of_openControlledArcCover
    {f : Plane → ℝ} {U : Set Plane}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) (hf : ContDiffOn ℝ 1 f U)
    (hF : InjOn (heightFirst f) U) (hfbbdd : Bornology.IsBounded (f '' U))
    (hb1 : ∀ p ∈ U, 1 ≤ |(fderiv ℝ f p) ![1, 0]|)
    (hab : ∀ p ∈ U, |(fderiv ℝ f p) ![0, 1]| ≤
      2 * |(fderiv ℝ f p) ![1, 0]|)
    (hcover : OpenControlledArcCover (heightFirst f '' U)) :
    FiniteGraphCoverTwo (FinitenessTwo.surfaceParam f '' U) := by
  classical
  obtain ⟨T, hTf, hFT, hT⟩ := hcover
  have hsub : ∀ V ∈ T, V ⊆ heightFirst f '' U := by
    intro V hVT q hq
    rw [hFT]
    exact Set.mem_sUnion.mpr ⟨V, hVT, hq⟩
  have hcont : ContinuousOn (heightFirst f) U := continuousOn_heightFirst hU hf
  let patch : Set Plane → Set Plane := fun V => U ∩ heightFirst f ⁻¹' V
  have hsubPatch : ∀ V, patch V ⊆ U := fun V => inter_subset_left
  have himage (V : Set Plane) (hVT : V ∈ T) : heightFirst f '' patch V = V := by
    apply Set.Subset.antisymm
    · rintro q ⟨p, ⟨hpU, hpV⟩, rfl⟩
      exact hpV
    · intro q hqV
      obtain ⟨p, hpU, hpq⟩ := hsub V hVT hqV
      refine ⟨p, ⟨hpU, ?_⟩, hpq⟩
      change heightFirst f p ∈ V
      rw [hpq]
      exact hqV
  refine ⟨(fun V => surfaceParam f '' patch V) '' T, hTf.image _, ?_, ?_⟩
  · ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpT : heightFirst f p ∈ ⋃₀ T := by
        rw [← hFT]
        exact ⟨p, hp, rfl⟩
      obtain ⟨V, hVT, hpV⟩ := Set.mem_sUnion.mp hpT
      exact Set.mem_sUnion.mpr ⟨surfaceParam f '' patch V,
        ⟨V, hVT, rfl⟩, ⟨p, ⟨hp, hpV⟩, rfl⟩⟩
    · intro hr
      obtain ⟨A, ⟨V, hVT, rfl⟩, hr⟩ := Set.mem_sUnion.mp hr
      obtain ⟨p, hp, rfl⟩ := hr
      exact ⟨p, hsubPatch V hp, rfl⟩
  · rintro A ⟨V, hVT, rfl⟩
    obtain ⟨hVopen, K, hK⟩ := hT V hVT
    have hopenPatch : IsOpen (patch V) :=
      isOpen_inter_preimage_of_continuousOn hU hcont hVopen
    have hpar : WhitneyArcs.ControlledLipschitzArcs K (heightFirst f '' patch V) := by
      rw [himage V hVT]
      exact hK
    exact isBoundedLipschitzGraphPiece_inverseX_of_controlledLipschitzArcs
      hopenPatch (hUbdd.subset (hsubPatch V)) (hf.mono (hsubPatch V))
      (hF.mono (hsubPatch V)) (hfbbdd.subset (image_mono (hsubPatch V)))
      (fun p hp => hb1 p (hsubPatch V hp)) (fun p hp => hab p (hsubPatch V hp)) hpar

/-- Small, first-dominant and second-dominant parameter regions cover the base. -/
theorem small_union_dominantRegions (f : Plane → ℝ) (B : Set Plane) :
    B = smallBothRegion f B ∪ dominantXRegion f B ∪ dominantYRegion f B := by
  ext p
  simp only [smallBothRegion, dominantXRegion, dominantYRegion, mem_union,
    mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hpB
    by_cases hx0 : ‖(fderiv ℝ f p) ![1, 0]‖ < 2
    · by_cases hy0 : ‖(fderiv ℝ f p) ![0, 1]‖ < 2
      · exact Or.inl (Or.inl ⟨⟨hpB, hx0⟩, hy0⟩)
      · refine Or.inr ⟨⟨hpB, ?_⟩, ?_⟩
        · push_neg at hy0
          linarith
        · push_neg at hy0
          nlinarith [norm_nonneg ((fderiv ℝ f p) ![0, 1])]
    · by_cases hxy : ‖(fderiv ℝ f p) ![0, 1]‖ < 2 * ‖(fderiv ℝ f p) ![1, 0]‖
      · exact Or.inl (Or.inr ⟨⟨hpB, by push_neg at hx0; linarith⟩, hxy⟩)
      · refine Or.inr ⟨⟨hpB, ?_⟩, ?_⟩
        · push_neg at hx0 hxy
          nlinarith [norm_nonneg ((fderiv ℝ f p) ![1, 0])]
        · push_neg at hx0 hxy
          nlinarith [norm_nonneg ((fderiv ℝ f p) ![0, 1])]
  · rintro (h | h)
    · rcases h with h | h
      · exact h.1.1
      · exact h.1.1
    · exact h.1.1

/-- Finite-cover form of the complete controlled-arc three-patch reduction. -/
theorem finiteGraphCoverTwo_of_openControlledArcCover
    {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hFX : InjOn (heightFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![1, 0]‖}))
    (hFY : InjOn (sideFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖}))
    (hsmall : OpenControlledArcCover (smallBothRegion f B))
    (hlargeX : OpenControlledArcCover (heightFirst f '' dominantXRegion f B))
    (hlargeY : OpenControlledArcCover (sideFirst f '' dominantYRegion f B)) :
    FiniteGraphCoverTwo (FinitenessTwo.surfaceParam f '' B) := by
  have hDx : ContinuousOn (fun p => ((fderiv ℝ f p) ![1, 0])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hDy : ContinuousOn (fun p => ((fderiv ℝ f p) ![0, 1])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hsmallOpen : IsOpen (smallBothRegion f B) :=
    isOpen_inter_gt_of_continuousOn
      (isOpen_inter_gt_of_continuousOn hB hDx.norm 2) (hDy.norm.mono inter_subset_left) 2
  have hlargeXOpen : IsOpen (dominantXRegion f B) :=
    isOpen_inter_lt_of_continuousOn₂
      (isOpen_inter_lt_of_continuousOn hB hDx.norm 1) (hDy.norm.mono inter_subset_left)
      ((continuousOn_const.mul hDx.norm).mono inter_subset_left)
  have hlargeYOpen : IsOpen (dominantYRegion f B) :=
    isOpen_inter_lt_of_continuousOn₂
      (isOpen_inter_lt_of_continuousOn hB hDy.norm 1) (hDx.norm.mono inter_subset_left)
      ((continuousOn_const.mul hDy.norm).mono inter_subset_left)
  have hsmallB : smallBothRegion f B ⊆ B := fun p hp => hp.1.1
  have hlargeXB : dominantXRegion f B ⊆ B := fun p hp => hp.1.1
  have hlargeYB : dominantYRegion f B ⊆ B := fun p hp => hp.1.1
  have hlargeXInj : InjOn (heightFirst f) (dominantXRegion f B) := by
    apply hFX.mono
    rintro p ⟨⟨hpB, hx⟩, hxy⟩
    exact ⟨hpB, hx⟩
  have hlargeYInj : InjOn (sideFirst f) (dominantYRegion f B) := by
    apply hFY.mono
    rintro p ⟨⟨hpB, hy⟩, hyx⟩
    exact ⟨hpB, hy⟩
  have hsmallCover : FiniteGraphCoverTwo (surfaceParam f '' smallBothRegion f B) := by
    apply finiteGraphCoverTwo_of_bounded_partials_openControlledArcCover
      hsmallOpen (hBbdd.subset hsmallB) (hf.mono hsmallB) (N := 4) _ hsmall
    rintro p ⟨⟨hpB, hx⟩, hy⟩
    change ‖(fderiv ℝ f p) ![1, 0]‖ < 2 at hx
    change ‖(fderiv ℝ f p) ![0, 1]‖ < 2 at hy
    change ‖(fderiv ℝ f p) ![1, 0]‖ + ‖(fderiv ℝ f p) ![0, 1]‖ ≤ (4 : ℝ)
    linarith
  have hlargeXCover : FiniteGraphCoverTwo (surfaceParam f '' dominantXRegion f B) := by
    apply finiteGraphCoverTwo_inverseX_of_openControlledArcCover
      hlargeXOpen (hBbdd.subset hlargeXB) (hf.mono hlargeXB) hlargeXInj
      (hfbbdd.subset (image_mono hlargeXB)) _ _ hlargeX
    · rintro p ⟨⟨hpB, hx⟩, hxy⟩
      change 1 < ‖(fderiv ℝ f p) ![1, 0]‖ at hx
      simpa only [Real.norm_eq_abs] using hx.le
    · rintro p ⟨⟨hpB, hx⟩, hxy⟩
      change ‖(fderiv ℝ f p) ![0, 1]‖ < 2 * ‖(fderiv ℝ f p) ![1, 0]‖ at hxy
      simpa only [Real.norm_eq_abs] using hxy.le
  have hlargeYCover : FiniteGraphCoverTwo (surfaceParam f '' dominantYRegion f B) := by
    apply finiteGraphCoverTwo_inverseY_of_openControlledArcCover
      hlargeYOpen (hBbdd.subset hlargeYB) (hf.mono hlargeYB) hlargeYInj
      (hfbbdd.subset (image_mono hlargeYB)) _ _ hlargeY
    · rintro p ⟨⟨hpB, hy⟩, hyx⟩
      change 1 < ‖(fderiv ℝ f p) ![0, 1]‖ at hy
      simpa only [Real.norm_eq_abs] using hy.le
    · rintro p ⟨⟨hpB, hy⟩, hyx⟩
      change ‖(fderiv ℝ f p) ![1, 0]‖ < 2 * ‖(fderiv ℝ f p) ![0, 1]‖ at hyx
      simpa only [Real.norm_eq_abs] using hyx.le
  rw [small_union_dominantRegions f B, image_union, image_union]
  exact (hsmallCover.union hlargeXCover).union hlargeYCover

/-- The graph of the absolute value of a definable scalar function. -/
theorem definable_graphOn_abs {S : OMinStructure} {n : ℕ} {g : Space n → ℝ}
    (hg : S.Definable (n + 1) (graphOn g)) :
    S.Definable (n + 1) (graphOn (fun x => |g x|)) := by
  classical
  let D : Set (Space n) := {x | 0 ≤ g x}
  let φ : Space n → Space 1 := fun x _ => g x
  let ψ : Space n → Space 1 := fun x _ => -g x
  have hnegset : S.Definable n {x | g x < 0} :=
    PlanarGraphAssembly.definable_lt_zero_of_graphOn hg
  have hD : S.Definable n D := by
    have h := S.definable_compl n hnegset
    convert h using 1
    ext x
    simp [D, not_lt]
  have hDc : S.Definable n Dᶜ := S.definable_compl n hD
  have hφ : DMapOn S univ φ := dmapOn_of_graphOn hg
  have hψgraph : S.Definable (n + 1) (graphOn (fun x => -g x)) := by
    have h := definable_graphOn_const_mul (S := S) (m := n) (-1) hg
    simpa only [neg_one_mul] using h
  have hψ : DMapOn S univ ψ := dmapOn_of_graphOn hψgraph
  have hφD : DMapOn S D φ := definableMap_restrict S hD hφ (subset_univ _)
  have hψD : DMapOn S Dᶜ ψ := definableMap_restrict S hDc hψ (subset_univ _)
  have hpw := definableMap_piecewise S hφD hψD
  have heq : piecewiseMap D φ ψ = fun x : Space n => (fun _ : Fin 1 => |g x|) := by
    funext x i
    by_cases hx : x ∈ D
    · rw [piecewiseMap_of_mem hx]
      change 0 ≤ g x at hx
      simp [φ, abs_of_nonneg hx]
    · rw [piecewiseMap_of_not_mem hx]
      have hx' : g x < 0 := by
        change ¬0 ≤ g x at hx
        exact lt_of_not_ge hx
      simp [ψ, abs_of_neg hx']
  rw [heq] at hpw
  exact graphOn_of_dmapOn hpw

/-- Definability of a strict constant upper bound on the norm of a scalar. -/
theorem definable_norm_lt_const_of_graphOn {S : OMinStructure} {n : ℕ}
    {g : Space n → ℝ} (hg : S.Definable (n + 1) (graphOn g)) (c : ℝ) :
    S.Definable n {p | ‖g p‖ < c} := by
  have ha := definable_graphOn_abs hg
  have hc := definable_graphOn_const (S := S) (m := n) c
  have hma := definable_graphOn_const_mul (S := S) (m := n) (-1) ha
  have hsum := definable_graphOn_add hc hma
  have hpos := PlanarGraphAssembly.definable_zero_lt_of_graphOn hsum
  convert hpos using 1
  ext p
  change ‖g p‖ < c ↔ 0 < c + -1 * |g p|
  rw [Real.norm_eq_abs]
  constructor <;> intro h <;> linarith

/-- Definability of a strict constant lower bound on the norm of a scalar. -/
theorem definable_const_lt_norm_of_graphOn {S : OMinStructure} {n : ℕ}
    {g : Space n → ℝ} (hg : S.Definable (n + 1) (graphOn g)) (c : ℝ) :
    S.Definable n {p | c < ‖g p‖} := by
  have ha := definable_graphOn_abs hg
  have hc := definable_graphOn_const (S := S) (m := n) c
  have hmc := definable_graphOn_const_mul (S := S) (m := n) (-1) hc
  have hsum := definable_graphOn_add ha hmc
  have hpos := PlanarGraphAssembly.definable_zero_lt_of_graphOn hsum
  convert hpos using 1
  ext p
  change c < ‖g p‖ ↔ 0 < |g p| + -1 * c
  rw [Real.norm_eq_abs]
  constructor <;> intro h <;> linarith

/-- Definability of a strict comparison of two scalar norms. -/
theorem definable_norm_lt_const_mul_norm_of_graphOn {S : OMinStructure} {n : ℕ}
    {g h : Space n → ℝ} (hg : S.Definable (n + 1) (graphOn g))
    (hh : S.Definable (n + 1) (graphOn h)) (c : ℝ) :
    S.Definable n {p | ‖g p‖ < c * ‖h p‖} := by
  have ha := definable_graphOn_abs hg
  have hb := definable_graphOn_abs hh
  have hcb := definable_graphOn_const_mul (S := S) (m := n) c hb
  have hma := definable_graphOn_const_mul (S := S) (m := n) (-1) ha
  have hsum := definable_graphOn_add hcb hma
  have hpos := PlanarGraphAssembly.definable_zero_lt_of_graphOn hsum
  convert hpos using 1
  ext p
  change ‖g p‖ < c * ‖h p‖ ↔ 0 < c * |h p| + -1 * |g p|
  simp only [Real.norm_eq_abs]
  constructor <;> intro hlt <;> linarith

/-- The two planar coordinate partials have definable graphs. -/
theorem definable_fderiv_plane_zero_graph {S : OMinStructure} {f : Plane → ℝ}
    (hf : S.Definable 3 (graphOn f)) :
    S.Definable 3 (graphOn (fun p => (fderiv ℝ f p) ![1, 0])) := by
  simpa only [PlanarGraphAssembly.fderivCoord_plane_zero] using
    DefinableFDeriv.definable_fderivCoord_apply_graph S hf 0

/-- The second planar coordinate partial has a definable graph. -/
theorem definable_fderiv_plane_one_graph {S : OMinStructure} {f : Plane → ℝ}
    (hf : S.Definable 3 (graphOn f)) :
    S.Definable 3 (graphOn (fun p => (fderiv ℝ f p) ![0, 1])) := by
  simpa only [PlanarGraphAssembly.fderivCoord_plane_one] using
    DefinableFDeriv.definable_fderivCoord_apply_graph S hf 1

/-- The small-both-partials region is definable. -/
theorem definable_smallBothRegion_of_graphOn {S : OMinStructure} {f : Plane → ℝ}
    {B : Set Plane} (hB : S.Definable 2 B) (hf : S.Definable 3 (graphOn f)) :
    S.Definable 2 (smallBothRegion f B) := by
  have hx := definable_norm_lt_const_of_graphOn (definable_fderiv_plane_zero_graph hf) 2
  have hy := definable_norm_lt_const_of_graphOn (definable_fderiv_plane_one_graph hf) 2
  exact lemma_3_1_i_proof S (lemma_3_1_i_proof S hB hx) hy

/-- The dominant-first-partial region is definable. -/
theorem definable_dominantXRegion_of_graphOn {S : OMinStructure} {f : Plane → ℝ}
    {B : Set Plane} (hB : S.Definable 2 B) (hf : S.Definable 3 (graphOn f)) :
    S.Definable 2 (dominantXRegion f B) := by
  have hx := definable_const_lt_norm_of_graphOn (definable_fderiv_plane_zero_graph hf) 1
  have hxy := definable_norm_lt_const_mul_norm_of_graphOn
    (definable_fderiv_plane_one_graph hf) (definable_fderiv_plane_zero_graph hf) 2
  exact lemma_3_1_i_proof S (lemma_3_1_i_proof S hB hx) hxy

/-- The dominant-second-partial region is definable. -/
theorem definable_dominantYRegion_of_graphOn {S : OMinStructure} {f : Plane → ℝ}
    {B : Set Plane} (hB : S.Definable 2 B) (hf : S.Definable 3 (graphOn f)) :
    S.Definable 2 (dominantYRegion f B) := by
  have hy := definable_const_lt_norm_of_graphOn (definable_fderiv_plane_one_graph hf) 1
  have hyx := definable_norm_lt_const_mul_norm_of_graphOn
    (definable_fderiv_plane_zero_graph hf) (definable_fderiv_plane_one_graph hf) 2
  exact lemma_3_1_i_proof S (lemma_3_1_i_proof S hB hy) hyx

/-- Total side-first map of a definable scalar function is definable. -/
theorem dmapOn_sideFirst_of_graphOn {S : OMinStructure} {f : Plane → ℝ}
    (hf : S.Definable 3 (graphOn f)) : DMapOn S univ (sideFirst f) := by
  apply dmapOn_univ_of_graphOf
  have hx : S.Definable 3 (graphOn (fun p : Plane => p 0)) :=
    graphOn_of_dmapOn (dmapOn_coord S 0)
  have hp := definable_graphOf_pair hx hf
  have heq : (fun p : Plane =>
      pair (fun _ : Fin 1 => p 0) (fun _ : Fin 1 => f p)) = sideFirst f := by
    funext p i
    fin_cases i <;> rfl
  rw [heq] at hp
  exact hp

/-- Total height-first map of a definable scalar function is definable. -/
theorem dmapOn_heightFirst_of_graphOn {S : OMinStructure} {f : Plane → ℝ}
    (hf : S.Definable 3 (graphOn f)) : DMapOn S univ (heightFirst f) := by
  apply dmapOn_univ_of_graphOf
  have hy : S.Definable 3 (graphOn (fun p : Plane => p 1)) :=
    graphOn_of_dmapOn (dmapOn_coord S 1)
  have hp := definable_graphOf_pair hf hy
  have heq : (fun p : Plane =>
      pair (fun _ : Fin 1 => f p) (fun _ : Fin 1 => p 1)) = heightFirst f := by
    funext p i
    fin_cases i <;> rfl
  rw [heq] at hp
  exact hp

/-- A side-first image with definable source and total height graph is definable. -/
theorem definable_sideFirst_image_of_graphOn {S : OMinStructure} {f : Plane → ℝ}
    {U : Set Plane} (hU : S.Definable 2 U) (hf : S.Definable 3 (graphOn f)) :
    S.Definable 2 (sideFirst f '' U) := by
  simpa only [inter_univ] using definableMap_image S hU (dmapOn_sideFirst_of_graphOn hf)

/-- A height-first image with definable source and total height graph is definable. -/
theorem definable_heightFirst_image_of_graphOn {S : OMinStructure} {f : Plane → ℝ}
    {U : Set Plane} (hU : S.Definable 2 U) (hf : S.Definable 3 (graphOn f)) :
    S.Definable 2 (heightFirst f '' U) := by
  simpa only [inter_univ] using definableMap_image S hU (dmapOn_heightFirst_of_graphOn hf)

/-- The remaining global geometric input: every bounded open definable planar
set has a finite open controlled-arc cover. -/
def OpenDefinableControlledArcCover (S : OMinStructure) : Prop :=
  ∀ U : Set Plane, S.Definable 2 U → IsOpen U → Bornology.IsBounded U →
    OpenControlledArcCover U

/-- Restricting a bounded Lipschitz graph piece to an arbitrary ambient subset. -/
theorem IsBoundedLipschitzGraphPiece.inter {n d : ℕ} {A R : Set (Space n)}
    (hA : IsBoundedLipschitzGraphPiece (d := d) A) :
    IsBoundedLipschitzGraphPiece (d := d) (A ∩ R) := by
  obtain ⟨k, e, B, K, q, hB, hq, himage⟩ := hA
  let D : Set (Space d) := {x | x ∈ B ∧ e (pair x (q x)) ∈ R}
  refine ⟨k, e, D, K, q, hB.subset (fun x hx => hx.1), hq.mono (fun x hx => hx.1), ?_⟩
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hwB : fst w ∈ B := hw.2.1
    have hpA : e w ∈ A := by
      rw [← himage]
      exact ⟨w, ⟨hw.1, hwB⟩, rfl⟩
    have hpR : e w ∈ R := by
      have h := hw.2.2
      have hww : pair (fst w) (q (fst w)) = w := by
        rw [hw.1]
        exact pair_fst_snd w
      rwa [hww] at h
    exact ⟨hpA, hpR⟩
  · rintro ⟨hpA, hpR⟩
    rw [← himage] at hpA
    obtain ⟨w, hw, rfl⟩ := hpA
    have hwD : fst w ∈ D := by
      refine ⟨hw.2, ?_⟩
      have hww : pair (fst w) (q (fst w)) = w := by
        rw [hw.1]
        exact pair_fst_snd w
      rw [hww]
      exact hpR
    exact ⟨w, ⟨hw.1, hwD⟩, rfl⟩

/-- Restriction of a finite graph cover to an arbitrary subset. -/
theorem FiniteGraphCoverTwo.inter {A R : Set (Space 3)}
    (hA : FiniteGraphCoverTwo A) : FiniteGraphCoverTwo (A ∩ R) := by
  classical
  obtain ⟨T, hTf, hAT, hT⟩ := hA
  refine ⟨(fun B => B ∩ R) '' T, hTf.image _, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hxA, hxR⟩
      rw [hAT] at hxA
      obtain ⟨B, hBT, hxB⟩ := Set.mem_sUnion.mp hxA
      exact Set.mem_sUnion.mpr ⟨B ∩ R, ⟨B, hBT, rfl⟩, ⟨hxB, hxR⟩⟩
    · intro hx
      obtain ⟨C, ⟨B, hBT, rfl⟩, hxC⟩ := Set.mem_sUnion.mp hx
      rw [hAT]
      exact ⟨Set.mem_sUnion.mpr ⟨B, hBT, hxC.1⟩, hxC.2⟩
  · rintro C ⟨B, hBT, rfl⟩
    exact IsBoundedLipschitzGraphPiece.inter (R := R) (hT B hBT)

/-- Induction over a finite family of exact graph covers. -/
theorem finiteGraphCoverTwo_sUnion_finset (D : Finset (Set (Space 3)))
    (hD : ∀ A ∈ D, FiniteGraphCoverTwo A) : FiniteGraphCoverTwo (⋃₀ (D : Set (Set (Space 3)))) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      refine ⟨∅, Set.finite_empty, by simp, by simp⟩
  | @insert A D hAD ih =>
      rw [Finset.coe_insert, sUnion_insert]
      exact (hD A (Finset.mem_insert_self A D)).union
        (ih fun B hB => hD B (Finset.mem_insert_of_mem hB))

/-- The remaining lower-index exact graph-cover input. -/
def LowerIndexPlanarGraphCover (S : OMinStructure) : Prop :=
  ∀ {C : Set Plane} {e : ℕ} {f : Plane → ℝ}, IsCell S 2 C e → e ≤ 1 →
    ContinuousOn f C → S.Definable 3 (PlanarGraphAssembly.graphOver C f) →
    Bornology.IsBounded (PlanarGraphAssembly.graphOver C f) →
    FiniteGraphCoverTwo (PlanarGraphAssembly.graphOver C f)

/-- Restrict a whole graph cover to a surface parametrized over a subset. -/
theorem finiteGraphCoverTwo_surfaceParam_restrict_of_graphOver
    {C U : Set Plane} {f : Plane → ℝ} (hU : U ⊆ C)
    (hcover : FiniteGraphCoverTwo (PlanarGraphAssembly.graphOver C f)) :
    FiniteGraphCoverTwo (FinitenessTwo.surfaceParam f '' U) := by
  have hwhole : FiniteGraphCoverTwo (FinitenessTwo.surfaceParam f '' C) := by
    rwa [PlanarGraphAssembly.surfaceParam_image_eq_graphOver]
  have hi := hwhole.inter (R := FinitenessTwo.surfaceParam f '' U)
  rwa [Set.inter_eq_right.mpr (image_mono hU)] at hi

/-- Full-index sign-adapted cell step for a dominant-second-partial patch. -/
theorem finiteGraphCoverTwo_dominantY_of_cell_two_oneSign
    (S : OMinStructure) (regular : OpenDefinableControlledArcCover S)
    {C : Set Plane} {f : Plane → ℝ} (hC : IsCell S 2 C 2)
    (hf : ContDiffOn ℝ 1 f C) (hfdef : S.Definable 3 (graphOn f))
    (hsign : PlanarGraphAssembly.OneSignOn
      (fun p => (fderiv ℝ f p) ![0, 1]) C)
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver C f)) :
    FiniteGraphCoverTwo (surfaceParam f '' dominantYRegion f C) := by
  have hBopen : IsOpen C := IsCell.isOpen_of_index_eq hC rfl
  have hBbdd : Bornology.IsBounded C :=
    PlanarGraphAssembly.isBounded_base_of_isBounded_graphOver hbdd
  have hfbbdd : Bornology.IsBounded (f '' C) :=
    PlanarGraphAssembly.isBounded_image_of_isBounded_graphOver hbdd
  have hconn : FinitenessTwo.OrdConnectedVertical C :=
    PlanarGraphAssembly.ordConnectedVertical_of_isCell_two hC
  have hDx : ContinuousOn (fun p => ((fderiv ℝ f p) ![1, 0])) C :=
    (hf.continuousOn_fderiv_of_isOpen hBopen le_rfl).clm_apply continuousOn_const
  have hDy : ContinuousOn (fun p => ((fderiv ℝ f p) ![0, 1])) C :=
    (hf.continuousOn_fderiv_of_isOpen hBopen le_rfl).clm_apply continuousOn_const
  have hlargeYOpen : IsOpen (dominantYRegion f C) :=
    isOpen_inter_lt_of_continuousOn₂
      (isOpen_inter_lt_of_continuousOn hBopen hDy.norm 1)
      (hDx.norm.mono inter_subset_left)
      ((continuousOn_const.mul hDy.norm).mono inter_subset_left)
  have hlargeYB : dominantYRegion f C ⊆ C := fun p hp => hp.1.1
  have hinjLarge : InjOn (sideFirst f)
      (C ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖}) := by
    rcases hsign with hy | hy
    · exact FinitenessTwo.injOn_sideFirst_large_of_verticalMono hBopen hf
        (PlanarGraphAssembly.verticalMonoOn_of_deriv_nonneg hBopen hf hconn hy) hconn
    · exact PlanarGraphAssembly.injOn_sideFirst_large_of_verticalAnti hBopen hf
        (PlanarGraphAssembly.verticalAntiOn_of_deriv_nonpos hBopen hf hconn hy) hconn
  have hinj : InjOn (sideFirst f) (dominantYRegion f C) := by
    apply hinjLarge.mono
    rintro p ⟨⟨hpC, hy⟩, hyx⟩
    exact ⟨hpC, hy⟩
  have hb : ∀ p ∈ dominantYRegion f C, (fderiv ℝ f p) ![0, 1] ≠ 0 := by
    rintro p ⟨⟨hpC, hy⟩, hyx⟩ hzero
    change 1 < ‖(fderiv ℝ f p) ![0, 1]‖ at hy
    rw [hzero, norm_zero] at hy
    linarith
  have hVopen : IsOpen (sideFirst f '' dominantYRegion f C) :=
    isOpen_image_sideFirst hlargeYOpen (hf.mono hlargeYB) hb
  have hVbdd : Bornology.IsBounded (sideFirst f '' dominantYRegion f C) := by
    rw [← Bornology.forall_isBounded_image_eval_iff]
    intro i
    fin_cases i
    · exact ((hBbdd.subset hlargeYB).image_eval (0 : Fin 2)).subset (by
        rintro r ⟨q, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, by simp [sideFirst]⟩)
    · convert hfbbdd.subset (image_mono hlargeYB) using 1
      simp [sideFirst, image_image]
  have hVdef : S.Definable 2 (sideFirst f '' dominantYRegion f C) :=
    definable_sideFirst_image_of_graphOn
      (definable_dominantYRegion_of_graphOn (IsCell.definable S hC) hfdef) hfdef
  have harc : OpenControlledArcCover (sideFirst f '' dominantYRegion f C) :=
    regular _ hVdef hVopen hVbdd
  apply finiteGraphCoverTwo_inverseY_of_openControlledArcCover
    hlargeYOpen (hBbdd.subset hlargeYB) (hf.mono hlargeYB) hinj
    (hfbbdd.subset (image_mono hlargeYB)) _ _ harc
  · rintro p ⟨⟨hpC, hy⟩, hyx⟩
    change 1 < ‖(fderiv ℝ f p) ![0, 1]‖ at hy
    simpa only [Real.norm_eq_abs] using hy.le
  · rintro p ⟨⟨hpC, hy⟩, hyx⟩
    change ‖(fderiv ℝ f p) ![1, 0]‖ < 2 * ‖(fderiv ℝ f p) ![0, 1]‖ at hyx
    simpa only [Real.norm_eq_abs] using hyx.le

/-- Assemble exact graph covers indexed by a finite set. -/
theorem finiteGraphCoverTwo_biUnion_finset {ι : Type*} (E : Finset ι)
    (G : ι → Set (Space 3)) (hG : ∀ C ∈ E, FiniteGraphCoverTwo (G C)) :
    FiniteGraphCoverTwo (⋃ C ∈ (E : Set ι), G C) := by
  classical
  let F : Finset (Set (Space 3)) := E.image G
  have hFset : ⋃₀ (F : Set (Set (Space 3))) = ⋃ C ∈ (E : Set ι), G C := by
    ext x
    simp only [F, Finset.coe_image, mem_sUnion, mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨A, ⟨C, hCE, rfl⟩, hx⟩
      exact ⟨C, hCE, hx⟩
    · intro hx
      obtain ⟨C, hCE, hx⟩ := hx
      exact ⟨G C, ⟨C, hCE, rfl⟩, hx⟩
  rw [← hFset]
  apply finiteGraphCoverTwo_sUnion_finset
  intro A hA
  obtain ⟨C, hCE, rfl⟩ := Finset.mem_image.mp hA
  exact hG C hCE

/-- Exact graph-cover version of the landed sign-adapted dominant-second-partial
refinement, with lower-index charts isolated as the other named input. -/
theorem finiteGraphCoverTwo_dominantY_of_definable_isBounded
    (S : OMinStructure) (regular : OpenDefinableControlledArcCover S)
    (lower : LowerIndexPlanarGraphCover S)
    {B : Set Plane} {f : Plane → ℝ} (hBdef : S.Definable 2 B)
    (hfc : ContinuousOn f B) (hgr : S.Definable 3 (PlanarGraphAssembly.graphOver B f))
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver B f)) :
    FiniteGraphCoverTwo (surfaceParam f '' dominantYRegion f B) := by
  classical
  have hreal : DRealOn S 2 B f := by
    have hset : {p : Space 3 | init p ∈ B ∧ f (init p) = lastCoord p} =
        PlanarGraphAssembly.graphOver B f := by
      ext p
      simp only [PlanarGraphAssembly.graphOver, mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
    rw [DRealOn, hset]
    exact hgr
  let f₀ : Plane → ℝ := extendReal B f
  have hf₀def : S.Definable 3 (graphOn f₀) := definable_graphOn_extendReal hBdef hreal
  let dy₀ : Plane → ℝ := fun p => DefinableFDeriv.fderivCoord f₀ p 1
  have hdy₀def : S.Definable 3 (graphOn dy₀) :=
    DefinableFDeriv.definable_fderivCoord_apply_graph S hf₀def 1
  have hposdef : S.Definable 2 {p | 0 < dy₀ p} :=
    PlanarGraphAssembly.definable_zero_lt_of_graphOn hdy₀def
  have hnegdef : S.Definable 2 {p | dy₀ p < 0} :=
    PlanarGraphAssembly.definable_lt_zero_of_graphOn hdy₀def
  obtain ⟨D, ⟨hDcell, -, hDcover, hBpart⟩, hsignParts, hDc1⟩ :=
    (BandStep.c1RefinedBase_pos_all_proved S 2 (by norm_num))
      ({ {p | 0 < dy₀ p}, {p | dy₀ p < 0} } : Finset (Set Plane)) {f₀} B
      (by
        intro A hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · exact hposdef
        · exact hnegdef)
      (by simpa using hf₀def) hBdef
  let E : Finset (Set Plane) := D.filter (fun C => decide (C ⊆ B))
  let G : Set Plane → Set (Space 3) := fun C => surfaceParam f '' dominantYRegion f C
  have hBbdd : Bornology.IsBounded B :=
    PlanarGraphAssembly.isBounded_base_of_isBounded_graphOver hbdd
  have hparent : FiniteGraphCoverTwo (⋃ C ∈ (E : Set (Set Plane)), G C) := by
    apply finiteGraphCoverTwo_biUnion_finset
    intro C hCE
    have hdata := Finset.mem_filter.mp hCE
    have hCD : C ∈ D := hdata.1
    have hCB : C ⊆ B := of_decide_eq_true hdata.2
    obtain ⟨e, hC⟩ := hDcell C hCD
    have hfC : ContDiffOn ℝ 1 f C :=
      (hDc1 C hCD f₀ (Finset.mem_singleton_self f₀)).congr (fun x hx =>
        (extendReal_of_mem (hCB hx)).symm)
    have hCgr : S.Definable 3 (PlanarGraphAssembly.graphOver C f) :=
      PlanarGraphAssembly.definable_graphOver_of_subset (IsCell.definable S hC) hCB hgr
    have hCGraphBdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver C f) :=
      hbdd.subset (by
        intro q hq
        exact ⟨hCB hq.1, hq.2⟩)
    by_cases he2 : e = 2
    · subst e
      have hCopen : IsOpen C := IsCell.isOpen_of_index_eq hC rfl
      have heq (p : Plane) (hp : p ∈ C) : f =ᶠ[nhds p] f₀ := by
        filter_upwards [hCopen.mem_nhds hp] with q hq
        exact (extendReal_of_mem (hCB hq)).symm
      have hsign₀ : PlanarGraphAssembly.OneSignOn dy₀ C :=
        PlanarGraphAssembly.oneSignOn_of_partitions hCD
          (hsignParts {p | 0 < dy₀ p} (by simp))
          (hsignParts {p | dy₀ p < 0} (by simp))
      have hsign : PlanarGraphAssembly.OneSignOn
          (fun p => (fderiv ℝ f₀ p) ![0, 1]) C := by
        rcases hsign₀ with hpos | hneg
        · left
          intro p hp
          change 0 ≤ (fderiv ℝ f₀ p) ![0, 1]
          rw [← PlanarGraphAssembly.fderivCoord_plane_one]
          exact hpos p hp
        · right
          intro p hp
          change (fderiv ℝ f₀ p) ![0, 1] ≤ 0
          rw [← PlanarGraphAssembly.fderivCoord_plane_one]
          exact hneg p hp
      have hgraphset : PlanarGraphAssembly.graphOver C f₀ =
          PlanarGraphAssembly.graphOver C f := by
        ext q
        constructor
        · intro hq
          exact ⟨hq.1, hq.2.trans (extendReal_of_mem (hCB hq.1))⟩
        · intro hq
          exact ⟨hq.1, hq.2.trans (extendReal_of_mem (hCB hq.1)).symm⟩
      have hbdd₀ : Bornology.IsBounded (PlanarGraphAssembly.graphOver C f₀) := by
        rwa [hgraphset]
      have hcover₀ := finiteGraphCoverTwo_dominantY_of_cell_two_oneSign S regular
        hC (hDc1 C hCD f₀ (Finset.mem_singleton_self f₀)) hf₀def hsign hbdd₀
      have hfun : ∀ p ∈ C, f₀ p = f p := fun p hp => extendReal_of_mem (hCB hp)
      have hder : ∀ p ∈ C, fderiv ℝ f₀ p = fderiv ℝ f p := by
        intro p hp
        exact (heq p hp).fderiv_eq.symm
      have hset : surfaceParam f₀ '' dominantYRegion f₀ C =
          surfaceParam f '' dominantYRegion f C := by
        have hregion : dominantYRegion f₀ C = dominantYRegion f C := by
          ext p
          simp only [dominantYRegion, mem_inter_iff, mem_ofPred_eq]
          constructor <;> intro hp
          · have hpC := hp.1.1
            refine ⟨⟨hpC, ?_⟩, ?_⟩
            · change 1 < ‖(fderiv ℝ f p) ![0, 1]‖
              rw [← hder p hpC]
              exact hp.1.2
            · change ‖(fderiv ℝ f p) ![1, 0]‖ < 2 * ‖(fderiv ℝ f p) ![0, 1]‖
              rw [← hder p hpC]
              exact hp.2
          · have hpC := hp.1.1
            refine ⟨⟨hpC, ?_⟩, ?_⟩
            · change 1 < ‖(fderiv ℝ f₀ p) ![0, 1]‖
              rw [hder p hpC]
              exact hp.1.2
            · change ‖(fderiv ℝ f₀ p) ![1, 0]‖ < 2 * ‖(fderiv ℝ f₀ p) ![0, 1]‖
              rw [hder p hpC]
              exact hp.2
        rw [hregion]
        ext q
        constructor <;> rintro ⟨p, hp, rfl⟩
        · exact ⟨p, hp, by simp [FinitenessTwo.surfaceParam, hfun p hp.1.1]⟩
        · exact ⟨p, hp, by simp [FinitenessTwo.surfaceParam, hfun p hp.1.1]⟩
      rw [hset] at hcover₀
      exact hcover₀
    · have he : e ≤ 1 := by
        have hle := hC.index_le
        omega
      exact finiteGraphCoverTwo_surfaceParam_restrict_of_graphOver
        (show dominantYRegion f C ⊆ C from fun p hp => hp.1.1)
        (lower hC he hfC.continuousOn hCgr hCGraphBdd)
  have hcover : surfaceParam f '' dominantYRegion f B ⊆
      ⋃ C ∈ (E : Set (Set Plane)), G C := by
    rintro q ⟨p, hp, rfl⟩
    obtain ⟨C, hCD, hpC⟩ := hDcover p
    have hCB : C ⊆ B := by
      rcases hBpart C hCD with hCB | hdisj
      · exact hCB
      · exact absurd (Set.disjoint_left.mp hdisj hpC hp.1.1) not_false
    have hCE : C ∈ E := Finset.mem_filter.mpr ⟨hCD, decide_eq_true hCB⟩
    simp only [mem_iUnion]
    exact ⟨C, hCE, p, ⟨⟨hpC, hp.1.2⟩, hp.2⟩, rfl⟩
  have hi := hparent.inter (R := surfaceParam f '' dominantYRegion f B)
  rwa [Set.inter_eq_right.mpr hcover] at hi

/-- Exact graph-cover reduction for the small-both-partials region. -/
theorem finiteGraphCoverTwo_smallBoth_of_definable_isBounded
    (S : OMinStructure) (regular : OpenDefinableControlledArcCover S)
    (lower : LowerIndexPlanarGraphCover S)
    {B : Set Plane} {f : Plane → ℝ} (hBdef : S.Definable 2 B)
    (hfc : ContinuousOn f B) (hgr : S.Definable 3 (PlanarGraphAssembly.graphOver B f))
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver B f)) :
    FiniteGraphCoverTwo (surfaceParam f '' smallBothRegion f B) := by
  classical
  have hreal : DRealOn S 2 B f := by
    have hset : {p : Space 3 | init p ∈ B ∧ f (init p) = lastCoord p} =
        PlanarGraphAssembly.graphOver B f := by
      ext p
      simp only [PlanarGraphAssembly.graphOver, mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
    rw [DRealOn, hset]
    exact hgr
  let f₀ : Plane → ℝ := extendReal B f
  have hf₀def : S.Definable 3 (graphOn f₀) := definable_graphOn_extendReal hBdef hreal
  obtain ⟨D, hDcell, -, hDcover, hDc1⟩ :=
    exists_subdecomp_contDiff_of_c1RefinedBase
      (BandStep.c1RefinedBase_pos_all_proved S 2 (by norm_num)) hBdef f₀ hf₀def
  let G : Set Plane → Set (Space 3) := fun C => surfaceParam f '' smallBothRegion f C
  have hBbdd : Bornology.IsBounded B :=
    PlanarGraphAssembly.isBounded_base_of_isBounded_graphOver hbdd
  have hparent : FiniteGraphCoverTwo (⋃ C ∈ (D : Set (Set Plane)), G C) := by
    apply finiteGraphCoverTwo_biUnion_finset
    intro C hCD
    obtain ⟨e, hC, hCB⟩ := hDcell C hCD
    have hfC : ContDiffOn ℝ 1 f C :=
      (hDc1 C hCD).congr (fun x hx => (extendReal_of_mem (hCB hx)).symm)
    have hCgr : S.Definable 3 (PlanarGraphAssembly.graphOver C f) :=
      PlanarGraphAssembly.definable_graphOver_of_subset (IsCell.definable S hC) hCB hgr
    have hCGraphBdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver C f) :=
      hbdd.subset (by
        intro q hq
        exact ⟨hCB hq.1, hq.2⟩)
    by_cases he2 : e = 2
    · subst e
      have hCopen : IsOpen C := IsCell.isOpen_of_index_eq hC rfl
      have heq (p : Plane) (hp : p ∈ C) : f =ᶠ[nhds p] f₀ := by
        filter_upwards [hCopen.mem_nhds hp] with q hq
        exact (extendReal_of_mem (hCB hq)).symm
      have hf₀C : ContDiffOn ℝ 1 f₀ C := hDc1 C hCD
      have hDx : ContinuousOn (fun p => ((fderiv ℝ f₀ p) ![1, 0])) C :=
        (hf₀C.continuousOn_fderiv_of_isOpen hCopen le_rfl).clm_apply continuousOn_const
      have hDy : ContinuousOn (fun p => ((fderiv ℝ f₀ p) ![0, 1])) C :=
        (hf₀C.continuousOn_fderiv_of_isOpen hCopen le_rfl).clm_apply continuousOn_const
      have hVopen : IsOpen (smallBothRegion f₀ C) :=
        isOpen_inter_gt_of_continuousOn
          (isOpen_inter_gt_of_continuousOn hCopen hDx.norm 2)
          (hDy.norm.mono inter_subset_left) 2
      have hVdef : S.Definable 2 (smallBothRegion f₀ C) :=
        definable_smallBothRegion_of_graphOn (IsCell.definable S hC) hf₀def
      have hVbdd : Bornology.IsBounded (smallBothRegion f₀ C) :=
        (hBbdd.subset hCB).subset (fun p hp => hp.1.1)
      have harc : OpenControlledArcCover (smallBothRegion f₀ C) :=
        regular _ hVdef hVopen hVbdd
      have hcover₀ : FiniteGraphCoverTwo (surfaceParam f₀ '' smallBothRegion f₀ C) := by
        apply finiteGraphCoverTwo_of_bounded_partials_openControlledArcCover
          hVopen hVbdd (hf₀C.mono (fun p hp => hp.1.1)) (N := 4) _ harc
        rintro p ⟨⟨hpC, hx⟩, hy⟩
        change ‖(fderiv ℝ f₀ p) ![1, 0]‖ < 2 at hx
        change ‖(fderiv ℝ f₀ p) ![0, 1]‖ < 2 at hy
        change ‖(fderiv ℝ f₀ p) ![1, 0]‖ + ‖(fderiv ℝ f₀ p) ![0, 1]‖ ≤ (4 : ℝ)
        linarith
      have hfun : ∀ p ∈ C, f₀ p = f p := fun p hp => extendReal_of_mem (hCB hp)
      have hder : ∀ p ∈ C, fderiv ℝ f₀ p = fderiv ℝ f p := by
        intro p hp
        exact (heq p hp).fderiv_eq.symm
      have hset : surfaceParam f₀ '' smallBothRegion f₀ C =
          surfaceParam f '' smallBothRegion f C := by
        have hregion : smallBothRegion f₀ C = smallBothRegion f C := by
          ext p
          simp only [smallBothRegion, mem_inter_iff, mem_ofPred_eq]
          constructor <;> intro hp
          · have hpC := hp.1.1
            refine ⟨⟨hpC, ?_⟩, ?_⟩
            · change ‖(fderiv ℝ f p) ![1, 0]‖ < 2
              rw [← hder p hpC]
              exact hp.1.2
            · change ‖(fderiv ℝ f p) ![0, 1]‖ < 2
              rw [← hder p hpC]
              exact hp.2
          · have hpC := hp.1.1
            refine ⟨⟨hpC, ?_⟩, ?_⟩
            · change ‖(fderiv ℝ f₀ p) ![1, 0]‖ < 2
              rw [hder p hpC]
              exact hp.1.2
            · change ‖(fderiv ℝ f₀ p) ![0, 1]‖ < 2
              rw [hder p hpC]
              exact hp.2
        rw [hregion]
        ext q
        constructor <;> rintro ⟨p, hp, rfl⟩
        · exact ⟨p, hp, by simp [FinitenessTwo.surfaceParam, hfun p hp.1.1]⟩
        · exact ⟨p, hp, by simp [FinitenessTwo.surfaceParam, hfun p hp.1.1]⟩
      rw [hset] at hcover₀
      exact hcover₀
    · have he : e ≤ 1 := by
        have hle := hC.index_le
        omega
      exact finiteGraphCoverTwo_surfaceParam_restrict_of_graphOver
        (show smallBothRegion f C ⊆ C from fun p hp => hp.1.1)
        (lower hC he hfC.continuousOn hCgr hCGraphBdd)
  have hcover : surfaceParam f '' smallBothRegion f B ⊆
      ⋃ C ∈ (D : Set (Set Plane)), G C := by
    rintro q ⟨p, hp, rfl⟩
    obtain ⟨C, hCD, hpC⟩ := hDcover p hp.1.1
    simp only [mem_iUnion]
    exact ⟨C, hCD, p, ⟨⟨hpC, hp.1.2⟩, hp.2⟩, rfl⟩
  have hi := hparent.inter (R := surfaceParam f '' smallBothRegion f B)
  rwa [Set.inter_eq_right.mpr hcover] at hi

/-- Ambient isometries preserve bounded Lipschitz graph pieces. -/
theorem IsBoundedLipschitzGraphPiece.image_isometryEquiv {m n d : ℕ}
    {A : Set (Space m)} (hA : IsBoundedLipschitzGraphPiece (d := d) A)
    (e : Space m ≃ᵢ Space n) : IsBoundedLipschitzGraphPiece (d := d) (e '' A) := by
  obtain ⟨k, e₀, B, K, q, hB, hq, himage⟩ := hA
  refine ⟨k, e₀.trans e, B, K, q, hB, hq, ?_⟩
  calc
    (e₀.trans e) '' (graphOf q ∩ {p | fst p ∈ B}) =
        e '' (e₀ '' (graphOf q ∩ {p | fst p ∈ B})) :=
      (Set.image_image e e₀ (graphOf q ∩ {p | fst p ∈ B})).symm
    _ = e '' A := congrArg (fun Z => e '' Z) himage

/-- Ambient isometries preserve finite graph covers. -/
theorem FiniteGraphCoverTwo.image_isometryEquiv {A : Set (Space 3)}
    (hA : FiniteGraphCoverTwo A) (e : Space 3 ≃ᵢ Space 3) :
    FiniteGraphCoverTwo (e '' A) := by
  classical
  obtain ⟨T, hTf, hAT, hT⟩ := hA
  refine ⟨(fun B => e '' B) '' T, hTf.image _, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hAT] at hy
      obtain ⟨B, hBT, hyB⟩ := Set.mem_sUnion.mp hy
      exact Set.mem_sUnion.mpr ⟨e '' B, ⟨B, hBT, rfl⟩, ⟨y, hyB, rfl⟩⟩
    · intro hx
      obtain ⟨C, ⟨B, hBT, rfl⟩, hx⟩ := Set.mem_sUnion.mp hx
      obtain ⟨y, hyB, rfl⟩ := hx
      refine ⟨y, ?_, rfl⟩
      rw [hAT]
      exact Set.mem_sUnion.mpr ⟨B, hBT, hyB⟩
  · rintro C ⟨B, hBT, rfl⟩
    exact IsBoundedLipschitzGraphPiece.image_isometryEquiv (hT B hBT) e

/-- The swap of the first two coordinates in `Space 3` is involutive. -/
theorem permIso_swap3_invol (p : Space 3) :
    PlanarGraphAssembly.permIso PlanarGraphAssembly.swap3
      (PlanarGraphAssembly.permIso PlanarGraphAssembly.swap3 p) = p := by
  funext i
  fin_cases i <;>
    simp [PlanarGraphAssembly.permIso, PlanarGraphAssembly.permCLE,
      PlanarGraphAssembly.swap3, ContinuousLinearEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]

/-- Dominant-first-partial graph covers, transported from dominant-second ones. -/
theorem finiteGraphCoverTwo_dominantX_of_definable_isBounded
    (S : OMinStructure) (regular : OpenDefinableControlledArcCover S)
    (lower : LowerIndexPlanarGraphCover S)
    {B : Set Plane} {f : Plane → ℝ} (hBdef : S.Definable 2 B)
    (hfc : ContinuousOn f B) (hgr : S.Definable 3 (PlanarGraphAssembly.graphOver B f))
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver B f)) :
    FiniteGraphCoverTwo (surfaceParam f '' dominantXRegion f B) := by
  have hBsdef : S.Definable 2 (PlanarGraphAssembly.permIso PlanarGraphAssembly.swap2 '' B) :=
    PlanarGraphAssembly.definable_permIso_image hBdef PlanarGraphAssembly.swap2
  have hgrs : S.Definable 3 (PlanarGraphAssembly.graphOver
      (PlanarGraphAssembly.permIso PlanarGraphAssembly.swap2 '' B)
      (f ∘ PlanarGraphAssembly.permCLE PlanarGraphAssembly.swap2)) := by
    rw [PlanarGraphAssembly.graphOver_swap_image]
    exact PlanarGraphAssembly.definable_permIso_image hgr PlanarGraphAssembly.swap3
  have hbdds : Bornology.IsBounded (PlanarGraphAssembly.graphOver
      (PlanarGraphAssembly.permIso PlanarGraphAssembly.swap2 '' B)
      (f ∘ PlanarGraphAssembly.permCLE PlanarGraphAssembly.swap2)) := by
    rw [PlanarGraphAssembly.graphOver_swap_image]
    exact (PlanarGraphAssembly.permIso PlanarGraphAssembly.swap3).isometry.lipschitzWith.isBounded_image hbdd
  have hfcs : ContinuousOn (f ∘ PlanarGraphAssembly.permCLE PlanarGraphAssembly.swap2)
      (PlanarGraphAssembly.permIso PlanarGraphAssembly.swap2 '' B) := by
    apply hfc.comp (PlanarGraphAssembly.permCLE PlanarGraphAssembly.swap2).continuous.continuousOn
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hp
    simpa only [PlanarGraphAssembly.permCLE_permIso_swap2] using hq
  have hy := finiteGraphCoverTwo_dominantY_of_definable_isBounded S regular lower
    hBsdef hfcs hgrs hbdds
  rw [PlanarGraphAssembly.dominantYRegion_swap_image,
    PlanarGraphAssembly.surfaceParam_image_swap] at hy
  have hback := hy.image_isometryEquiv (PlanarGraphAssembly.permIso PlanarGraphAssembly.swap3)
  simpa only [Set.image_image, Function.comp_def, permIso_swap3_invol, Set.image_id] using hback

/-- Full planar-base finite Lipschitz graph-cover reduction.  The only two
remaining inputs are bounded open-definable controlled-arc covers and
lower-index graph covers. -/
theorem finiteGraphCoverTwo_of_definable_isBounded
    (S : OMinStructure) (regular : OpenDefinableControlledArcCover S)
    (lower : LowerIndexPlanarGraphCover S)
    {B : Set Plane} {f : Plane → ℝ} (hBdef : S.Definable 2 B)
    (hfc : ContinuousOn f B) (hgr : S.Definable 3 (PlanarGraphAssembly.graphOver B f))
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver B f)) :
    FiniteGraphCoverTwo (PlanarGraphAssembly.graphOver B f) := by
  have hsmall := finiteGraphCoverTwo_smallBoth_of_definable_isBounded S regular lower
    hBdef hfc hgr hbdd
  have hlargeX := finiteGraphCoverTwo_dominantX_of_definable_isBounded S regular lower
    hBdef hfc hgr hbdd
  have hlargeY := finiteGraphCoverTwo_dominantY_of_definable_isBounded S regular lower
    hBdef hfc hgr hbdd
  rw [← PlanarGraphAssembly.surfaceParam_image_eq_graphOver,
    small_union_dominantRegions f B, image_union, image_union]
  exact (hsmall.union hlargeX).union hlargeY

end
end ControlledArcCharts

end CountingOMinimal
#print axioms CountingOMinimal.WhitneyArcs.lipschitzOnWith_of_controlledLipschitzArcs_of_differentiableOn
#print axioms CountingOMinimal.WhitneyArcs.lipschitzOnWith_of_controlledLipschitzArcs_of_contDiffOn
#print axioms CountingOMinimal.WhitneyArcs.lipschitzOnWith_spaceOne
#print axioms CountingOMinimal.WhitneyArcs.graphOf_spaceOne_inter_mCellGraph
#print axioms CountingOMinimal.WhitneyArcs.isBoundedLipschitzGraphPiece_mCellGraph_of_controlledLipschitzArcs
#print axioms CountingOMinimal.IsBoundedLipschitzCell.index_le
#print axioms CountingOMinimal.IsBoundedLipschitzCell.isOpen_of_index_eq
#print axioms CountingOMinimal.IsBoundedLipschitzCell.lipschitzOnWith_of_differentiableOn
#print axioms CountingOMinimal.isBoundedLipschitzCell_mCellGraph_of_differentiableOn
#print axioms CountingOMinimal.finitePermutedBoundedLipschitzCellCover_mCellGraph_two
#print axioms CountingOMinimal.ControlledArcCharts.swapYZ_image_mCellGraph_eq_inverseSurfaceParamY
#print axioms CountingOMinimal.ControlledArcCharts.swapXZ_image_mCellGraph_eq_inverseSurfaceParam
#print axioms CountingOMinimal.ControlledArcCharts.isBoundedLipschitzGraphPiece_inverseY_of_controlledLipschitzArcs
#print axioms CountingOMinimal.ControlledArcCharts.isBoundedLipschitzGraphPiece_inverseX_of_controlledLipschitzArcs
#print axioms CountingOMinimal.ControlledArcCharts.surfaceParam_image_eq_mCellGraph
#print axioms CountingOMinimal.ControlledArcCharts.isBoundedLipschitzGraphPiece_of_bounded_partials_controlledLipschitzArcs
#print axioms CountingOMinimal.ControlledArcCharts.finite_lipschitzGraph_cover_of_controlledLipschitzArcs
#print axioms CountingOMinimal.ControlledArcCharts.FiniteGraphCoverTwo.union
#print axioms CountingOMinimal.ControlledArcCharts.finiteGraphCoverTwo_of_bounded_partials_openControlledArcCover
#print axioms CountingOMinimal.ControlledArcCharts.finiteGraphCoverTwo_inverseY_of_openControlledArcCover
#print axioms CountingOMinimal.ControlledArcCharts.finiteGraphCoverTwo_inverseX_of_openControlledArcCover
#print axioms CountingOMinimal.ControlledArcCharts.small_union_dominantRegions
#print axioms CountingOMinimal.ControlledArcCharts.finiteGraphCoverTwo_of_openControlledArcCover
#print axioms CountingOMinimal.ControlledArcCharts.definable_graphOn_abs
#print axioms CountingOMinimal.ControlledArcCharts.definable_dominantYRegion_of_graphOn
#print axioms CountingOMinimal.ControlledArcCharts.IsBoundedLipschitzGraphPiece.inter
#print axioms CountingOMinimal.ControlledArcCharts.FiniteGraphCoverTwo.inter
#print axioms CountingOMinimal.ControlledArcCharts.finiteGraphCoverTwo_dominantY_of_cell_two_oneSign
#print axioms CountingOMinimal.ControlledArcCharts.finiteGraphCoverTwo_dominantY_of_definable_isBounded
#print axioms CountingOMinimal.ControlledArcCharts.finiteGraphCoverTwo_smallBoth_of_definable_isBounded
#print axioms CountingOMinimal.ControlledArcCharts.IsBoundedLipschitzGraphPiece.image_isometryEquiv
#print axioms CountingOMinimal.ControlledArcCharts.FiniteGraphCoverTwo.image_isometryEquiv
#print axioms CountingOMinimal.ControlledArcCharts.finiteGraphCoverTwo_dominantX_of_definable_isBounded
#print axioms CountingOMinimal.ControlledArcCharts.finiteGraphCoverTwo_of_definable_isBounded
