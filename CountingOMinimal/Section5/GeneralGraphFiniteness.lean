/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: every bounded definable scalar graph has finite `H^d` — graphs in codimension one, all `d`

Paper context: §5, Proposition 5.6, the graph case of `(T)` at codimension one.

**Main theorem.**  `H_graphOver_ne_top_of_definable_isBounded`: for `d > 0`, a definable
`B ⊆ Space d` and a function `f` whose graph over `B` is definable and **bounded**,
`H (d+1) d (graph of f over B) ≠ ⊤`.  No continuity, openness, monotonicity, differentiability or
derivative bound is required — only definability of the base and of the graph, and boundedness.

Method: split the base into the region where all partials are `< 2` (there the whole derivative is
bounded, so `H_image_ne_top_of_bounded_fderivWithin` applies) and, for each coordinate `i`, the
region where `|∂ᵢ f| ≥ 1` and dominates all the others
(`exists_dominant_of_not_small`: a maximum partial satisfies `1 < |v i| ∧ ∀j, |v j| < 2|v i|`).  On a
dominant region the *height-fixing inverse chart* is an explicit linear equivalence with inverse norm
at most `1 + 2d` (`heightCoordEquiv`, `heightCoordEquiv_symm_nnnorm_le`), so the image is a bounded
`C¹` image with bounded derivative; the regions are open (`isOpen_smallRegion`,
`isOpen_dominantRegion`); the refinement is sign-adapted (`H_surfaceParam_dominant_ne_top_of_oneSign`);
coordinate swaps move the dominant coordinate to any position
(`H_surfaceParam_dominant_ne_top_of_definable_isBounded`); lower-index cells are null by the landed
rectification (`isJRectifiableModuloNull_cell`); and finitely many pieces assemble.

Supporting results, also unconditional: `H_graphOn_ne_top_of_coordinateMonoOpen` (coordinate-monotone
graphs over open bounded bases, no derivative bound) and `H_surfaceParam_ne_top_of_large_injective`
(the inverse-chart form with injectivity only where a partial exceeds 1).

What remains for `(T)`: bands (a band over a `(d-1)`-cell), and the case `n > d + 1`, where a `d`-cell
is a graph over a base whose ambient dimension exceeds `d`.

Provenance: swarm `smxg1v05h`, member m5; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.MCellArcs
import CountingOMinimal.Section5.AreaFiniteness
import CountingOMinimal.Section5.CoordinateMonoOpen
import CountingOMinimal.Section5.PlanarGraphFiniteness

namespace CountingOMinimal.MCellGeneral

open MeasureTheory Set Function Bornology
open PlanarGraphAssembly
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- The unit vector in coordinate `i`, in the supremum-normed space. -/
def coordDir {d : ℕ} (i : Fin d) : Space d := Pi.single i 1

@[simp] lemma coordDir_apply_same {d : ℕ} (i : Fin d) : coordDir i i = 1 := by
  simp [coordDir]

@[simp] lemma coordDir_apply_of_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) :
    coordDir i j = 0 := by
  simp [coordDir, Pi.single_apply, h]

/-- The coordinate partial derivative of a scalar function. -/
def coordPartial {d : ℕ} (f : Space d → ℝ) (p : Space d) (i : Fin d) : ℝ :=
  fderiv ℝ f p (coordDir i)

/-- All coordinate partials have norm `< 2`. -/
def smallRegion {d : ℕ} (f : Space d → ℝ) (B : Set (Space d)) : Set (Space d) :=
  B ∩ {p | ∀ i, ‖coordPartial f p i‖ < 2}

/-- One partial has norm `> 1` and dominates half every other partial. -/
def dominantRegion {d : ℕ} (f : Space d → ℝ) (B : Set (Space d))
    (i : Fin d) : Set (Space d) :=
  (B ∩ {p | 1 < ‖coordPartial f p i‖}) ∩
    {p | ∀ j, ‖coordPartial f p j‖ < 2 * ‖coordPartial f p i‖}

lemma mem_smallRegion {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)} {p : Space d} :
    p ∈ smallRegion f B ↔ p ∈ B ∧ ∀ i, ‖coordPartial f p i‖ < 2 := Iff.rfl

lemma mem_dominantRegion {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)}
    {p : Space d} {i : Fin d} :
    p ∈ dominantRegion f B i ↔
      p ∈ B ∧ 1 < ‖coordPartial f p i‖ ∧
        ∀ j, ‖coordPartial f p j‖ < 2 * ‖coordPartial f p i‖ := by
  simp only [dominantRegion, mem_inter_iff, mem_setOf_eq, and_assoc]

/-- A vector with no small coordinate bound has a dominant coordinate.  This
is the entire finite combinatorics behind the `(d+1)`-region cover: choose a
coordinate of maximum absolute partial derivative. -/
lemma exists_dominant_of_not_small {d : ℕ} [NeZero d] (v : Fin d → ℝ)
    (hv : ¬ ∀ i, ‖v i‖ < 2) :
    ∃ i, 1 < ‖v i‖ ∧ ∀ j, ‖v j‖ < 2 * ‖v i‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin d)).Nonempty)
  push_neg at hv
  obtain ⟨k, hk⟩ := hv
  have hi2 : 2 ≤ ‖v i‖ := hk.trans (hi k (Finset.mem_univ k))
  have hi0 : 0 < ‖v i‖ := by linarith
  refine ⟨i, by linarith, fun j => ?_⟩
  have hj := hi j (Finset.mem_univ j)
  nlinarith

/-- Every point of the base belongs to the small region or to one of the `d`
dominant regions.  Unlike a minor-based split, this statement concerns only
scalar graph coordinate changes. -/
lemma mem_small_or_dominant {d : ℕ} [NeZero d] (f : Space d → ℝ)
    {B : Set (Space d)} {p : Space d} (hp : p ∈ B) :
    p ∈ smallRegion f B ∨ ∃ i, p ∈ dominantRegion f B i := by
  by_cases hs : ∀ i, ‖coordPartial f p i‖ < 2
  · exact Or.inl ⟨hp, hs⟩
  · obtain ⟨i, hi, hdom⟩ := exists_dominant_of_not_small (coordPartial f p) hs
    exact Or.inr ⟨i, ⟨hp, hi⟩, hdom⟩

/-- Set-theoretic cover form of `mem_small_or_dominant`. -/
lemma subset_small_union_dominant {d : ℕ} [NeZero d] (f : Space d → ℝ)
    (B : Set (Space d)) :
    B ⊆ smallRegion f B ∪ ⋃ i, dominantRegion f B i := by
  intro p hp
  rcases mem_small_or_dominant f hp with h | ⟨i, hi⟩
  · exact Or.inl h
  · exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)

/-- Coordinate partials vary continuously on an open `C¹` base. -/
lemma continuousOn_coordPartial {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (i : Fin d) :
    ContinuousOn (fun p => coordPartial f p i) B :=
  (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const

/-- Open-set patch where a continuous real function is strictly below a constant. -/
lemma isOpen_inter_lt_const {E : Type*} [TopologicalSpace E] {B : Set E}
    {g : E → ℝ} (hB : IsOpen B) (hg : ContinuousOn g B) (a : ℝ) :
    IsOpen (B ∩ {p | g p < a}) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpB, hpa⟩
  filter_upwards [hB.mem_nhds hpB,
    (hg.continuousAt (hB.mem_nhds hpB)) (gt_mem_nhds hpa)] with q hqB hqa
  exact ⟨hqB, hqa⟩

/-- Open-set patch where a continuous real function is strictly above a constant. -/
lemma isOpen_inter_const_lt {E : Type*} [TopologicalSpace E] {B : Set E}
    {g : E → ℝ} (hB : IsOpen B) (hg : ContinuousOn g B) (a : ℝ) :
    IsOpen (B ∩ {p | a < g p}) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpB, hpa⟩
  filter_upwards [hB.mem_nhds hpB,
    (hg.continuousAt (hB.mem_nhds hpB)) (lt_mem_nhds hpa)] with q hqB hqa
  exact ⟨hqB, hqa⟩

/-- Open-set patch determined by a strict inequality of two continuous functions. -/
lemma isOpen_inter_lt {E : Type*} [TopologicalSpace E] {B : Set E}
    {g h : E → ℝ} (hB : IsOpen B) (hg : ContinuousOn g B) (hh : ContinuousOn h B) :
    IsOpen (B ∩ {p | g p < h p}) := by
  have hopen := isOpen_inter_const_lt hB (hh.sub hg) 0
  convert hopen using 1
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, Pi.sub_apply]
  constructor <;> rintro ⟨hp, hph⟩ <;> refine ⟨hp, ?_⟩
  · change 0 < h p - g p
    linarith
  · change 0 < h p - g p at hph
    change g p < h p
    linarith

lemma isOpen_smallRegion {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) : IsOpen (smallRegion f B) := by
  rw [show smallRegion f B = B ∩ ⋂ i, B ∩ {p | ‖coordPartial f p i‖ < 2} by
    ext p
    simp only [smallRegion, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    aesop]
  exact hB.inter (isOpen_iInter_of_finite fun i =>
    isOpen_inter_lt_const hB (continuousOn_coordPartial hB hf i).norm 2)

lemma isOpen_dominantRegion {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (i : Fin d) :
    IsOpen (dominantRegion f B i) := by
  have hlarge : IsOpen (B ∩ {p | 1 < ‖coordPartial f p i‖}) :=
    isOpen_inter_const_lt hB (continuousOn_coordPartial hB hf i).norm 1
  have hcomp (j : Fin d) : IsOpen
      (B ∩ {p | ‖coordPartial f p j‖ < 2 * ‖coordPartial f p i‖}) :=
    isOpen_inter_lt hB (continuousOn_coordPartial hB hf j).norm
      (continuousOn_const.mul (continuousOn_coordPartial hB hf i).norm)
  rw [show dominantRegion f B i = (B ∩ {p | 1 < ‖coordPartial f p i‖}) ∩
      ⋂ j, B ∩ {p | ‖coordPartial f p j‖ < 2 * ‖coordPartial f p i‖} by
    ext p; simp only [dominantRegion, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨⟨hpB, hi⟩, hj⟩
      exact ⟨⟨hpB, hi⟩, fun j => ⟨hpB, hj j⟩⟩
    · rintro ⟨⟨hpB, hi⟩, hj⟩
      exact ⟨⟨hpB, hi⟩, fun j => (hj j).2⟩]
  exact hlarge.inter (isOpen_iInter_of_finite hcomp)

/-- A continuous linear functional is bounded by the sum of its coordinate
bounds.  The domain and codomain here are `Space d` and `ℝ`, so the constant is
`d` in the supremum norm, with no dimension hidden in the estimate. -/
lemma norm_clm_le_of_coord_bound {d : ℕ} (D : Space d →L[ℝ] ℝ) {K : ℝ}
    (hK : ∀ i, ‖D (coordDir i)‖ ≤ K) : ‖D‖ ≤ d * K := by
  rcases isEmpty_or_nonempty (Fin d) with hempty | hnonempty
  · have hd : d = 0 := by
      rw [← Fintype.card_fin d]
      exact Fintype.card_eq_zero_iff.mpr hempty
    subst d
    simp only [Nat.cast_zero, zero_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ le_rfl
    intro v
    have hv : v = 0 := Subsingleton.elim _ _
    rw [hv, D.map_zero]
    simp
  · have hK0 : 0 ≤ K :=
      (norm_nonneg (D (coordDir (Classical.choice hnonempty)))).trans
        (hK (Classical.choice hnonempty))
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Nat.cast_nonneg d) hK0)
    intro v
    have hv : v = ∑ i, v i • coordDir i := by
      calc
        v = ∑ i, Pi.single i (v i) := (Finset.univ_sum_single v).symm
        _ = ∑ i, v i • coordDir i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [coordDir, ← Pi.single_smul]
          simp
    calc
      ‖D v‖ = ‖D (∑ i, v i • coordDir i)‖ := by rw [← hv]
      _ = ‖∑ i, v i • D (coordDir i)‖ := by simp only [map_sum, map_smul]
      _ ≤ ∑ i, ‖v i • D (coordDir i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, K * ‖v‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul]
        calc
          ‖v i‖ * ‖D (coordDir i)‖ ≤ ‖v‖ * K :=
            mul_le_mul (norm_le_pi_norm v i) (hK i) (norm_nonneg _) (norm_nonneg v)
          _ = K * ‖v‖ := mul_comm _ _
      _ = (d : ℝ) * (K * ‖v‖) := by simp
      _ = ((d : ℝ) * K) * ‖v‖ := by ring

lemma norm_fderiv_le_two_mul_dim_of_mem_small {d : ℕ} {f : Space d → ℝ}
    {B : Set (Space d)} {p : Space d} (hp : p ∈ smallRegion f B) :
    ‖fderiv ℝ f p‖ ≤ d * 2 := by
  apply norm_clm_le_of_coord_bound
  intro i
  exact (hp.2 i).le

/-- Replace coordinate `i` by the height `f p`.  This is the scalar-graph
coordinate change, not an arbitrary minor-based construction. -/
def heightCoord {d : ℕ} (f : Space d → ℝ) (i : Fin d) (p : Space d) : Space d :=
  Function.update p i (f p)

/-- Derivative of `heightCoord`, with the `i`-th coordinate projection replaced
by the functional `D`. -/
def heightDeriv {d : ℕ} (i : Fin d) (D : Space d →L[ℝ] ℝ) : Space d →L[ℝ] Space d :=
  ContinuousLinearMap.pi (Function.update (fun j => ContinuousLinearMap.proj j) i D)

@[simp] lemma heightDeriv_apply {d : ℕ} (i : Fin d) (D : Space d →L[ℝ] ℝ)
    (p : Space d) : heightDeriv i D p = Function.update p i (D p) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [heightDeriv]
  · simp [heightDeriv, h]

lemma hasFDerivAt_heightCoord {d : ℕ} {f : Space d → ℝ} {p : Space d}
    (i : Fin d) (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (heightCoord f i) (heightDeriv i (fderiv ℝ f p)) p := by
  apply hasFDerivAt_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    have hD : (Function.update (fun j => (ContinuousLinearMap.proj j : Space d →L[ℝ] ℝ)) i
        (fderiv ℝ f p)) i = fderiv ℝ f p := by simp
    rw [hD]
    simpa [heightCoord] using hf.hasFDerivAt
  · have hD : (Function.update (fun j => (ContinuousLinearMap.proj j : Space d →L[ℝ] ℝ)) i
        (fderiv ℝ f p)) j = ContinuousLinearMap.proj j := by simp [h]
    rw [hD]
    simpa [heightCoord, h] using (hasFDerivAt_apply (𝕜 := ℝ) j p)

/-- Set coordinate `i` to zero, as a continuous linear map. -/
def zeroCoordDeriv {d : ℕ} (i : Fin d) : Space d →L[ℝ] Space d :=
  ContinuousLinearMap.pi (Function.update (fun j => ContinuousLinearMap.proj j) i 0)

@[simp] lemma zeroCoordDeriv_apply {d : ℕ} (i : Fin d) (q : Space d) :
    zeroCoordDeriv i q = Function.update q i 0 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [zeroCoordDeriv]
  · simp [zeroCoordDeriv, h]

/-- Explicit inverse coordinate function when `D (coordDir i) ≠ 0`. -/
def heightInvFun {d : ℕ} (i : Fin d) (D : Space d →L[ℝ] ℝ) (q : Space d) : Space d :=
  Function.update q i ((q i - D (Function.update q i 0)) / D (coordDir i))

lemma apply_eq_coord_mul_add_apply_update {d : ℕ} (D : Space d →L[ℝ] ℝ)
    (i : Fin d) (p : Space d) :
    D p = D (coordDir i) * p i + D (Function.update p i 0) := by
  have hp : p = p i • coordDir i + Function.update p i 0 := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  calc
    D p = D (p i • coordDir i + Function.update p i 0) := congrArg D hp
    _ = p i * D (coordDir i) + D (Function.update p i 0) := by simp
    _ = D (coordDir i) * p i + D (Function.update p i 0) := by ring

@[simp] lemma update_update_zero {d : ℕ} (i : Fin d) (p : Space d) (a : ℝ) :
    Function.update (Function.update p i a) i 0 = Function.update p i 0 := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

@[simp] lemma update_heightDeriv_zero {d : ℕ} (i : Fin d) (D : Space d →L[ℝ] ℝ)
    (p : Space d) :
    Function.update (heightDeriv i D p) i 0 = Function.update p i 0 := by
  rw [heightDeriv_apply]
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

@[simp] lemma update_heightInvFun_zero {d : ℕ} (i : Fin d) (D : Space d →L[ℝ] ℝ)
    (q : Space d) :
    Function.update (heightInvFun i D q) i 0 = Function.update q i 0 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [heightInvFun]
  · simp [heightInvFun, h]

/-- The height-coordinate derivative is invertible, with the displayed
algebraic inverse.  No global inverse-function assertion is made here. -/
def heightCoordEquiv {d : ℕ} (i : Fin d) (D : Space d →L[ℝ] ℝ)
    (ha : D (coordDir i) ≠ 0) : Space d ≃L[ℝ] Space d :=
  ({ toLinearMap := (heightDeriv i D).toLinearMap
     invFun := heightInvFun i D
     left_inv := by
       intro p
       have hD := apply_eq_coord_mul_add_apply_update D i p
       funext j
       change (heightInvFun i D (heightDeriv i D p)) j = p j
       by_cases h : j = i
       · subst j
         simp only [LinearMap.coe_mk, AddHom.coe_mk, heightDeriv_apply,
           heightInvFun,update_self, update_heightDeriv_zero]
         rw [hD, update_update_zero]
         field_simp [ha]
         <;> ring
       · simp [heightInvFun, h]
     right_inv := by
       intro q
       have hD := apply_eq_coord_mul_add_apply_update D i (heightInvFun i D q)
       funext j
       change (heightDeriv i D (heightInvFun i D q)) j = q j
       by_cases h : j = i
       · subst j
         simp only [heightDeriv_apply, update_self]
         rw [hD]
         simp only [heightInvFun, update_self, update_heightInvFun_zero]
         rw [update_update_zero]
         field_simp [ha]
         <;> ring
       · simp [heightInvFun, h] } : Space d ≃ₗ[ℝ] Space d).toContinuousLinearEquiv

@[simp] lemma heightCoordEquiv_apply {d : ℕ} (i : Fin d) (D : Space d →L[ℝ] ℝ)
    (ha : D (coordDir i) ≠ 0) (p : Space d) :
    heightCoordEquiv i D ha p = heightDeriv i D p := rfl

@[simp] lemma heightCoordEquiv_symm_apply {d : ℕ} (i : Fin d) (D : Space d →L[ℝ] ℝ)
    (ha : D (coordDir i) ≠ 0) (q : Space d) :
    (heightCoordEquiv i D ha).symm q = heightInvFun i D q := rfl

lemma norm_update_zero_le {d : ℕ} (i : Fin d) (q : Space d) :
    ‖Function.update q i 0‖ ≤ ‖q‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg q)]
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simp only [Function.update_of_ne h]
    exact norm_le_pi_norm q j

lemma norm_apply_update_zero_le_of_dominant {d : ℕ} (i : Fin d)
    (D : Space d →L[ℝ] ℝ) (q : Space d)
    (hdom : ∀ j, ‖D (coordDir j)‖ ≤ 2 * ‖D (coordDir i)‖) :
    ‖D (Function.update q i 0)‖ ≤
      (2 * d) * ‖D (coordDir i)‖ * ‖q‖ := by
  have hD : ‖D‖ ≤ d * (2 * ‖D (coordDir i)‖) :=
    norm_clm_le_of_coord_bound D hdom
  calc
    ‖D (Function.update q i 0)‖ ≤ ‖D‖ * ‖Function.update q i 0‖ :=
      D.le_opNorm _
    _ ≤ (d * (2 * ‖D (coordDir i)‖)) * ‖q‖ :=
      mul_le_mul hD (norm_update_zero_le i q) (norm_nonneg _) (by positivity)
    _ = (2 * d) * ‖D (coordDir i)‖ * ‖q‖ := by ring

/-- Pointwise bound for the algebraic inverse on a dominant region. -/
lemma norm_heightInvFun_le {d : ℕ} (i : Fin d) (D : Space d →L[ℝ] ℝ)
    (ha : D (coordDir i) ≠ 0) (ha1 : 1 ≤ ‖D (coordDir i)‖)
    (hdom : ∀ j, ‖D (coordDir j)‖ ≤ 2 * ‖D (coordDir i)‖) (q : Space d) :
    ‖heightInvFun i D q‖ ≤ (1 + 2 * d) * ‖q‖ := by
  have ha0 : 0 < ‖D (coordDir i)‖ := norm_pos_iff.mpr ha
  have hrecip : 1 / ‖D (coordDir i)‖ ≤ (1 : ℝ) := by
    rw [div_le_iff₀ ha0]
    simpa using ha1
  have hDzero := norm_apply_update_zero_le_of_dominant i D q hdom
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * d)
    (norm_nonneg q))]
  intro j
  by_cases h : j = i
  · subst j
    rw [heightInvFun, Function.update_self, norm_div]
    calc
      ‖q i - D (Function.update q i 0)‖ / ‖D (coordDir i)‖ ≤
          (‖q‖ + (2 * d) * ‖D (coordDir i)‖ * ‖q‖) / ‖D (coordDir i)‖ := by
        apply div_le_div_of_nonneg_right _ ha0.le
        exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm q i) hDzero)
      _ = (1 / ‖D (coordDir i)‖ + 2 * d) * ‖q‖ := by
        field_simp
        <;> ring
      _ ≤ (1 + 2 * d) * ‖q‖ :=
        mul_le_mul_of_nonneg_right (add_le_add hrecip le_rfl) (norm_nonneg q)
  · rw [heightInvFun, Function.update_of_ne h]
    have hC : (1 : ℝ) ≤ 1 + 2 * d := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    calc
      ‖q j‖ ≤ ‖q‖ := norm_le_pi_norm q j
      _ ≤ (1 + 2 * d) * ‖q‖ := by
        nlinarith [norm_nonneg q]

/-- Uniform operator-norm bound for the inverse height-coordinate derivative.
The only inputs are the coordinate lower bound and the finite dominant-region
comparison, both available from `mem_dominantRegion`. -/
lemma heightCoordEquiv_symm_nnnorm_le {d : ℕ} (i : Fin d) (D : Space d →L[ℝ] ℝ)
    (ha : D (coordDir i) ≠ 0) (ha1 : 1 ≤ ‖D (coordDir i)‖)
    (hdom : ∀ j, ‖D (coordDir j)‖ ≤ 2 * ‖D (coordDir i)‖) :
    ‖((heightCoordEquiv i D ha).symm : Space d →L[ℝ] Space d)‖₊ ≤
      1 + 2 * (d : NNReal) := by
  rw [← NNReal.coe_le_coe]
  push_cast
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ 1 + 2 * d)
  intro q
  exact norm_heightInvFun_le i D ha ha1 hdom q

@[simp] lemma snocPt_castSucc_general {d : ℕ} (x : Space d) (t : ℝ) (j : Fin d) :
    snocPt x t (Fin.castSucc j) = x j := congrFun (init_snocPt x t) j

@[simp] lemma snocPt_last_general {d : ℕ} (x : Space d) (t : ℝ) :
    snocPt x t (Fin.last d) = t := lastCoord_snocPt x t

/-- A chart `(g q, h q)` with base coordinates followed by one height. -/
def snocChart {d : ℕ} (g : Space d → Space d) (h : Space d → ℝ)
    (q : Space d) : Space (d + 1) := snocPt (g q) (h q)

/-- Derivative of `snocChart`, packaged coordinate by coordinate. -/
def snocDeriv {d : ℕ} (D : Space d →L[ℝ] Space d) (E : Space d →L[ℝ] ℝ) :
    Space d →L[ℝ] Space (d + 1) :=
  ContinuousLinearMap.pi (fun k => Fin.lastCases
    (motive := fun _ : Fin (d + 1) => Space d →L[ℝ] ℝ) E
    (fun j => ContinuousLinearMap.proj j ∘L D) k)

lemma hasFDerivAt_snocChart {d : ℕ} {g : Space d → Space d} {h : Space d → ℝ}
    {D : Space d →L[ℝ] Space d} {E : Space d →L[ℝ] ℝ} {q : Space d}
    (hg : HasFDerivAt g D q) (hh : HasFDerivAt h E q) :
    HasFDerivAt (snocChart g h) (snocDeriv D E) q := by
  apply hasFDerivAt_pi.mpr
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simpa [snocChart, snocDeriv] using hh
  · simpa [snocChart, snocDeriv, Function.comp_def] using
      (hasFDerivAt_apply (𝕜 := ℝ) j (g q)).comp q hg

lemma snocDeriv_nnnorm_le {d : ℕ} {D : Space d →L[ℝ] Space d}
    {E : Space d →L[ℝ] ℝ} {K : NNReal} (hD : ‖D‖₊ ≤ K) (hE : ‖E‖₊ ≤ K) :
    ‖snocDeriv D E‖₊ ≤ K := by
  rw [← NNReal.coe_le_coe] at hD hE ⊢
  push_cast at hD hE ⊢
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ (K : ℝ))
  intro v
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ))
    (norm_nonneg v))]
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simpa [snocDeriv] using
      (E.le_opNorm v).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg v))
  · simpa [snocDeriv] using (norm_le_pi_norm (D v) j).trans
      ((D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg v)))

lemma nnnorm_proj_le_one {d : ℕ} (i : Fin d) :
    ‖(ContinuousLinearMap.proj i : Space d →L[ℝ] ℝ)‖₊ ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa using norm_le_pi_norm v i

/-- The ordinary scalar-graph parametrization in arbitrary dimension. -/
def surfaceParam {d : ℕ} (f : Space d → ℝ) : Space d → Space (d + 1) :=
  snocChart id f

lemma hasFDerivAt_surfaceParam {d : ℕ} {f : Space d → ℝ} {p : Space d}
    (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (surfaceParam f)
      (snocDeriv (ContinuousLinearMap.id ℝ (Space d)) (fderiv ℝ f p)) p := by
  simpa [surfaceParam] using hasFDerivAt_snocChart (hg := hasFDerivAt_id p)
    (hh := hf.hasFDerivAt)

/-- The dominant inverse chart: the selected inverse fills the base and the
new height coordinate `q i` is appended last. -/
def inverseSurfaceParam {d : ℕ} (i : Fin d) (g : Space d → Space d) :
    Space d → Space (d + 1) := snocChart g (fun q => q i)

lemma hasFDerivAt_inverseSurfaceParam {d : ℕ} {i : Fin d} {g : Space d → Space d}
    {D : Space d →L[ℝ] Space d} {q : Space d} (hg : HasFDerivAt g D q) :
    HasFDerivAt (inverseSurfaceParam i g)
      (snocDeriv D (ContinuousLinearMap.proj i)) q := by
  simpa [inverseSurfaceParam] using hasFDerivAt_snocChart hg
    (hasFDerivAt_apply (𝕜 := ℝ) i q)

lemma contDiffAt_heightCoord {d : ℕ} {f : Space d → ℝ} {U : Set (Space d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (i : Fin d) {p : Space d} (hp : p ∈ U) :
    ContDiffAt ℝ 1 (heightCoord f i) p := by
  apply contDiffAt_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simpa [heightCoord] using hf.contDiffAt (hU.mem_nhds hp)
  · simpa [heightCoord, h] using
      (contDiffAt_apply ℝ (fun _ : Fin d => ℝ) j p)

lemma invFunOn_heightCoord_image {d : ℕ} {f : Space d → ℝ} {U : Set (Space d)}
    {i : Fin d} (hF : InjOn (heightCoord f i) U) {p : Space d} (hp : p ∈ U) :
    invFunOn (heightCoord f i) U (heightCoord f i p) = p := by
  apply hF (invFunOn_mem ⟨p, hp, rfl⟩) hp
  exact invFunOn_eq ⟨p, hp, rfl⟩

/-- The selected inverse has the explicit bounded derivative from
`heightCoordEquiv`.  Injectivity is an input; it is not inferred from the
nonvanishing partial derivative. -/
lemma hasFDerivAt_invFunOn_heightCoord {d : ℕ} {f : Space d → ℝ} {U : Set (Space d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (i : Fin d)
    (hF : InjOn (heightCoord f i) U) {p : Space d} (hp : p ∈ U)
    (ha : fderiv ℝ f p (coordDir i) ≠ 0) :
    HasFDerivAt (invFunOn (heightCoord f i) U)
      (((heightCoordEquiv i (fderiv ℝ f p) ha).symm : Space d →L[ℝ] Space d))
      (heightCoord f i p) := by
  have hfd : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hs := (contDiffAt_heightCoord hU hf i hp).hasStrictFDerivAt
    (hasFDerivAt_heightCoord i hfd) one_ne_zero
  have hs' : HasStrictFDerivAt (heightCoord f i)
      ((heightCoordEquiv i (fderiv ℝ f p) ha : Space d ≃L[ℝ] Space d) :
        Space d →L[ℝ] Space d) p := hs
  apply HasStrictFDerivAt.hasFDerivAt
  apply hs'.to_local_left_inverse
  filter_upwards [hU.mem_nhds hp] with q hq
  exact invFunOn_heightCoord_image hF hq

/-- A nonzero selected partial makes the height-coordinate image open. -/
lemma isOpen_image_heightCoord {d : ℕ} {f : Space d → ℝ} {U : Set (Space d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (i : Fin d)
    (ha : ∀ p ∈ U, fderiv ℝ f p (coordDir i) ≠ 0) :
    IsOpen (heightCoord f i '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨p, hp, rfl⟩
  have hfd : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hs := (contDiffAt_heightCoord hU hf i hp).hasStrictFDerivAt
    (hasFDerivAt_heightCoord i hfd) one_ne_zero
  have hs' : HasStrictFDerivAt (heightCoord f i)
      ((heightCoordEquiv i (fderiv ℝ f p) (ha p hp) : Space d ≃L[ℝ] Space d) :
        Space d →L[ℝ] Space d) p := hs
  rw [← hs'.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hU.mem_nhds hp)

/-- The inverse chart covers precisely the scalar graph over the original base. -/
lemma inverseSurfaceParam_image {d : ℕ} {f : Space d → ℝ} {U : Set (Space d)}
    {i : Fin d} (hF : InjOn (heightCoord f i) U) :
    inverseSurfaceParam i (invFunOn (heightCoord f i) U) '' (heightCoord f i '' U) =
      surfaceParam f '' U := by
  ext r
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨p, hp, ?_⟩
    have hg := invFunOn_heightCoord_image hF hp
    change invFunOn (heightCoord f i) U (Function.update p i (f p)) = p at hg
    simp only [inverseSurfaceParam, snocChart, surfaceParam, id_eq,
      heightCoord, Function.update_self]
    rw [hg]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨heightCoord f i p, ⟨p, hp, rfl⟩, ?_⟩
    have hg := invFunOn_heightCoord_image hF hp
    change invFunOn (heightCoord f i) U (Function.update p i (f p)) = p at hg
    simp only [inverseSurfaceParam, snocChart, surfaceParam, id_eq,
      heightCoord, Function.update_self]
    rw [hg]

/-- Exact image form of the scalar graph over a base set. -/
lemma surfaceParam_image_eq_graphOn {d : ℕ} (f : Space d → ℝ) (U : Set (Space d)) :
    surfaceParam f '' U = graphOn f ∩ {r | init r ∈ U} := by
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨by simp [graphOn, surfaceParam, snocChart], by simp [surfaceParam, snocChart, hp]⟩
  · rintro ⟨hr, hrU⟩
    refine ⟨init r, hrU, ?_⟩
    have hgraph : f (init r) = lastCoord r := hr
    simp only [surfaceParam, snocChart, id_eq]
    rw [hgraph]
    exact snocPt_init_lastCoord r

/-- Finite area after a dominant height-coordinate change, in every dimension. -/
theorem H_inverseSurface_ne_top {d : ℕ} {f : Space d → ℝ} {U : Set (Space d)}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) (hf : ContDiffOn ℝ 1 f U)
    (i : Fin d) (hF : InjOn (heightCoord f i) U)
    (hfbbdd : Bornology.IsBounded (f '' U))
    (ha1 : ∀ p ∈ U, 1 ≤ ‖coordPartial f p i‖)
    (hdom : ∀ p ∈ U, ∀ j, ‖coordPartial f p j‖ ≤ 2 * ‖coordPartial f p i‖) :
    H (d + 1) d (surfaceParam f '' U) ≠ ⊤ := by
  have ha : ∀ p ∈ U, fderiv ℝ f p (coordDir i) ≠ 0 := by
    intro p hp hzero
    change coordPartial f p i = 0 at hzero
    have h := ha1 p hp
    rw [hzero, norm_zero] at h
    norm_num at h
  have hVopen : IsOpen (heightCoord f i '' U) :=
    isOpen_image_heightCoord hU hf i ha
  have hVbdd : Bornology.IsBounded (heightCoord f i '' U) := by
    rw [← forall_isBounded_image_eval_iff]
    intro j
    by_cases h : j = i
    · subst j
      convert hfbbdd using 1
      simp [heightCoord, image_image, Function.comp_def]
    · convert hUbdd.image_eval j using 1
      simp [heightCoord, image_image, Function.comp_def, h]
  rw [← inverseSurfaceParam_image hF]
  apply H_image_ne_top_of_bounded_fderivWithin hVopen.measurableSet hVbdd
  · rintro q ⟨p, hp, rfl⟩
    exact (hasFDerivAt_inverseSurfaceParam (i := i)
      (hasFDerivAt_invFunOn_heightCoord hU hf i hF hp (ha p hp))).differentiableAt.differentiableWithinAt
  · rintro q ⟨p, hp, rfl⟩
    have hd := hasFDerivAt_inverseSurfaceParam (i := i)
      (hasFDerivAt_invFunOn_heightCoord hU hf i hF hp (ha p hp))
    rw [hd.differentiableAt.fderivWithin (hVopen.uniqueDiffWithinAt ⟨p, hp, rfl⟩), hd.fderiv]
    apply snocDeriv_nnnorm_le (K := 1 + 2 * (d : NNReal))
    · exact heightCoordEquiv_symm_nnnorm_le i (fderiv ℝ f p) (ha p hp)
        (ha1 p hp) (hdom p hp)
    · exact (nnnorm_proj_le_one i).trans (show (1 : NNReal) ≤ 1 + 2 * (d : NNReal) from
        le_add_of_nonneg_right (by positivity))

/-- The small-partial region has finite graph area; no injectivity is needed. -/
theorem H_surfaceParam_smallRegion_ne_top {d : ℕ} {f : Space d → ℝ}
    {B : Set (Space d)} (hB : IsOpen B) (hBbdd : Bornology.IsBounded B)
    (hf : ContDiffOn ℝ 1 f B) :
    H (d + 1) d (surfaceParam f '' smallRegion f B) ≠ ⊤ := by
  have hopen := isOpen_smallRegion hB hf
  have hsub : smallRegion f B ⊆ B := inter_subset_left
  have hK1 : (1 : NNReal) ≤ 1 + 2 * (d : NNReal) :=
    le_add_of_nonneg_right (by positivity)
  apply H_image_ne_top_of_bounded_fderivWithin hopen.measurableSet (hBbdd.subset hsub)
  · intro p hp
    have hfd : DifferentiableAt ℝ f p :=
      ((hf.mono hsub).contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    exact (hasFDerivAt_surfaceParam hfd).differentiableAt.differentiableWithinAt
  · intro p hp
    have hfd : DifferentiableAt ℝ f p :=
      ((hf.mono hsub).contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hd := hasFDerivAt_surfaceParam hfd
    rw [hd.differentiableAt.fderivWithin (hopen.uniqueDiffWithinAt hp), hd.fderiv]
    apply snocDeriv_nnnorm_le (K := 1 + 2 * (d : NNReal))
    · rw [← NNReal.coe_le_coe]
      push_cast
      exact ContinuousLinearMap.norm_id_le.trans (by exact_mod_cast hK1)
    · rw [← NNReal.coe_le_coe]
      push_cast
      exact (norm_fderiv_le_two_mul_dim_of_mem_small hp).trans (by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith)

/-- Finite `H^d` of a bounded `C¹` scalar graph over a bounded open subset of
`Space d`, assuming injectivity only on each large-partial locus. -/
theorem H_surfaceParam_ne_top_of_large_injective {d : ℕ} [NeZero d]
    {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hinj : ∀ i : Fin d, InjOn (heightCoord f i)
      (B ∩ {p | 1 < ‖coordPartial f p i‖})) :
    H (d + 1) d (surfaceParam f '' B) ≠ ⊤ := by
  have hsmall := H_surfaceParam_smallRegion_ne_top hB hBbdd hf
  have hdom (i : Fin d) :
      H (d + 1) d (surfaceParam f '' dominantRegion f B i) ≠ ⊤ := by
    have hsub : dominantRegion f B i ⊆ B := fun p hp => hp.1.1
    apply H_inverseSurface_ne_top (isOpen_dominantRegion hB hf i)
      (hBbdd.subset hsub) (hf.mono hsub) i
    · intro p hp q hq heq
      exact hinj i ⟨hp.1.1, hp.1.2⟩ ⟨hq.1.1, hq.1.2⟩ heq
    · exact hfbbdd.subset (image_mono (fun p hp => hp.1.1))
    · exact fun p hp => hp.1.2.le
    · exact fun p hp j => (hp.2 j).le
  have hdomfin : H (d + 1) d (⋃ i, surfaceParam f '' dominantRegion f B i) ≠ ⊤ := by
    have hfin := measure_biUnion_ne_top
      (s := (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)))
      (f := fun i => surfaceParam f '' dominantRegion f B i)
      (by exact (Finset.univ : Finset (Fin d)).finite_toSet) (fun i hi => hdom i)
    simpa using hfin
  have hcover : surfaceParam f '' B = surfaceParam f '' smallRegion f B ∪
      ⋃ i, surfaceParam f '' dominantRegion f B i := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases mem_small_or_dominant f hp with hs | ⟨i, hi⟩
      · exact Or.inl ⟨p, hs, rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨i, p, hi, rfl⟩)
    · rintro (⟨p, hp, rfl⟩ | hr)
      · exact ⟨p, hp.1, rfl⟩
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp hr
        exact ⟨p, hp.1.1, rfl⟩
  rw [hcover]
  exact measure_union_ne_top hsmall hdomfin

#print axioms CountingOMinimal.MCellGeneral.exists_dominant_of_not_small
#print axioms CountingOMinimal.MCellGeneral.mem_small_or_dominant
#print axioms CountingOMinimal.MCellGeneral.subset_small_union_dominant
#print axioms CountingOMinimal.MCellGeneral.isOpen_smallRegion
#print axioms CountingOMinimal.MCellGeneral.isOpen_dominantRegion
#print axioms CountingOMinimal.MCellGeneral.norm_fderiv_le_two_mul_dim_of_mem_small
#print axioms CountingOMinimal.MCellGeneral.hasFDerivAt_heightCoord
#print axioms CountingOMinimal.MCellGeneral.heightCoordEquiv_symm_apply
/-- Graph-on form of `H_surfaceParam_ne_top_of_large_injective`. -/
theorem H_graphOn_ne_top_of_large_injective {d : ℕ} [NeZero d]
    {f : Space d → ℝ} {B : Set (Space d)} :
    ∀ (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hinj : ∀ i : Fin d, InjOn (heightCoord f i)
      (B ∩ {p | 1 < ‖coordPartial f p i‖})),
    H (d + 1) d (graphOn f ∩ {r | init r ∈ B}) ≠ ⊤ := by
  intro hB hBbdd hf hfbbdd hinj
  rw [← surfaceParam_image_eq_graphOn]
  exact H_surfaceParam_ne_top_of_large_injective hB hBbdd hf hfbbdd hinj

/-- Derivative of the coordinate line through `p` in direction `i`. -/
lemma hasDerivAt_updateLine {d : ℕ} (p : Space d) (i : Fin d) :
    HasDerivAt (fun t => Function.update p i t) (coordDir i) (p i) := by
  have h := ((ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i).hasDerivAt
    (x := p i)).const_add (Function.update p i 0)
  convert h using 1
  · funext t j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  · simp [coordDir, ContinuousLinearMap.single_apply]

/-- The coordinate partial is the derivative along the corresponding coordinate line. -/
lemma hasDerivAt_update_coord {d : ℕ} {f : Space d → ℝ} {p : Space d}
    (i : Fin d) (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (Function.update p i t)) (coordPartial f p i) (p i) := by
  have hfp : DifferentiableAt ℝ f (Function.update p i (p i)) := by
    simpa only [Function.update_eq_self] using hf
  simpa only [Function.comp_def, Function.update_eq_self, coordPartial] using
    hfp.hasFDerivAt.comp_hasDerivAt (p i) (hasDerivAt_updateLine p i)

/-- Monotonicity along every line parallel to coordinate `i`, restricted to the base. -/
def CoordinateMonoOn {d : ℕ} (f : Space d → ℝ) (B : Set (Space d)) (i : Fin d) : Prop :=
  ∀ p, MonotoneOn (fun t => f (Function.update p i t))
    {t | Function.update p i t ∈ B}

lemma isOpen_updateSlice {d : ℕ} {B : Set (Space d)} (hB : IsOpen B)
    (p : Space d) (i : Fin d) : IsOpen {t | Function.update p i t ∈ B} :=
  hB.preimage (continuous_const.update i continuous_id)

/-- Coordinate-slice monotonicity on an open base gives injectivity of the
height-coordinate map wherever that partial has norm greater than one. -/
lemma injOn_heightCoord_large_of_coordinateMonoOpen {d : ℕ} {f : Space d → ℝ}
    {B : Set (Space d)} (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (i : Fin d)
    (hmono : CoordinateMonoOn f B i) :
    InjOn (heightCoord f i) (B ∩ {p | 1 < ‖coordPartial f p i‖}) := by
  rintro p ⟨hpB, hpi⟩ q⟨hqB, hqi⟩ heq
  change 1 < ‖coordPartial f p i‖ at hpi
  change 1 < ‖coordPartial f q i‖ at hqi
  have hfd (r : Space d) (hr : r ∈ B) : DifferentiableAt ℝ f r :=
    (hf.contDiffAt (hB.mem_nhds hr)).differentiableAt one_ne_zero
  have hff : f p = f q := by
    have h := congrArg (fun r : Space d => r i) heq
    simpa [heightCoord] using h
  have hoff (j : Fin d) (hji : j ≠ i) : p j = q j := by
    have h := congrArg (fun r : Space d => r j) heq
    simpa [heightCoord, hji] using h
  have hupdate : Function.update p i (q i) = q := by
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simpa [hji] using hoff j hji
  have hupdate' : Function.update q i (p i) = p := by
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simpa [hji] using (hoff j hji).symm
  have hii : p i = q i := by
    rcases lt_trichotomy (p i) (q i) with hlt | heq | hgt
    · exfalso
      have ha : p i ∈ {t | Function.update p i t ∈ B} := by simpa using hpB
      have hb : q i ∈ {t | Function.update p i t ∈ B} := by simpa [hupdate] using hqB
      have hend : f (Function.update p i (p i)) = f (Function.update p i (q i)) := by
        rw [Function.update_eq_self, hupdate]
        exact hff
      have hz := FinitenessTwo.eq_zero_of_monotoneOn_eq_of_lt_of_isOpen
        (isOpen_updateSlice hB p i) (hmono p) ha hb hlt hend
        (hasDerivAt_update_coord i (hfd p hpB))
      rw [hz, norm_zero] at hpi
      norm_num at hpi
    · exact heq
    · exfalso
      have ha : q i ∈ {t | Function.update q i t ∈ B} := by simpa using hqB
      have hb : p i ∈ {t | Function.update q i t ∈ B} := by simpa [hupdate'] using hpB
      have hend : f (Function.update q i (q i)) = f (Function.update q i (p i)) := by
        rw [Function.update_eq_self, hupdate']
        exact hff.symm
      have hz := FinitenessTwo.eq_zero_of_monotoneOn_eq_of_lt_of_isOpen
        (isOpen_updateSlice hB q i) (hmono q) ha hb hgt hend
        (hasDerivAt_update_coord i (hfd q hqB))
      rw [hz, norm_zero] at hqi
      norm_num at hqi
  rw [← hupdate, ← hii, Function.update_eq_self]

/-- Finite `H^d` for every bounded `C¹` separately monotone scalar graph on a
bounded open base, in every positive dimension. -/
theorem H_graphOn_ne_top_of_coordinateMonoOpen {d : ℕ} [NeZero d]
    {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hmono : ∀ i, CoordinateMonoOn f B i) :
    H (d + 1) d (graphOn f ∩ {r | init r ∈ B}) ≠ ⊤ := by
  apply H_graphOn_ne_top_of_large_injective hB hBbdd hf hfbbdd
  exact fun i => injOn_heightCoord_large_of_coordinateMonoOpen hB hf i (hmono i)

/-- Order-connectedness of every slice parallel to coordinate `i`. -/
def OrdConnectedUpdate {d : ℕ} (B : Set (Space d)) (i : Fin d) : Prop :=
  ∀ p, OrdConnected {t | Function.update p i t ∈ B}

/-- Decreasing rather than increasing coordinate slices. -/
def CoordinateAntiOn {d : ℕ} (f : Space d → ℝ) (B : Set (Space d)) (i : Fin d) : Prop :=
  ∀ p, AntitoneOn (fun t => f (Function.update p i t))
    {t | Function.update p i t ∈ B}

/-- Derivative of a coordinate line at an arbitrary parameter. -/
lemma hasDerivAt_updateLine_at {d : ℕ} (p : Space d) (i : Fin d) (y : ℝ) :
    HasDerivAt (fun t => Function.update p i t) (coordDir i) y := by
  have h := ((ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i).hasDerivAt
    (x := y)).const_add (Function.update p i 0)
  convert h using 1
  · funext t j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  · simp [coordDir, ContinuousLinearMap.single_apply]

/-- The coordinate partial along a line, at an arbitrary parameter. -/
lemma hasDerivAt_update_coord_at {d : ℕ} {f : Space d → ℝ} (p : Space d)
    (i : Fin d) (y : ℝ) (hf : DifferentiableAt ℝ f (Function.update p i y)) :
    HasDerivAt (fun t => f (Function.update p i t))
      (coordPartial f (Function.update p i y) i) y := by
  simpa only [Function.comp_def, coordPartial] using
    hf.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_updateLine_at p i y)

/-- Non-negative derivative on order-connected coordinate slices gives monotonicity. -/
lemma coordinateMonoOn_of_deriv_nonneg {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (i : Fin d)
    (hconn : OrdConnectedUpdate B i)
    (hsign : ∀ p ∈ B, 0 ≤ coordPartial f p i) : CoordinateMonoOn f B i := by
  intro p
  apply monotoneOn_of_deriv_nonneg (hconn p).convex
  · intro y hy
    exact (hasDerivAt_update_coord_at p i y
      ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt one_ne_zero)).continuousAt.continuousWithinAt
  · rw [(isOpen_updateSlice hB p i).interior_eq]
    intro y hy
    exact (hasDerivAt_update_coord_at p i y
      ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt one_ne_zero)).differentiableAt.differentiableWithinAt
  · rw [(isOpen_updateSlice hB p i).interior_eq]
    intro y hy
    rw [(hasDerivAt_update_coord_at p i y
      ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt one_ne_zero)).deriv]
    exact hsign _ hy

/-- Non-positive derivative on order-connected coordinate slices gives antitonicity. -/
lemma coordinateAntiOn_of_deriv_nonpos {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (i : Fin d)
    (hconn : OrdConnectedUpdate B i)
    (hsign : ∀ p ∈ B, coordPartial f p i ≤ 0) : CoordinateAntiOn f B i := by
  intro p
  apply antitoneOn_of_deriv_nonpos (hconn p).convex
  · intro y hy
    exact (hasDerivAt_update_coord_at p i y
      ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt one_ne_zero)).continuousAt.continuousWithinAt
  · rw [(isOpen_updateSlice hB p i).interior_eq]
    intro y hy
    exact (hasDerivAt_update_coord_at p i y
      ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt one_ne_zero)).differentiableAt.differentiableWithinAt
  · rw [(isOpen_updateSlice hB p i).interior_eq]
    intro y hy
    rw [(hasDerivAt_update_coord_at p i y
      ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt one_ne_zero)).deriv]
    exact hsign _ hy

lemma injOn_heightCoord_neg {d : ℕ} {f : Space d → ℝ} {U : Set (Space d)} {i : Fin d}
    (h : InjOn (heightCoord (-f) i) U) : InjOn (heightCoord f i) U := by
  intro p hp q hq heq
  apply h hp hq
  funext j
  by_cases hji : j = i
  · subst j
    have hh := congrArg (fun r : Space d => r i) heq
    simpa [heightCoord] using congrArg Neg.neg hh
  · have hh := congrArg (fun r : Space d => r j) heq
    simpa [heightCoord, hji] using hh

lemma injOn_heightCoord_large_of_coordinateAntiOpen {d : ℕ} {f : Space d → ℝ}
    {B : Set (Space d)} (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (i : Fin d)
    (hanti : CoordinateAntiOn f B i) :
    InjOn (heightCoord f i) (B ∩ {p | 1 < ‖coordPartial f p i‖}) := by
  apply injOn_heightCoord_neg
  have hmono : CoordinateMonoOn (-f) B i := fun p => (hanti p).neg
  simpa only [coordPartial, fderiv_neg, ContinuousLinearMap.neg_apply, norm_neg] using
    injOn_heightCoord_large_of_coordinateMonoOpen (f := -f) hB hf.neg i hmono

/-- One non-strict derivative sign determines whichever of the two injectivity
arguments applies. -/
lemma injOn_heightCoord_large_of_oneSign {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (i : Fin d)
    (hconn : OrdConnectedUpdate B i)
    (hsign : PlanarGraphAssembly.OneSignOn (coordPartial f · i) B) :
    InjOn (heightCoord f i) (B ∩ {p | 1 < ‖coordPartial f p i‖}) := by
  rcases hsign with hpos | hneg
  · exact injOn_heightCoord_large_of_coordinateMonoOpen hB hf i
      (coordinateMonoOn_of_deriv_nonneg hB hf i hconn hpos)
  · exact injOn_heightCoord_large_of_coordinateAntiOpen hB hf i
      (coordinateAntiOn_of_deriv_nonpos hB hf i hconn hneg)

/-- Full-index cells have order-connected sections in their final coordinate. -/
lemma ordConnectedLastUpdate_of_isCell {S : OMinStructure} {n : ℕ}
    {B : Set (Space (n + 1))} (hC : IsCell S (n + 1) B (n + 1)) :
    OrdConnectedUpdate B (Fin.last n) := by
  intro p
  cases hC with
  | interval a b hab =>
      constructor
      intro x hx y hy z hz
      simp only [mem_ofPred_eq] at hx hy ⊢
      simp only [Function.update_apply, Fin.lastCases_last, ↓reduceIte] at hx hy ⊢
      refine ⟨lt_of_lt_of_le hx.1 ?_, lt_of_le_of_lt ?_ hy.2⟩
      · exact_mod_cast hz.1
      · exact_mod_cast hz.2
  | graph hX hf hdef =>
      have hle := hX.index_le
      omega
  | ivl hX hf hg hfd hgd hfg =>
      have hlast (t : ℝ) : lastCoord (Function.update p (Fin.last n) t) = t := by
        simp [lastCoord]
      have hinit (t : ℝ) : init (Function.update p (Fin.last n) t) = init p := by
        funext j
        have hne : (Fin.castSucc j : Fin (n + 1)) ≠ Fin.last n :=
          (Fin.castSucc_lt_last j).ne
        simp [init, hne]
      constructor
      intro a ha b hb z hz
      simp only [mem_ofPred_eq, hinit, hlast] at ha hb ⊢
      refine ⟨ha.1, ?_, ?_⟩
      · apply lt_of_lt_of_le ha.2.1
        exact_mod_cast hz.1
      · apply lt_of_le_of_lt _ hb.2.2
        exact_mod_cast hz.2

/-- Coordinate of the totalized derivative in the notation used by this file. -/
lemma fderivCoord_eq_coordPartial {d : ℕ} (f : Space d → ℝ) (p : Space d) (i : Fin d) :
    DefinableFDeriv.fderivCoord f p i = coordPartial f p i := by
  simp only [DefinableFDeriv.fderivCoord, DefinableFDeriv.clmCoords, coordPartial]
  congr 1
  funext j
  simp [Pi.basisFun_apply, Pi.single_apply, coordDir]

#print axioms CountingOMinimal.MCellGeneral.ordConnectedLastUpdate_of_isCell
#print axioms CountingOMinimal.MCellGeneral.injOn_heightCoord_large_of_oneSign
#print axioms CountingOMinimal.MCellGeneral.injOn_heightCoord_large_of_coordinateMonoOpen
#print axioms CountingOMinimal.MCellGeneral.H_graphOn_ne_top_of_coordinateMonoOpen
#print axioms CountingOMinimal.MCellGeneral.H_inverseSurface_ne_top
#print axioms CountingOMinimal.MCellGeneral.H_surfaceParam_smallRegion_ne_top
#print axioms CountingOMinimal.MCellGeneral.H_surfaceParam_ne_top_of_large_injective
#print axioms CountingOMinimal.MCellGeneral.H_graphOn_ne_top_of_large_injective
#print axioms CountingOMinimal.MCellGeneral.heightCoordEquiv_symm_nnnorm_le

end
end CountingOMinimal.MCellGeneral


namespace CountingOMinimal.MCellGeneral

open MeasureTheory Set Function Bornology
open PlanarGraphAssembly
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

/-- Finite area of a dominant patch from one derivative sign and order-connected
coordinate slices. -/
lemma H_surfaceParam_dominant_ne_top_of_oneSign {d : ℕ} {f : Space d → ℝ}
    {B : Set (Space d)} (hB : IsOpen B) (hBbdd : Bornology.IsBounded B)
    (hf : ContDiffOn ℝ 1 f B) (hfbbdd : Bornology.IsBounded (f '' B))
    (i : Fin d) (hconn : OrdConnectedUpdate B i)
    (hsign : OneSignOn (coordPartial f · i) B) :
    H (d + 1) d (surfaceParam f '' dominantRegion f B i) ≠ ⊤ := by
  apply H_inverseSurface_ne_top (isOpen_dominantRegion hB hf i)
    (hBbdd.subset (fun p hp => hp.1.1)) (hf.mono (fun p hp => hp.1.1)) i
  · intro p hp q hq heq
    exact injOn_heightCoord_large_of_oneSign hB hf i hconn hsign
      ⟨hp.1.1, hp.1.2⟩ ⟨hq.1.1, hq.1.2⟩ heq
  · exact hfbbdd.subset (image_mono (fun p hp => hp.1.1))
  · exact fun p hp => hp.1.2.le
  · exact fun p hp j => (hp.2 j).le

/-- The last-coordinate dominant patch of an arbitrary bounded definable scalar
graph has finite measure.  The original defining function need not be
continuous or differentiable: sign-adapted C¹ refinement supplies those
properties separately on each full-index cell. -/
lemma H_surfaceParam_dominantLast_ne_top_of_definable_isBounded
    (S : OMinStructure) {n : ℕ} {B : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (hBdef : S.Definable (n + 1) B) (hgr : S.Definable (n + 2) (PlanarGraphAssembly.graphOver B f))
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver B f)) :
    H (n + 2) (n + 1)
      (surfaceParam f '' dominantRegion f B (Fin.last n)) ≠ ⊤ := by
  classical
  have hreal : DRealOn S (n + 1) B f := by
    have hset : {p : Space (n + 2) | init p ∈ B ∧ f (init p) = lastCoord p} =
        PlanarGraphAssembly.graphOver B f := by
      ext p
      simp only [graphOver, mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
    rw [DRealOn, hset]
    exact hgr
  let f₀ : Space (n + 1) → ℝ := extendReal B f
  have hf₀def : S.Definable (n + 2) (graphOn f₀) := definable_graphOn_extendReal hBdef hreal
  let dl₀ : Space (n + 1) → ℝ := fun p => DefinableFDeriv.fderivCoord f₀ p (Fin.last n)
  have hdl₀def : S.Definable (n + 2) (graphOn dl₀) :=
    DefinableFDeriv.definable_fderivCoord_apply_graph S hf₀def (Fin.last n)
  have hposdef : S.Definable (n + 1) {p | 0 < dl₀ p} := definable_zero_lt_of_graphOn hdl₀def
  have hnegdef : S.Definable (n + 1) {p | dl₀ p < 0} := definable_lt_zero_of_graphOn hdl₀def
  obtain ⟨D, ⟨hDcell, -, hDcover, hBpart⟩, hsignParts, hDc1⟩ :=
    (BandStep.c1RefinedBase_pos_all_proved S (n + 1) (by omega))
      ({ {p | 0 < dl₀ p}, {p | dl₀ p < 0} } : Finset (Set (Space (n + 1)))) {f₀} B
      (by
        intro A hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · exact hposdef
        · exact hnegdef)
      (by simpa using hf₀def) hBdef
  let E : Finset (Set (Space (n + 1))) := D.filter (fun C => decide (C ⊆ B))
  have hBbdd : Bornology.IsBounded B := isBounded_base_of_isBounded_graphOver hbdd
  have hfbbdd : Bornology.IsBounded (f '' B) := isBounded_image_of_isBounded_graphOver hbdd
  have hcover : surfaceParam f '' dominantRegion f B (Fin.last n) ⊆
      ⋃ C ∈ (E : Set (Set (Space (n + 1)))),
        surfaceParam f '' dominantRegion f C (Fin.last n) := by
    rintro q ⟨p, hp, rfl⟩
    obtain ⟨C, hCD, hpC⟩ := hDcover p
    have hCB : C ⊆ B := by
      rcases hBpart C hCD with hCB | hdisj
      · exact hCB
      · exact absurd (Set.disjoint_left.mp hdisj hpC hp.1.1) not_false
    have hCE : C ∈ E := Finset.mem_filter.mpr ⟨hCD, decide_eq_true hCB⟩
    simp only [mem_iUnion]
    exact ⟨C, hCE, p, ⟨⟨hpC, hp.1.2⟩, hp.2⟩, rfl⟩
  have hfin : H (n + 2) (n + 1) (⋃ C ∈ (E : Set (Set (Space (n + 1)))),
      surfaceParam f '' dominantRegion f C (Fin.last n)) ≠ ⊤ := by
    apply measure_biUnion_ne_top E.finite_toSet
    intro C hCE
    have hdata := Finset.mem_filter.mp hCE
    have hCD : C ∈ D := hdata.1
    have hCB : C ⊆ B := of_decide_eq_true hdata.2
    obtain ⟨e, hC⟩ := hDcell C hCD
    have hfC : ContDiffOn ℝ 1 f C :=
      (hDc1 C hCD f₀ (Finset.mem_singleton_self f₀)).congr (fun x hx =>
        (extendReal_of_mem (hCB hx)).symm)
    have hCgr : S.Definable (n + 2) (PlanarGraphAssembly.graphOver C f) :=
      definable_graphOver_of_subset (IsCell.definable S hC) hCB hgr
    by_cases he : e = n + 1
    · subst e
      have hCopen : IsOpen C := IsCell.isOpen_of_index_eq hC rfl
      have heq (p : Space (n + 1)) (hp : p ∈ C) : f =ᶠ[𝓝 p] f₀ := by
        filter_upwards [hCopen.mem_nhds hp] with q hq
        exact (extendReal_of_mem (hCB hq)).symm
      have hsign₀ : OneSignOn dl₀ C :=
        oneSignOn_of_partitions hCD
          (hsignParts {p | 0 < dl₀ p} (by simp))
          (hsignParts {p | dl₀ p < 0} (by simp))
      have hsign : OneSignOn (coordPartial f · (Fin.last n)) C := by
        rcases hsign₀ with hpos | hneg
        · left
          intro p hp
          change 0 ≤ fderiv ℝ f p (coordDir (Fin.last n))
          rw [(heq p hp).fderiv_eq]
          change 0 ≤ coordPartial f₀ p (Fin.last n)
          rw [← fderivCoord_eq_coordPartial]
          exact hpos p hp
        · right
          intro p hp
          change fderiv ℝ f p (coordDir (Fin.last n)) ≤ 0
          rw [(heq p hp).fderiv_eq]
          change coordPartial f₀ p (Fin.last n) ≤ 0
          rw [← fderivCoord_eq_coordPartial]
          exact hneg p hp
      exact H_surfaceParam_dominant_ne_top_of_oneSign hCopen (hBbdd.subset hCB) hfC
        (hfbbdd.subset (image_mono hCB)) (Fin.last n)
        (ordConnectedLastUpdate_of_isCell hC) hsign
    · have he' : e < n + 1 := by
        have hle := hC.index_le
        omega
      have hgraph : IsCell S (n + 2) (PlanarGraphAssembly.graphOver C f) e := IsCell.graph hC hfC.continuousOn hCgr
      have hzero : H (n + 2) (n + 1) (PlanarGraphAssembly.graphOver C f) = 0 :=
        (isJRectifiableModuloNull_cell S (d := e)
          (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hgraph).higher_measure_eq_zero he'
      have hnull : H (n + 2) (n + 1)
          (surfaceParam f '' dominantRegion f C (Fin.last n)) = 0 := by
        apply measure_mono_null _ hzero
        rintro q ⟨p, hp, rfl⟩
        exact ⟨by simpa [surfaceParam, snocChart] using hp.1.1, by simp [surfaceParam, snocChart]⟩
      rw [hnull]
      simp
  exact ne_top_of_le_ne_top hfin (measure_mono hcover)

#print axioms CountingOMinimal.MCellGeneral.H_surfaceParam_dominant_ne_top_of_oneSign
#print axioms CountingOMinimal.MCellGeneral.H_surfaceParam_dominantLast_ne_top_of_definable_isBounded

end
end CountingOMinimal.MCellGeneral


namespace CountingOMinimal.MCellGeneral

open MeasureTheory Set Function Bornology
open PlanarGraphAssembly
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

/-- Extend a permutation of the base coordinates by the identity on height. -/
def snocPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSumFinEquiv.symm.trans
    ((σ.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv)

@[simp] lemma snocPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    snocPerm σ (Fin.castSucc j) = Fin.castSucc (σ j) := by
  simp [snocPerm, Fin.castSucc, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_apply_left]

@[simp] lemma snocPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    snocPerm σ (Fin.last n) = Fin.last n := by
  simp only [snocPerm, Equiv.trans_apply, finSumFinEquiv_symm_last,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, id_eq]
  rw [finSumFinEquiv_apply_right]
  apply Fin.ext
  simp [Fin.last]

lemma snocPerm_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (snocPerm σ).symm = snocPerm σ.symm := by
  apply Equiv.ext
  intro j
  apply (snocPerm σ).injective
  rw [(snocPerm σ).apply_symm_apply]
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

lemma permCLE_apply_general {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Space n) (j : Fin n) :
    permCLE σ p j = p (σ.symm j) := by
  simp [PlanarGraphAssembly.permCLE, ContinuousLinearEquiv.piCongrLeft,
    Equiv.piCongrLeft_apply, Equiv.piCongrLeft']

lemma permIso_apply_general {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Space n) (j : Fin n) :
    permIso σ p j = p (σ.symm j) := by
  rw [permIso_apply_eq_permCLE]
  exact permCLE_apply_general σ p j

lemma permCLE_coordDir {d : ℕ} (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    permCLE σ (coordDir i) = coordDir (σ i) := by
  funext j
  simp only [permCLE_apply_general, coordDir]
  simp [Pi.single_apply, Equiv.symm_apply_eq]

lemma permCLE_swap_invol {n : ℕ} (i : Fin (n + 1)) (p : Space (n + 1)) :
    permCLE (Equiv.swap (Fin.last n) i) (permCLE (Equiv.swap (Fin.last n) i) p) = p := by
  funext j
  simp [permCLE_apply_general, Equiv.symm_swap, Equiv.swap_apply_self]

lemma permIso_swap_invol {n : ℕ} (i : Fin (n + 1)) (p : Space (n + 1)) :
    permIso (Equiv.swap (Fin.last n) i) (permIso (Equiv.swap (Fin.last n) i) p) = p := by
  rw [permIso_apply_eq_permCLE, permIso_apply_eq_permCLE]
  exact permCLE_swap_invol i p

/-- Chain rule for every coordinate partial after a coordinate permutation. -/
lemma coordPartial_comp_permCLE {d : ℕ} (f : Space d → ℝ)
    (σ : Equiv.Perm (Fin d)) (q : Space d) (j : Fin d) :
    coordPartial (f ∘ permCLE σ) q j = coordPartial f (permCLE σ q) (σ j) := by
  have hderiv : fderiv ℝ (f ∘ permCLE σ) q =
      (fderiv ℝ f (permCLE σ q)).comp (permCLE σ : Space d →L[ℝ] Space d) :=
    (permCLE σ).comp_right_fderiv
  rw [coordPartial, hderiv]
  change fderiv ℝ f (permCLE σ q) (permCLE σ (coordDir j)) = _
  rw [permCLE_coordDir]
  rfl

#print axioms CountingOMinimal.MCellGeneral.snocPerm_castSucc
#print axioms CountingOMinimal.MCellGeneral.snocPerm_last
#print axioms CountingOMinimal.MCellGeneral.permCLE_coordDir
#print axioms CountingOMinimal.MCellGeneral.coordPartial_comp_permCLE

end
end CountingOMinimal.MCellGeneral


namespace CountingOMinimal.MCellGeneral

open MeasureTheory Set Function Bornology
open PlanarGraphAssembly
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

/-- A coordinate permutation transports a dominant region to the image
 coordinate supplied by the permutation. -/
lemma permIso_mem_dominant_perm {n : ℕ} (f : Space (n + 1) → ℝ)
    (B : Set (Space (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) {p : Space (n + 1)} (hp : p ∈ dominantRegion f B i)
    (hpoint : ∀ x, permCLE σ (permCLE σ x) = x)
    (hidx : ∀ j, σ (σ j) = j) :
    permIso σ p ∈ dominantRegion (f ∘ permCLE σ) (permIso σ '' B) (σ i) := by
  rcases hp with ⟨⟨hpB, hlarge⟩, hdom⟩
  refine ⟨⟨⟨p, hpB, rfl⟩, ?_⟩, ?_⟩
  · change 1 < ‖coordPartial (f ∘ permCLE σ) (permCLE σ p) (σ i)‖
    rw [coordPartial_comp_permCLE, hpoint, hidx]
    exact hlarge
  · intro j
    have hj : coordPartial (f ∘ permCLE σ) (permCLE σ p) j = coordPartial f p (σ j) := by
      rw [coordPartial_comp_permCLE, hpoint]
    have hi : coordPartial (f ∘ permCLE σ) (permCLE σ p) (σ i) = coordPartial f p i := by
      rw [coordPartial_comp_permCLE, hpoint, hidx]
    change ‖coordPartial (f ∘ permCLE σ) (permCLE σ p) j‖ <
      2 * ‖coordPartial (f ∘ permCLE σ) (permCLE σ p) (σ i)‖
    rw [hj, hi]
    exact hdom (σ j)

lemma dominantLast_swap_image {n : ℕ} (f : Space (n + 1) → ℝ)
    (B : Set (Space (n + 1))) (i : Fin (n + 1)) :
    dominantRegion (f ∘ permCLE (Equiv.swap (Fin.last n) i))
      (permIso (Equiv.swap (Fin.last n) i) '' B) (Fin.last n) =
      permIso (Equiv.swap (Fin.last n) i) '' dominantRegion f B i := by
  let σ := Equiv.swap (Fin.last n) i
  have hcomp : (f ∘ permCLE σ) ∘ permCLE σ = f := by
    funext p
    change f (permCLE σ (permCLE σ p)) = f p
    dsimp [σ]
    rw [permCLE_swap_invol]
  have hbase : permIso σ '' (permIso σ '' B) = B := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rw [permIso_swap_invol]
      exact hz
    · intro hx
      exact ⟨permIso σ x, ⟨x, hx, rfl⟩, permIso_swap_invol i x⟩
  ext q
  constructor
  · intro hq
    let p := permIso σ q
    have hpq : permIso σ p = q := permIso_swap_invol i q
    have hmem : p ∈ dominantRegion f B i := by
      have h := permIso_mem_dominant_perm (f ∘ permCLE σ) (permIso σ '' B) σ
        (Fin.last n) hq (permCLE_swap_invol i) (fun j => Equiv.swap_apply_self _ _ j)
      have hσ : σ (Fin.last n) = i := Equiv.swap_apply_left _ _
      rw [hσ, hcomp, hbase] at h
      exact h
    exact ⟨p, hmem, hpq⟩
  · rintro ⟨p, hp, rfl⟩
    have h := permIso_mem_dominant_perm f B σ i hp (permCLE_swap_invol i)
      (fun j => Equiv.swap_apply_self _ _ j)
    have hσ : σ i = Fin.last n := Equiv.swap_apply_right _ _
    rw [hσ] at h
    exact h

lemma surfaceParam_swap_apply {n : ℕ} (f : Space (n + 1) → ℝ)
    (i : Fin (n + 1)) (p : Space (n + 1)) :
    surfaceParam (f ∘ permCLE (Equiv.swap (Fin.last n) i))
      (permIso (Equiv.swap (Fin.last n) i) p) =
      permIso (snocPerm (Equiv.swap (Fin.last n) i)) (surfaceParam f p) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [permIso_apply_general, snocPerm_symm, surfaceParam, snocChart,
      Function.comp_def, permIso_apply_eq_permCLE, permCLE_swap_invol]
  · simp [permIso_apply_general, snocPerm_symm, surfaceParam, snocChart]

lemma surfaceParam_swap_image {n : ℕ} (f : Space (n + 1) → ℝ)
    (i : Fin (n + 1)) (A : Set (Space (n + 1))) :
    surfaceParam (f ∘ permCLE (Equiv.swap (Fin.last n) i)) ''
        (permIso (Equiv.swap (Fin.last n) i) '' A) =
      permIso (snocPerm (Equiv.swap (Fin.last n) i)) '' surfaceParam f '' A := by
  ext r
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨surfaceParam f p, ⟨p, hp, rfl⟩, (surfaceParam_swap_apply f i p).symm⟩
  · rintro ⟨r, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨permIso (Equiv.swap (Fin.last n) i) p, ⟨p, hp, rfl⟩,
      surfaceParam_swap_apply f i p⟩

lemma surfaceParam_image_eq_graphOver_general {n : ℕ} (B : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) :
    surfaceParam f '' B = PlanarGraphAssembly.graphOver B f := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨by simpa [surfaceParam, snocChart] using hp, by simp [surfaceParam, snocChart]⟩
  · rintro ⟨hinit, hlast⟩
    refine ⟨init q, hinit, ?_⟩
    simp only [surfaceParam, snocChart, id_eq]
    rw [← hlast]
    exact snocPt_init_lastCoord q

lemma graphOver_swap_image {n : ℕ} (f : Space (n + 1) → ℝ)
    (B : Set (Space (n + 1))) (i : Fin (n + 1)) :
    PlanarGraphAssembly.graphOver (permIso (Equiv.swap (Fin.last n) i) '' B)
        (f ∘ permCLE (Equiv.swap (Fin.last n) i)) =
      permIso (snocPerm (Equiv.swap (Fin.last n) i)) ''
        PlanarGraphAssembly.graphOver B f := by
  rw [← surfaceParam_image_eq_graphOver_general, ← surfaceParam_image_eq_graphOver_general,
    surfaceParam_swap_image]

/-- Every dominant coordinate patch of a bounded definable scalar graph has
 finite measure; the non-last cases are transported by coordinate swaps. -/
lemma H_surfaceParam_dominant_ne_top_of_definable_isBounded
    (S : OMinStructure) {n : ℕ} {B : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (hBdef : S.Definable (n + 1) B) (hgr : S.Definable (n + 2) (PlanarGraphAssembly.graphOver B f))
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver B f)) (i : Fin (n + 1)) :
    H (n + 2) (n + 1) (surfaceParam f '' dominantRegion f B i) ≠ ⊤ := by
  let σ := Equiv.swap (Fin.last n) i
  have hBsdef : S.Definable (n + 1) (permIso σ '' B) := definable_permIso_image hBdef σ
  have hgrs : S.Definable (n + 2) (PlanarGraphAssembly.graphOver (permIso σ '' B) (f ∘ permCLE σ)) := by
    rw [show PlanarGraphAssembly.graphOver (permIso σ '' B) (f ∘ permCLE σ) =
      permIso (snocPerm σ) '' PlanarGraphAssembly.graphOver B f from graphOver_swap_image f B i]
    exact definable_permIso_image hgr (snocPerm σ)
  have hbdds : Bornology.IsBounded (PlanarGraphAssembly.graphOver (permIso σ '' B) (f ∘ permCLE σ)) := by
    rw [show PlanarGraphAssembly.graphOver (permIso σ '' B) (f ∘ permCLE σ) =
      permIso (snocPerm σ) '' PlanarGraphAssembly.graphOver B f from graphOver_swap_image f B i]
    exact (permIso (snocPerm σ)).isometry.lipschitzWith.isBounded_image hbdd
  have hy := H_surfaceParam_dominantLast_ne_top_of_definable_isBounded S hBsdef hgrs hbdds
  have hdom := dominantLast_swap_image f B i
  change dominantRegion (f ∘ permCLE σ) (permIso σ '' B) (Fin.last n) =
    permIso σ '' dominantRegion f B i at hdom
  rw [hdom, surfaceParam_swap_image, H_permIso_image] at hy
  exact hy

#print axioms CountingOMinimal.MCellGeneral.dominantLast_swap_image
#print axioms CountingOMinimal.MCellGeneral.surfaceParam_swap_image
#print axioms CountingOMinimal.MCellGeneral.graphOver_swap_image
#print axioms CountingOMinimal.MCellGeneral.H_surfaceParam_dominant_ne_top_of_definable_isBounded

end
end CountingOMinimal.MCellGeneral


namespace CountingOMinimal.MCellGeneral

open MeasureTheory Set Function Bornology
open PlanarGraphAssembly
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

/-- The small-partial region of an arbitrary bounded definable scalar graph
 has finite area. -/
lemma H_surfaceParam_small_ne_top_of_definable_isBounded
    (S : OMinStructure) {d : ℕ} [NeZero d] {B : Set (Space d)} {f : Space d → ℝ}
    (hBdef : S.Definable d B) (hgr : S.Definable (d + 1) (PlanarGraphAssembly.graphOver B f))
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver B f)) :
    H (d + 1) d (surfaceParam f '' smallRegion f B) ≠ ⊤ := by
  classical
  have hreal : DRealOn S d B f := by
    have hset : {p : Space (d + 1) | init p ∈ B ∧ f (init p) = lastCoord p} =
        PlanarGraphAssembly.graphOver B f := by
      ext p
      simp only [PlanarGraphAssembly.graphOver, mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
    rw [DRealOn, hset]
    exact hgr
  let f₀ : Space d → ℝ := extendReal B f
  have hf₀def : S.Definable (d + 1) (graphOn f₀) := definable_graphOn_extendReal hBdef hreal
  obtain ⟨D, hDcell, -, hDcover, hDc1⟩ :=
    exists_subdecomp_contDiff_of_c1RefinedBase
      (BandStep.c1RefinedBase_pos_all_proved S d (Nat.pos_of_ne_zero (NeZero.ne d))) hBdef f₀ hf₀def
  have hBbdd : Bornology.IsBounded B := isBounded_base_of_isBounded_graphOver hbdd
  have hcover : surfaceParam f '' smallRegion f B ⊆
      ⋃ C ∈ (D : Set (Set (Space d))), surfaceParam f '' smallRegion f C := by
    rintro q ⟨p, hp, rfl⟩
    obtain ⟨C, hCD, hpC⟩ := hDcover p hp.1
    simp only [mem_iUnion]
    exact ⟨C, hCD, p, ⟨hpC, hp.2⟩, rfl⟩
  have hfin : H (d + 1) d (⋃ C ∈ (D : Set (Set (Space d))),
      surfaceParam f '' smallRegion f C) ≠ ⊤ := by
    apply measure_biUnion_ne_top D.finite_toSet
    intro C hCD
    obtain ⟨e, hC, hCB⟩ := hDcell C hCD
    have hfC : ContDiffOn ℝ 1 f C := (hDc1 C hCD).congr (fun x hx =>
      (extendReal_of_mem (hCB hx)).symm)
    have hCgr : S.Definable (d + 1) (PlanarGraphAssembly.graphOver C f) :=
      definable_graphOver_of_subset (IsCell.definable S hC) hCB hgr
    by_cases he : e = d
    · subst e
      have hCopen : IsOpen C := IsCell.isOpen_of_index_eq hC rfl
      exact H_surfaceParam_smallRegion_ne_top hCopen (hBbdd.subset hCB) hfC
    · have he' : e < d := by
        have hle := hC.index_le
        omega
      have hgraph : IsCell S (d + 1) (PlanarGraphAssembly.graphOver C f) e := IsCell.graph hC hfC.continuousOn hCgr
      have hzero : H (d + 1) d (PlanarGraphAssembly.graphOver C f) = 0 :=
        (isJRectifiableModuloNull_cell S (d := e)
          (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hgraph).higher_measure_eq_zero he'
      have hnull : H (d + 1) d (surfaceParam f '' smallRegion f C) = 0 := by
        apply measure_mono_null _ hzero
        rintro q ⟨p, hp, rfl⟩
        exact ⟨by simpa [surfaceParam, snocChart] using hp.1, by simp [surfaceParam, snocChart]⟩
      rw [hnull]
      simp
  exact ne_top_of_le_ne_top hfin (measure_mono hcover)

/-- Successor-free wrapper for the definable dominant-coordinate theorem. -/
lemma H_surfaceParam_dominant_ne_top_of_neZero {d : ℕ} [NeZero d]
    (S : OMinStructure) {B : Set (Space d)} {f : Space d → ℝ}
    (hBdef : S.Definable d B) (hgr : S.Definable (d + 1) (PlanarGraphAssembly.graphOver B f))
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver B f)) (i : Fin d) :
    H (d + 1) d (surfaceParam f '' dominantRegion f B i) ≠ ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  exact H_surfaceParam_dominant_ne_top_of_definable_isBounded S hBdef hgr hbdd i

/-- Every bounded definable scalar graph has finite Hausdorff measure in its
 parameter dimension.  No openness, continuity, monotonicity or derivative
 hypothesis is imposed on the original defining function. -/
theorem H_surfaceParam_ne_top_of_definable_isBounded {d : ℕ} [NeZero d]
    (S : OMinStructure) {B : Set (Space d)} {f : Space d → ℝ}
    (hBdef : S.Definable d B) (hgr : S.Definable (d + 1) (PlanarGraphAssembly.graphOver B f))
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver B f)) :
    H (d + 1) d (surfaceParam f '' B) ≠ ⊤ := by
  have hsmall := H_surfaceParam_small_ne_top_of_definable_isBounded S hBdef hgr hbdd
  have hdom (i : Fin d) : H (d + 1) d (surfaceParam f '' dominantRegion f B i) ≠ ⊤ :=
    H_surfaceParam_dominant_ne_top_of_neZero S hBdef hgr hbdd i
  have hdomfin : H (d + 1) d (⋃ i, surfaceParam f '' dominantRegion f B i) ≠ ⊤ := by
    have hfin := measure_biUnion_ne_top
      (s := (↑(Finset.univ : Finset (Fin d)) : Set (Fin d)))
      (f := fun i => surfaceParam f '' dominantRegion f B i)
      (by exact (Finset.univ : Finset (Fin d)).finite_toSet) (fun i hi => hdom i)
    simpa using hfin
  have hcover : surfaceParam f '' B = surfaceParam f '' smallRegion f B ∪
      ⋃ i, surfaceParam f '' dominantRegion f B i := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases mem_small_or_dominant f hp with hs | ⟨i, hi⟩
      · exact Or.inl ⟨p, hs, rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨i, p, hi, rfl⟩)
    · rintro (⟨p, hp, rfl⟩ | hr)
      · exact ⟨p, hp.1, rfl⟩
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp hr
        exact ⟨p, hp.1.1, rfl⟩
  rw [hcover]
  exact measure_union_ne_top hsmall hdomfin

/-- The same theorem in the `PlanarGraphAssembly.graphOver` orientation used by the cell files. -/
theorem H_graphOver_ne_top_of_definable_isBounded {d : ℕ} [NeZero d]
    (S : OMinStructure) {B : Set (Space d)} {f : Space d → ℝ}
    (hBdef : S.Definable d B) (hgr : S.Definable (d + 1) (PlanarGraphAssembly.graphOver B f))
    (hbdd : Bornology.IsBounded (PlanarGraphAssembly.graphOver B f)) :
    H (d + 1) d (PlanarGraphAssembly.graphOver B f) ≠ ⊤ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [← surfaceParam_image_eq_graphOver_general]
  exact H_surfaceParam_ne_top_of_definable_isBounded S hBdef hgr hbdd

#print axioms CountingOMinimal.MCellGeneral.H_surfaceParam_small_ne_top_of_definable_isBounded
#print axioms CountingOMinimal.MCellGeneral.H_surfaceParam_ne_top_of_definable_isBounded
#print axioms CountingOMinimal.MCellGeneral.H_graphOver_ne_top_of_definable_isBounded

end
end CountingOMinimal.MCellGeneral
