/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §3: the C¹ locus of a definable function is dense — in every dimension

Paper context: §5, Proposition 5.6, through `Section3/C1Decomposition.lean`,
`Section3/C1Refined.lean` and `Section3/FDerivDefinable.lean`.

`OpenSubsetContDiffOC S n` was the last cell-side input of the C¹ route in dimension two.  This
file proves it, and more, unconditionally:

* `openSubsetContDiffOC_all S n : OpenSubsetContDiffOC S n` — the C¹ locus of a definable scalar
  function is definable and meets every nonempty definable open set (equivalently: it is dense),
  in **every** dimension;
* `dim_nonContDiff_all` — the non-C¹ locus has dimension `< n`;
* `denseContDiffOC_all S n : DenseContDiffOC S n` (the member's density-only formulation) and
  `denseContDiffOC_two`;
* `piecewiseContDiff_two_proved S : PiecewiseContDiff S 2` and
  `c1RefinedBase_two_proved S : C1RefinedBase S 2` — the dimension-two C¹ cell decomposition and
  its common finite-family form, **unconditional** (the landed `cellRefineContDiff_two` supplies the
  lower-index half).

Ingredients: `partialDeriv` (totalised coordinate partial derivatives) and
`definable_graphOn_partialDeriv` (they are definable in every dimension); `hasDerivAt_of_finite_nondifferentiable`
and `hasDerivAt_update_of_continuousAt` (one-dimensional exceptional sets are finite and can be
removed by one-sided derivative extension); `hasFDerivAt_of_partials` and
`contDiffAt_of_continuous_partials` (continuous partials give the joint Fréchet derivative, by a
coordinate-path mean-value argument).  The common full-dimensional open cell comes from the
unconditional piecewise continuity.

Consequence: on the C¹ route, dimension two now has **no remaining hypothesis** — only assembly
(chart + cell partition + per-cell rectification) separates this from
`BoundedPositiveProperCellExactRectifiable` at `d = 2`, the finiteness clause being supplied by
`Section5/AreaFiniteness.lean`.  For `n ≥ 3` the band step `IvlCellRefineContDiff` is still open
(`Section3/C1Refined.lean`).

Provenance: swarm `smxek4d9l`, member m7; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section3.FDerivDefinable
import CountingOMinimal.Section3.CR.Main
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Partial

open Set Function Filter Topology
open scoped BigOperators ContDiff

namespace CountingOMinimal
namespace DefinableFDeriv
noncomputable section

/-- The totalized partial derivative in coordinate `i`. -/
def partialDeriv {n : ℕ} (f : Space n → ℝ) (x : Space n) (i : Fin n) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

/-- Input coordinate of the graph of a fixed coordinate-line parametrization. -/
def updateInIdx {n : ℕ} : Fin (1 + n) := Fin.castAdd n (0 : Fin 1)

/-- Output coordinate `j` of the graph of a fixed coordinate-line parametrization. -/
def updateOutIdx {n : ℕ} (j : Fin n) : Fin (1 + n) := Fin.natAdd 1 j

/-- A fixed coordinate line in `Space n` is definable. -/
theorem dmapOn_update_fixed (S : OMinStructure) {n : ℕ} (x : Space n) (i : Fin n) :
    DMapOn S univ (fun t : Space 1 => Function.update x i (t 0)) := by
  classical
  apply dmapOn_univ_of_graphOf
  let φ : Space 1 → Space n := fun t => Function.update x i (t 0)
  have hcoord : ∀ j : Fin n, S.Definable (1 + n)
      {q : Space (1 + n) | q (updateOutIdx j) =
        if j = i then q updateInIdx else x j} := by
    intro j
    by_cases hji : j = i
    · subst j
      have h := S.semialgebraic (1 + n) (IsSemialgebraic.zero
        (MvPolynomial.X (updateOutIdx i) - MvPolynomial.X updateInIdx :
          MvPolynomial (Fin (1 + n)) ℝ))
      convert h using 2
      ext q
      simp [sub_eq_zero]
    · have h := S.semialgebraic (1 + n) (IsSemialgebraic.zero
        (MvPolynomial.X (updateOutIdx j) - MvPolynomial.C (x j) :
          MvPolynomial (Fin (1 + n)) ℝ))
      convert h using 2
      ext q
      simp [hji, sub_eq_zero]
  have hset : graphOf φ = ⋂ j : Fin n,
      {q : Space (1 + n) | q (updateOutIdx j) =
        if j = i then q updateInIdx else x j} := by
    ext q
    simp only [graphOf, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hq j
      have hj := congrFun hq j
      change Function.update x i ((fst q) 0) j = q (Fin.natAdd 1 j) at hj
      change q (updateOutIdx j) = _
      change q (Fin.natAdd 1 j) = _
      rw [← hj]
      by_cases hji : j = i
      · subst j
        simp [Function.update_self, fst, updateInIdx]
      · simp [hji]
    · intro hq
      funext j
      have hj := hq j
      change q (updateOutIdx j) = _ at hj
      change Function.update x i ((fst q) 0) j = q (Fin.natAdd 1 j)
      change q (Fin.natAdd 1 j) = _ at hj
      rw [hj]
      by_cases hji : j = i
      · subst j
        simp [Function.update_self, fst, updateInIdx]
      · simp [hji]
  rw [hset]
  exact definable_setOf_forall S _ hcoord

/-- Every coordinate-line restriction of a definable function is definable. -/
theorem definable_graphF_update (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (x : Space n) (i : Fin n) :
    S.Definable 2 (graphF (fun t => f (Function.update x i t))) := by
  let F : Space 1 → ℝ := fun u => f (Function.update x i (u 0))
  have hF : S.Definable 2 (graphOn F) :=
    definable_graphOn_comp S (dmapOn_update_fixed S x i) hf
  have heq : realFun F = (fun t => f (Function.update x i t)) := rfl
  rw [← heq, graphF_realFun_eq_graphOn]
  exact hF

/-- The graph of every totalized coordinate partial derivative is definable. -/
theorem definable_graphOn_partialDeriv (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (i : Fin n) :
    S.Definable (n + 1) (graphOn (fun x => partialDeriv f x i)) := by
  let R : Set (Space (n + 1)) := {u : Space (n + 1) |
    HasDerivAt (fun t => f (Function.update (init u) i t)) (lastCoord u) (init u i)}
  have hR : S.Definable (n + 1) R := definable_hasDerivAt_update_graph S hf i
  have hD0 := definable_projLast S 1 hR
  have hDset : {x : Space n |
      DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)} =
      {x : Space n | ∃ z : Space 1, pair x z ∈ R} := by
    ext x
    change DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i) ↔
      ∃ z : Space 1, HasDerivAt (fun t => f (Function.update (init (pair x z)) i t))
        (lastCoord (pair x z)) (init (pair x z) i)
    constructor
    · intro hx
      refine ⟨fun _ : Fin 1 => deriv (fun t => f (Function.update x i t)) (x i), ?_⟩
      simpa only [init_pair_one, lastCoord_pair_one] using
        (hasDerivAt_deriv_iff.mpr hx)
    · rintro ⟨z, hz⟩
      rw [init_pair_one, lastCoord_pair_one] at hz
      exact hz.differentiableAt
  have hD : S.Definable n {x : Space n |
      DifferentiableAt ℝ (fun t => f (Function.update x i t)) (x i)} := by
    rw [hDset]
    exact hD0
  have hDlift : S.Definable (n + 1) {u : Space (n + 1) |
      DifferentiableAt ℝ (fun t => f (Function.update (init u) i t)) (init u i)} := by
    have h := definable_cylFst S (N := n) 1 hD
    convert h using 2
    ext u
    rfl
  have hzero : S.Definable (n + 1) {u : Space (n + 1) | lastCoord u = 0} := by
    have h := S.semialgebraic (n + 1) (IsSemialgebraic.zero
      (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℝ))
    convert h using 2
    ext u
    simp [lastCoord]
  have hbad : S.Definable (n + 1) {u : Space (n + 1) |
      lastCoord u = 0 ∧
        ¬ DifferentiableAt ℝ (fun t => f (Function.update (init u) i t)) (init u i)} := by
    exact lemma_3_1_i_proof S hzero (S.definable_compl (n + 1) hDlift)
  have hset : graphOn (fun x => partialDeriv f x i) = R ∪
      {u : Space (n + 1) | lastCoord u = 0 ∧
        ¬ DifferentiableAt ℝ (fun t => f (Function.update (init u) i t)) (init u i)} := by
    ext u
    simp only [graphOn, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hu
      by_cases hd : DifferentiableAt ℝ
          (fun t => f (Function.update (init u) i t)) (init u i)
      · left
        change HasDerivAt (fun t => f (Function.update (init u) i t))
          (lastCoord u) (init u i)
        rw [← hu]
        exact hasDerivAt_deriv_iff.mpr hd
      · right
        refine ⟨?_, hd⟩
        rw [← hu]
        exact deriv_zero_of_not_differentiableAt hd
    · intro hu
      rcases hu with hu | ⟨hu, hd⟩
      · change HasDerivAt (fun t => f (Function.update (init u) i t))
          (lastCoord u) (init u i) at hu
        exact hu.deriv
      · rw [hu]
        exact deriv_zero_of_not_differentiableAt hd
  rw [hset]
  exact S.definable_union (n + 1) hR hbad

/-- A finite non-differentiability set cannot contain a point at which both the
function and its totalized derivative are continuous. -/
theorem hasDerivAt_of_finite_nondifferentiable {g : ℝ → ℝ} {x : ℝ}
    (hfin : {y : ℝ | ¬ DifferentiableAt ℝ g y}.Finite)
    (hg : ContinuousAt g x) (hdg : ContinuousAt (deriv g) x) :
    HasDerivAt g (deriv g x) x := by
  let D : Set ℝ := {y : ℝ | DifferentiableAt ℝ g y}
  have hNE : D ∈ 𝓝[≠] x := by
    apply (nhdsNE_le_cofinite x)
    have h := hfin.eventually_cofinite_notMem
    filter_upwards [h] with y hy
    change DifferentiableAt ℝ g y
    exact not_not.mp hy
  have hGT : D ∈ 𝓝[>] x := (nhdsGT_le_nhdsNE x) hNE
  have hLT : D ∈ 𝓝[<] x := (nhdsLT_le_nhdsNE x) hNE
  have hdiff : DifferentiableOn ℝ g D := fun y hy => hy.differentiableWithinAt
  have hderGT : Tendsto (deriv g) (𝓝[>] x) (𝓝 (deriv g x)) :=
    hdg.mono_left nhdsWithin_le_nhds
  have hderLT : Tendsto (deriv g) (𝓝[<] x) (𝓝 (deriv g x)) :=
    hdg.mono_left nhdsWithin_le_nhds
  have hright : HasDerivWithinAt g (deriv g x) (Ici x) x :=
    hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hg.continuousWithinAt hGT hderGT
  have hleft : HasDerivWithinAt g (deriv g x) (Iic x) x :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hg.continuousWithinAt hLT hderLT
  simpa using hleft.union hright

/-- For a definable `f`, continuity of `f` and of a totalized coordinate partial
at `x` forces that coordinate partial to exist at `x`, with its stated value. -/
theorem hasDerivAt_update_of_continuousAt (S : OMinStructure) {n : ℕ}
    {f : Space n → ℝ} (hf : S.Definable (n + 1) (graphOn f))
    {x : Space n} (i : Fin n) (hfc : ContinuousAt f x)
    (hpc : ContinuousAt (fun y => partialDeriv f y i) x) :
    HasDerivAt (fun t => f (Function.update x i t)) (partialDeriv f x i) (x i) := by
  let g : ℝ → ℝ := fun t => f (Function.update x i t)
  have hfin : {y : ℝ | ¬ DifferentiableAt ℝ g y}.Finite :=
    finite_nondifferentiable (S := S) (definable_graphF_update S hf x i)
  have hup : Continuous (Function.update x i) :=
    continuous_const.update i continuous_id
  have hg : ContinuousAt g (x i) := by
    have hfc' : ContinuousAt f (Function.update x i (x i)) := by simpa using hfc
    have h := hfc'.comp hup.continuousAt
    simpa [g, Function.comp_def, Function.update_self] using h
  have hdeq : deriv g = (fun t => partialDeriv f (Function.update x i t) i) := by
    funext t
    simp [g, partialDeriv]
  have hdg : ContinuousAt (deriv g) (x i) := by
    have hpc' : ContinuousAt (fun y => partialDeriv f y i)
        (Function.update x i (x i)) := by simpa using hpc
    have h := hpc'.comp hup.continuousAt
    rw [hdeq]
    simpa [Function.comp_def, Function.update_self] using h
  exact hasDerivAt_of_finite_nondifferentiable hfin hg hdg

/-- The `k`-th vertex of the coordinatewise path from `x` to `y`. -/
def coordPath {n : ℕ} (x y : Space n) (k : ℕ) : Space n :=
  fun j => if j.val < k then y j else x j

@[simp] theorem coordPath_zero {n : ℕ} (x y : Space n) : coordPath x y 0 = x := by
  funext j
  simp [coordPath]

@[simp] theorem coordPath_n {n : ℕ} (x y : Space n) : coordPath x y n = y := by
  funext j
  simp [coordPath, j.isLt]

@[simp] theorem coordPath_same {n : ℕ} (x y : Space n) (i : Fin n) :
    coordPath x y i.val i = x i := by
  simp [coordPath]

theorem coordPath_succ {n : ℕ} (x y : Space n) (i : Fin n) :
    coordPath x y (i.val + 1) = Function.update (coordPath x y i.val) i (y i) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [coordPath]
  · rw [Function.update_of_ne hji]
    by_cases hj : j.val < i.val
    · have hj' : j.val < i.val + 1 := by omega
      simp [coordPath, hj, hj']
    · have hj' : ¬ j.val < i.val + 1 := by
        intro hlt
        apply hji
        apply Fin.ext
        omega
      simp [coordPath, hj, hj']

/-- Every coordinate segment of the coordinatewise path is no farther from `x`
than its endpoint `y`, in the supremum norm. -/
theorem dist_update_coordPath_le {n : ℕ} (x y : Space n) (i : Fin n) {t : ℝ}
    (ht : t ∈ uIcc (x i) (y i)) :
    dist (Function.update (coordPath x y i.val) i t) x ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  have hjnorm : ‖(y - x) j‖ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) j
  simp only [Pi.sub_apply]
  by_cases hji : j = i
  · subst j
    simp only [Function.update_self, Real.norm_eq_abs]
    exact (abs_sub_left_of_mem_uIcc ht).trans (by simpa [Real.norm_eq_abs] using hjnorm)
  · rw [Function.update_of_ne hji]
    by_cases hj : j.val < i.val
    · simpa [coordPath, hj, Real.norm_eq_abs] using hjnorm
    · simp [coordPath, hj]

/-- Mean-value estimate for one coordinate step, with the derivative compared
with its value at `x`. -/
theorem coordinate_step_error_bound {n : ℕ} {f : Space n → ℝ} (P : Space n → Space n)
    (x z : Space n) (i : Fin n) (a b ε : ℝ) (_hε : 0 < ε)
    (hpart : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => f (Function.update z i s)) (P (Function.update z i t) i) t)
    (hclose : ∀ t ∈ uIcc a b, |P (Function.update z i t) i - P x i| ≤ ε) :
    |f (Function.update z i b) - f (Function.update z i a) - P x i * (b - a)| ≤
      ε * |b - a| := by
  let q : ℝ → ℝ := (fun t => f (Function.update z i t)) - (fun t => P x i * t)
  have hq : ∀ t ∈ uIcc a b,
      HasDerivAt q (P (Function.update z i t) i - P x i) t := by
    intro t ht
    have h := (hpart t ht).sub ((hasDerivAt_id t).const_mul (P x i))
    simpa [q, id] using h
  have hbound : ∀ t ∈ uIcc a b, ‖deriv q t‖ ≤ ε := by
    intro t ht
    rw [(hq t ht).deriv, Real.norm_eq_abs]
    exact hclose t ht
  have hM := (convex_uIcc a b).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hq t ht).differentiableAt) hbound left_mem_uIcc right_mem_uIcc
  calc
    |f (Function.update z i b) - f (Function.update z i a) - P x i * (b - a)| =
        ‖q b - q a‖ := by
          rw [Real.norm_eq_abs]
          congr 1
          dsimp [q]
          ring
    _ ≤ ε * ‖b - a‖ := hM
    _ = ε * |b - a| := by rw [Real.norm_eq_abs]

/-- The error in one step of the coordinatewise telescoping path. -/
def coordPathError {n : ℕ} (f : Space n → ℝ) (P : Space n → Space n)
    (x y : Space n) (i : Fin n) : ℝ :=
  f (coordPath x y (i.val + 1)) - f (coordPath x y i.val) - P x i * (y i - x i)

/-- Each coordinate-path error is little-o of `y - x` when the partial
is continuous at `x` and exists throughout a neighborhood of `x`. -/
theorem isLittleO_coordPathError {n : ℕ} {f : Space n → ℝ} (P : Space n → Space n)
    {C : Set (Space n)} (hC : IsOpen C) {x : Space n} (hx : x ∈ C)
    (hpart : ∀ w ∈ C, ∀ i : Fin n,
      HasDerivAt (fun t => f (Function.update w i t)) (P w i) (w i))
    (hPc : ∀ i : Fin n, ContinuousAt (fun w => P w i) x) (i : Fin n) :
    (fun y => coordPathError f P x y i) =o[𝓝 x] (fun y => y - x) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let V : Set (Space n) := C ∩ {w | dist (P w i) (P x i) < ε}
  have hVnhds : V ∈ 𝓝 x := by
    apply inter_mem (hC.mem_nhds hx)
    exact (hPc i) (Metric.ball_mem_nhds (P x i) hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hVnhds
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hyr : dist y x < r := by simpa [Metric.mem_ball] using hy
  let z : Space n := coordPath x y i.val
  have hseg : ∀ t ∈ uIcc (x i) (y i), Function.update z i t ∈ V := by
    intro t ht
    apply hball
    exact lt_of_le_of_lt (dist_update_coordPath_le x y i ht) hyr
  have hp : ∀ t ∈ uIcc (x i) (y i),
      HasDerivAt (fun s => f (Function.update z i s)) (P (Function.update z i t) i) t := by
    intro t ht
    have h := hpart (Function.update z i t) (hseg t ht).1 i
    simpa using h
  have hclose : ∀ t ∈ uIcc (x i) (y i),
      |P (Function.update z i t) i - P x i| ≤ ε := by
    intro t ht
    exact le_of_lt (by simpa [Real.dist_eq] using (hseg t ht).2)
  have hstep := coordinate_step_error_bound P x z i (x i) (y i) ε hε hp hclose
  have hza : Function.update z i (x i) = z := by
    apply Function.update_eq_self_iff.mpr
    exact (coordPath_same x y i).symm
  change Function.update (coordPath x y i.val) i (x i) = coordPath x y i.val at hza
  rw [← coordPath_succ, hza] at hstep
  rw [coordPathError, Real.norm_eq_abs]
  change |f (coordPath x y (i.val + 1)) - f (coordPath x y i.val) -
    P x i * (y i - x i)| ≤ ε * ‖y - x‖
  calc
    _ ≤ ε * |y i - x i| := by simpa [z] using hstep
    _ ≤ ε * ‖y - x‖ := by
      apply mul_le_mul_of_nonneg_left _ hε.le
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (y - x) i

/-- The coordinate-path errors telescope to the full Fréchet remainder. -/
theorem sum_coordPathError {n : ℕ} (f : Space n → ℝ) (P : Space n → Space n)
    (x y : Space n) :
    (∑ i : Fin n, coordPathError f P x y i) = f y - f x - dotCLM (P x) (y - x) := by
  have htel0 := Finset.sum_range_sub (fun k => f (coordPath x y k)) n
  rw [← Fin.sum_univ_eq_sum_range] at htel0
  have htel : (∑ i : Fin n,
      (f (coordPath x y (i.val + 1)) - f (coordPath x y i.val))) = f y - f x := by
    simpa using htel0
  unfold coordPathError
  rw [Finset.sum_sub_distrib, htel]
  rfl

/-- Continuous coordinate partials on an open set give the joint Fréchet
derivative at every point of that set. -/
theorem hasFDerivAt_of_partials {n : ℕ} {f : Space n → ℝ} (P : Space n → Space n)
    {C : Set (Space n)} (hC : IsOpen C) {x : Space n} (hx : x ∈ C)
    (hpart : ∀ w ∈ C, ∀ i : Fin n,
      HasDerivAt (fun t => f (Function.update w i t)) (P w i) (w i))
    (hPc : ∀ i : Fin n, ContinuousAt (fun w => P w i) x) :
    HasFDerivAt f (dotCLM (P x)) x := by
  rw [hasFDerivAt_iff_isLittleO]
  have hsum0 : (∑ i : Fin n, fun y => coordPathError f P x y i) =o[𝓝 x]
      (fun y => y - x) := by
    apply Asymptotics.IsLittleO.sum
    intro i _hi
    exact isLittleO_coordPathError P hC hx hpart hPc i
  have hsum : (fun y => ∑ i : Fin n, coordPathError f P x y i) =o[𝓝 x]
      (fun y => y - x) := by
    simpa only [Finset.sum_fn] using hsum0
  convert hsum using 1
  funext y
  exact (sum_coordPathError f P x y).symm

/-- On an open set where a definable function and all its totalized partial
derivatives are continuous, the function is `C¹` at every point. -/
theorem contDiffAt_of_continuous_partials (S : OMinStructure) {n : ℕ}
    {f : Space n → ℝ} (hf : S.Definable (n + 1) (graphOn f))
    {C : Set (Space n)} (hC : IsOpen C) {x : Space n} (hx : x ∈ C)
    (hfc : ∀ w ∈ C, ContinuousAt f w)
    (hpc : ∀ w ∈ C, ∀ i : Fin n, ContinuousAt (fun z => partialDeriv f z i) w) :
    ContDiffAt ℝ 1 f x := by
  let P : Space n → Space n := fun w i => partialDeriv f w i
  have hpart : ∀ w ∈ C, ∀ i : Fin n,
      HasDerivAt (fun t => f (Function.update w i t)) (P w i) (w i) := by
    intro w hw i
    exact hasDerivAt_update_of_continuousAt S hf i (hfc w hw) (hpc w hw i)
  have hPw : ∀ w ∈ C, ContinuousAt P w := by
    intro w hw
    exact continuousAt_pi.mpr (hpc w hw)
  apply contDiffAt_one_iff.mpr
  refine ⟨fun z => dotCLM (P z), C, hC.mem_nhds hx, ?_, ?_⟩
  · intro w hw
    have hc : ContinuousAt (fun z => dotCLM (P z)) w := by
      simpa only [dotCLMMap_apply, Function.comp_def] using
        (dotCLMMap (n := n)).continuous.continuousAt.comp (hPw w hw)
    exact hc.continuousWithinAt
  · intro w hw
    exact hasFDerivAt_of_partials P hC hw hpart (hpc w hw)

/-- **Density of the `C¹` locus in every positive dimension.** -/
theorem denseContDiffOC_pos (S : OMinStructure) {n : ℕ} (hn : 1 ≤ n) :
    DenseContDiffOC S n := by
  classical
  intro f hf U _hUdef hUopen hUne
  let fs : Finset (Space n → ℝ) :=
    insert f (Finset.univ.image (fun i : Fin n => fun x => partialDeriv f x i))
  have hfs : ∀ g ∈ fs, S.Definable (n + 1) (graphOn g) := by
    intro g hg
    simp only [fs, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hg
    rcases hg with rfl | ⟨i, rfl⟩
    · exact hf
    · exact definable_graphOn_partialDeriv S hf i
  obtain ⟨D, hD, _hpartitions, hcont⟩ :=
    refinedBase_of_piecewiseContinuity (P_all_pos n hn).2.2.1
      ∅ fs univ (by simp) hfs (definable_univ S n)
  obtain ⟨x, hxU, C, hCD, hxC, d, hCd, _hdn, hCopen⟩ :=
    exists_mem_open_of_fullCellSet S D hD.1 hD.2.2.1 hUopen hUne
  have hfon : ContinuousOn f C := by
    apply hcont C hCD f
    exact Finset.mem_insert_self f _
  have hpon : ∀ i : Fin n, ContinuousOn (fun w => partialDeriv f w i) C := by
    intro i
    apply hcont C hCD
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨x, hxU, contDiffAt_of_continuous_partials S hf hCopen hxC ?_ ?_⟩
  · intro w hw
    exact hfon.continuousAt (hCopen.mem_nhds hw)
  · intro w hw i
    exact (hpon i).continuousAt (hCopen.mem_nhds hw)

/-- The zero-dimensional density statement is immediate since every function is
constant. -/
theorem denseContDiffOC_zero (S : OMinStructure) : DenseContDiffOC S 0 := by
  intro f _hf U _hUdef _hUopen hUne
  obtain ⟨x, hx⟩ := hUne
  refine ⟨x, hx, ?_⟩
  have hfun : f = (fun _ : Space 0 => f x) := by
    funext y
    exact congrArg f (Subsingleton.elim y x)
  rw [hfun]
  exact contDiffAt_const

/-- **The `C¹` locus of a definable real function is dense, in every dimension.** -/
theorem denseContDiffOC_all (S : OMinStructure) (n : ℕ) : DenseContDiffOC S n := by
  by_cases hn : n = 0
  · subst n
    exact denseContDiffOC_zero S
  · exact denseContDiffOC_pos S (Nat.one_le_iff_ne_zero.mpr hn)

/-- Milestone M1, in its full dimension-two form. -/
theorem denseContDiffOC_two (S : OMinStructure) : DenseContDiffOC S 2 :=
  denseContDiffOC_all S 2

/-- The exact C¹ locus is definable and open-dense in every dimension. -/
theorem openSubsetContDiffOC_all (S : OMinStructure) (n : ℕ) :
    OpenSubsetContDiffOC S n :=
  openSubsetContDiffOC_of_dense S (denseContDiffOC_all S n)

/-- The non-C¹ locus has codimension at least one in every dimension. -/
theorem dim_nonContDiff_all (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    dim S n {x : Space n | ¬ ContDiffAt ℝ 1 f x} < (n : WithBot ℕ) :=
  dim_nonContDiff_lt_of_dense S (denseContDiffOC_all S n) hf

open CountingOMinimal in
/-- The dimension-two C¹ cell decomposition follows with the landed lower-index
refinement theorem. -/
theorem piecewiseContDiff_two_proved (S : OMinStructure) : PiecewiseContDiff S 2 :=
  piecewiseContDiff_two_of_openSubset
    (openSubsetContDiffOC_of_dense S (denseContDiffOC_two S))

/-- The corresponding common finite-family C¹ refined base in dimension two. -/
theorem c1RefinedBase_two_proved (S : OMinStructure) : C1RefinedBase S 2 :=
  c1RefinedBase_of_cdFam_pc
    (cellDecompositionFam_of_piecewiseContinuity (P_all_pos 2 (by omega)).2.2.1)
    (piecewiseContDiff_two_proved S)

end
end DefinableFDeriv
end CountingOMinimal

#print axioms CountingOMinimal.DefinableFDeriv.definable_graphOn_partialDeriv
#print axioms CountingOMinimal.DefinableFDeriv.hasDerivAt_of_finite_nondifferentiable
#print axioms CountingOMinimal.DefinableFDeriv.hasDerivAt_update_of_continuousAt
#print axioms CountingOMinimal.DefinableFDeriv.hasFDerivAt_of_partials
#print axioms CountingOMinimal.DefinableFDeriv.contDiffAt_of_continuous_partials
#print axioms CountingOMinimal.DefinableFDeriv.denseContDiffOC_pos
#print axioms CountingOMinimal.DefinableFDeriv.denseContDiffOC_all
#print axioms CountingOMinimal.DefinableFDeriv.denseContDiffOC_two
#print axioms CountingOMinimal.DefinableFDeriv.piecewiseContDiff_two_proved

#print axioms CountingOMinimal.DefinableFDeriv.openSubsetContDiffOC_all
#print axioms CountingOMinimal.DefinableFDeriv.dim_nonContDiff_all
#print axioms CountingOMinimal.DefinableFDeriv.c1RefinedBase_two_proved
