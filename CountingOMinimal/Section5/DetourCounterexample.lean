/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: bounded derivative does not give Lipschitz on a non-convex connected open domain

Paper context: §5, Proposition 5.6, and the C¹ route's honesty about what it proves.

A machine-checked refutation of a tempting shortcut: `bounded_derivative_not_lipschitz_detour`
exhibits a bounded, open, **connected** planar domain `detourDomain` and a `ContDiffOn ℝ 1` function
on it whose within-derivative is uniformly bounded, yet which is not Lipschitz for any constant.  The
domain is two chambers joined by a long bridge: the function is `0` and `1` in the chambers and
transitions smoothly along the bridge, so two points at distance `ε` across the gap differ by `1`.

Consequence: bounded derivatives on a non-convex domain control length along paths, not ambient
distance, so a `C¹` decomposition alone cannot deliver Lipschitz charts — that is exactly why the
`M`-cell route (`Section5/MCellArcs.lean`) needs its controlled-arc induction, and why the C¹ route
keeps the finiteness clause separate.

Scope, as the member states: the domain is not asserted to be an `IsCell`, and the transition
function is not shown definable in every `OMinStructure`; this refutes the general non-convex
shortcut, not the `M`-cell or cell statement.

Provenance: swarm `smxelpo2m`, member m8; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.WhitneyArcs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bounded derivatives do not imply Lipschitz on nonconvex connected domains

An explicit bounded, open, connected subset of `ℝ × ℝ`, and a function which is smooth on
that set, has bounded Fréchet derivative there, but is not Lipschitz on the set for any constant.
The set is a pair of chambers joined by a detour over a bridge.  The function is zero on the
left chamber, one on the right chamber, and changes along the bridge.
-/

namespace CountingOMinimal.Counterexamples

open Set Function Filter
open scoped Topology NNReal

noncomputable section

/-- The first projection from `ℝ × ℝ`, with the product supremum metric. -/
abbrev plane := ℝ × ℝ

def leftBase : Set plane := Ioo (-4) 0 ×ˢ Ioo (-2) 1
def leftArm : Set plane := Ioo (-4) (-3) ×ˢ Ioo 0 3
def rightBase : Set plane := Ioo 0 4 ×ˢ Ioo (-2) 1
def rightArm : Set plane := Ioo 3 4 ×ˢ Ioo 0 3
def bridge : Set plane := Ioo (-4) 4 ×ˢ Ioo 2 3

def leftShape : Set plane := leftBase ∪ leftArm
def rightShape : Set plane := rightBase ∪ rightArm
def detourDomain : Set plane := (leftShape ∪ bridge) ∪ rightShape

lemma isOpen_leftBase : IsOpen leftBase := isOpen_Ioo.prod isOpen_Ioo
lemma isOpen_leftArm : IsOpen leftArm := isOpen_Ioo.prod isOpen_Ioo
lemma isOpen_rightBase : IsOpen rightBase := isOpen_Ioo.prod isOpen_Ioo
lemma isOpen_rightArm : IsOpen rightArm := isOpen_Ioo.prod isOpen_Ioo
lemma isOpen_bridge : IsOpen bridge := isOpen_Ioo.prod isOpen_Ioo
lemma isOpen_leftShape : IsOpen leftShape := isOpen_leftBase.union isOpen_leftArm
lemma isOpen_rightShape : IsOpen rightShape := isOpen_rightBase.union isOpen_rightArm
lemma isOpen_detourDomain : IsOpen detourDomain :=
  (isOpen_leftShape.union isOpen_bridge).union isOpen_rightShape

lemma isBounded_leftBase : Bornology.IsBounded leftBase :=
  Bornology.IsBounded.prod (Metric.isBounded_Ioo _ _) (Metric.isBounded_Ioo _ _)
lemma isBounded_leftArm : Bornology.IsBounded leftArm :=
  Bornology.IsBounded.prod (Metric.isBounded_Ioo _ _) (Metric.isBounded_Ioo _ _)
lemma isBounded_rightBase : Bornology.IsBounded rightBase :=
  Bornology.IsBounded.prod (Metric.isBounded_Ioo _ _) (Metric.isBounded_Ioo _ _)
lemma isBounded_rightArm : Bornology.IsBounded rightArm :=
  Bornology.IsBounded.prod (Metric.isBounded_Ioo _ _) (Metric.isBounded_Ioo _ _)
lemma isBounded_bridge : Bornology.IsBounded bridge :=
  Bornology.IsBounded.prod (Metric.isBounded_Ioo _ _) (Metric.isBounded_Ioo _ _)
lemma isBounded_leftShape : Bornology.IsBounded leftShape :=
  isBounded_leftBase.union isBounded_leftArm
lemma isBounded_rightShape : Bornology.IsBounded rightShape :=
  isBounded_rightBase.union isBounded_rightArm
lemma isBounded_detourDomain : Bornology.IsBounded detourDomain :=
  (isBounded_leftShape.union isBounded_bridge).union isBounded_rightShape

lemma isConnected_leftBase : IsConnected leftBase :=
  (isConnected_Ioo (by norm_num : (-4 : ℝ) < 0)).prod
    (isConnected_Ioo (by norm_num : (-2 : ℝ) < 1))
lemma isConnected_leftArm : IsConnected leftArm :=
  (isConnected_Ioo (by norm_num : (-4 : ℝ) < -3)).prod
    (isConnected_Ioo (by norm_num : (0 : ℝ) < 3))
lemma isConnected_rightBase : IsConnected rightBase :=
  (isConnected_Ioo (by norm_num : (0 : ℝ) < 4)).prod
    (isConnected_Ioo (by norm_num : (-2 : ℝ) < 1))
lemma isConnected_rightArm : IsConnected rightArm :=
  (isConnected_Ioo (by norm_num : (3 : ℝ) < 4)).prod
    (isConnected_Ioo (by norm_num : (0 : ℝ) < 3))
lemma isConnected_bridge : IsConnected bridge :=
  (isConnected_Ioo (by norm_num : (-4 : ℝ) < 4)).prod
    (isConnected_Ioo (by norm_num : (2 : ℝ) < 3))

lemma leftBase_inter_leftArm : (leftBase ∩ leftArm).Nonempty := by
  refine ⟨(-(7 / 2 : ℝ), 1 / 2), ?_, ?_⟩ <;>
    simp only [leftBase, leftArm, mem_prod, mem_Ioo] <;> norm_num

lemma leftArm_inter_bridge : (leftArm ∩ bridge).Nonempty := by
  refine ⟨(-(7 / 2 : ℝ), 5 / 2), ?_, ?_⟩ <;>
    simp only [leftArm, bridge, mem_prod, mem_Ioo] <;> norm_num

lemma rightBase_inter_rightArm : (rightBase ∩ rightArm).Nonempty := by
  refine ⟨((7 / 2 : ℝ), (1 / 2 : ℝ)), ?_, ?_⟩ <;>
    simp only [rightBase, rightArm, mem_prod, mem_Ioo] <;> norm_num

lemma rightArm_inter_bridge : (rightArm ∩ bridge).Nonempty := by
  refine ⟨((7 / 2 : ℝ), (5 / 2 : ℝ)), ?_, ?_⟩ <;>
    simp only [rightArm, bridge, mem_prod, mem_Ioo] <;> norm_num

lemma isConnected_leftShape : IsConnected leftShape :=
  IsConnected.union leftBase_inter_leftArm isConnected_leftBase isConnected_leftArm

lemma isConnected_rightShape : IsConnected rightShape :=
  IsConnected.union rightBase_inter_rightArm isConnected_rightBase isConnected_rightArm

lemma leftShape_inter_bridge : (leftShape ∩ bridge).Nonempty := by
  obtain ⟨p, hp, hp'⟩ := leftArm_inter_bridge
  exact ⟨p, Or.inr hp, hp'⟩

lemma bridge_inter_rightShape : (bridge ∩ rightShape).Nonempty := by
  obtain ⟨p, hp, hp'⟩ := rightArm_inter_bridge
  exact ⟨p, hp', Or.inr hp⟩

lemma isConnected_detourDomain : IsConnected detourDomain := by
  apply IsConnected.union (s := leftShape ∪ bridge) (t := rightShape)
  · obtain ⟨p, hp, hp'⟩ := bridge_inter_rightShape
    exact ⟨p, Or.inr hp, hp'⟩
  · exact IsConnected.union leftShape_inter_bridge
      (by exact isConnected_leftShape) isConnected_bridge
  · exact isConnected_rightShape

/-- A smooth transition along the high bridge, extended by two constants below it.
The extension is only restricted to `detourDomain`; it is not smooth on all of `ℝ²`. -/
def detourFunction (p : plane) : ℝ :=
  if p.2 < 2 then (if p.1 < 0 then 0 else 1) else Real.smoothTransition p.1

lemma detourFunction_eqOn_leftBase : EqOn detourFunction 0 leftBase := by
  rintro p ⟨hx, hy⟩
  have hy2 : p.2 < 2 := by linarith [hy.2]
  simp [detourFunction, hx.2, hy2]

lemma detourFunction_eqOn_rightBase : EqOn detourFunction 1 rightBase := by
  rintro p ⟨hx, hy⟩
  have hy2 : p.2 < 2 := by linarith [hy.2]
  have hx0 : ¬p.1 < 0 := by linarith [hx.1]
  simp [detourFunction, hx0, hy2]

lemma detourFunction_eqOn_leftArm : EqOn detourFunction 0 leftArm := by
  rintro p ⟨hx, hy⟩
  have hx0 : p.1 ≤ 0 := by linarith [hx.2]
  by_cases h : p.2 < 2
  · have hxneg : p.1 < 0 := by linarith [hx.2]
    simp [detourFunction, h, hxneg]
  · have hs : Real.smoothTransition p.1 = 0 :=
      Real.smoothTransition.zero_of_nonpos hx0
    simp [detourFunction, h, hs]

lemma detourFunction_eqOn_rightArm : EqOn detourFunction 1 rightArm := by
  rintro p ⟨hx, hy⟩
  have hx0 : ¬p.1 < 0 := by linarith [hx.1]
  by_cases h : p.2 < 2
  · simp [detourFunction, h, hx0]
  · have hs : Real.smoothTransition p.1 = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hx.1])
    simp [detourFunction, h, hs]

lemma detourFunction_eqOn_bridge :
    EqOn detourFunction (fun p : plane => Real.smoothTransition p.1) bridge := by
  rintro p ⟨hx, hy⟩
  have hy2 : ¬p.2 < 2 := by linarith [hy.1]
  simp [detourFunction, hy2]

lemma deriv_smoothTransition_eq_zero_of_neg {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  simpa using h.deriv_eq

lemma deriv_smoothTransition_eq_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] (fun _ : ℝ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  simpa using h.deriv_eq

lemma hasCompactSupport_deriv_smoothTransition :
    HasCompactSupport (deriv Real.smoothTransition) := by
  apply HasCompactSupport.intro isCompact_Icc
  intro x hx
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · exact deriv_smoothTransition_eq_zero_of_neg hx
  · exact deriv_smoothTransition_eq_zero_of_one_lt hx

lemma exists_deriv_smoothTransition_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖deriv Real.smoothTransition x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hasCompactSupport_deriv_smoothTransition.exists_bound_of_continuous
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  have hC0 : 0 ≤ C := (norm_nonneg (deriv Real.smoothTransition 0)).trans (hC 0)
  exact ⟨C, hC0, hC⟩

lemma eventuallyEq_detourFunction_of_mem {V : Set plane} (hV : IsOpen V)
    {p : plane} (hp : p ∈ V) {g : plane → ℝ} (h : EqOn detourFunction g V) :
    detourFunction =ᶠ[𝓝 p] g := by
  filter_upwards [hV.mem_nhds hp] with q hq
  exact h hq

lemma contDiffAt_detourFunction_of_eqOn_const {V : Set plane} (hV : IsOpen V)
    {p : plane} (hp : p ∈ V) {c : ℝ} (h : EqOn detourFunction (fun _ => c) V) :
    ContDiffAt ℝ 1 detourFunction p :=
  (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : plane => c) p).congr_of_eventuallyEq
    (eventuallyEq_detourFunction_of_mem hV hp h)

lemma contDiffAt_detourFunction_of_mem_bridge {p : plane} (hp : p ∈ bridge) :
    ContDiffAt ℝ 1 detourFunction p := by
  have h : ContDiffAt ℝ 1 (fun q : plane => Real.smoothTransition q.1) p := by fun_prop
  exact h.congr_of_eventuallyEq
    (eventuallyEq_detourFunction_of_mem isOpen_bridge hp detourFunction_eqOn_bridge)

lemma mem_detourDomain_cases {p : plane} (hp : p ∈ detourDomain) :
    p ∈ leftBase ∨ p ∈ leftArm ∨ p ∈ bridge ∨ p ∈ rightBase ∨ p ∈ rightArm := by
  simp only [detourDomain, leftShape, rightShape, mem_union] at hp
  rcases hp with (((hl | hl) | hb) | hr | rr)
  · exact Or.inl hl
  · exact Or.inr (Or.inl hl)
  · exact Or.inr (Or.inr (Or.inl hb))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rr)))

lemma contDiffAt_detourFunction {p : plane} (hp : p ∈ detourDomain) :
    ContDiffAt ℝ 1 detourFunction p := by
  rcases mem_detourDomain_cases hp with h | h | h | h | h
  · exact contDiffAt_detourFunction_of_eqOn_const isOpen_leftBase h
      detourFunction_eqOn_leftBase
  · exact contDiffAt_detourFunction_of_eqOn_const isOpen_leftArm h
      detourFunction_eqOn_leftArm
  · exact contDiffAt_detourFunction_of_mem_bridge h
  · exact contDiffAt_detourFunction_of_eqOn_const isOpen_rightBase h
      detourFunction_eqOn_rightBase
  · exact contDiffAt_detourFunction_of_eqOn_const isOpen_rightArm h
      detourFunction_eqOn_rightArm

/-- The function is `C¹` on the whole bounded connected detour domain. -/
lemma contDiffOn_detourFunction : ContDiffOn ℝ 1 detourFunction detourDomain := by
  apply isOpen_detourDomain.contDiffOn_iff.mpr
  intro p hp
  exact contDiffAt_detourFunction hp

lemma differentiableOn_detourFunction : DifferentiableOn ℝ detourFunction detourDomain :=
  contDiffOn_detourFunction.differentiableOn_one

lemma hasFDerivAt_detourFunction_of_eqOn_const {V : Set plane} (hV : IsOpen V)
    {p : plane} (hp : p ∈ V) {c : ℝ} (h : EqOn detourFunction (fun _ => c) V) :
    HasFDerivAt detourFunction (0 : plane →L[ℝ] ℝ) p :=
  (hasFDerivAt_const (x := p) (c := c)).congr_of_eventuallyEq
    (eventuallyEq_detourFunction_of_mem hV hp h)

lemma exists_hasFDerivAt_detourFunction {C : ℝ}
    (hC : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ C)
    {p : plane} (hp : p ∈ detourDomain) :
    ∃ L : plane →L[ℝ] ℝ, HasFDerivAt detourFunction L p ∧ ‖L‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg (deriv Real.smoothTransition p.1)).trans (hC p.1)
  rcases mem_detourDomain_cases hp with h | h | h | h | h
  · exact ⟨0, hasFDerivAt_detourFunction_of_eqOn_const isOpen_leftBase h
      detourFunction_eqOn_leftBase, by simpa using hC0⟩
  · exact ⟨0, hasFDerivAt_detourFunction_of_eqOn_const isOpen_leftArm h
      detourFunction_eqOn_leftArm, by simpa using hC0⟩
  · have hh : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition p.1) p.1 := by
      apply DifferentiableAt.hasDerivAt
      fun_prop
    have hh' : HasFDerivAt Real.smoothTransition
        (ContinuousLinearMap.smulRight 1 (deriv Real.smoothTransition p.1)) p.1 := hh
    have hbase := HasFDerivAt.comp p hh' (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    refine ⟨(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (deriv Real.smoothTransition p.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ), ?_, ?_⟩
    · exact hbase.congr_of_eventuallyEq
        (eventuallyEq_detourFunction_of_mem isOpen_bridge h detourFunction_eqOn_bridge)
    · apply ContinuousLinearMap.opNorm_le_bound _ hC0
      intro v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, norm_smul]
      calc
        ‖v.1‖ * ‖deriv Real.smoothTransition p.1‖ ≤ ‖v‖ * C :=
          mul_le_mul (norm_fst_le v) (hC p.1) (norm_nonneg _) (norm_nonneg _)
        _ = C * ‖v‖ := mul_comm _ _
  · exact ⟨0, hasFDerivAt_detourFunction_of_eqOn_const isOpen_rightBase h
      detourFunction_eqOn_rightBase, by simpa using hC0⟩
  · exact ⟨0, hasFDerivAt_detourFunction_of_eqOn_const isOpen_rightArm h
      detourFunction_eqOn_rightArm, by simpa using hC0⟩

lemma exists_fderivWithin_detourFunction_bound :
    ∃ C : ℝ, ∀ p ∈ detourDomain, ‖fderivWithin ℝ detourFunction detourDomain p‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_deriv_smoothTransition_bound
  refine ⟨C, fun p hp => ?_⟩
  obtain ⟨L, hL, hnorm⟩ := exists_hasFDerivAt_detourFunction hC hp
  rw [fderivWithin_of_isOpen isOpen_detourDomain hp, hL.fderiv]
  exact hnorm

theorem not_lipschitzOnWith_detourFunction (K : NNReal) :
    ¬ LipschitzOnWith K detourFunction detourDomain := by
  intro hlip
  let ε : ℝ := 1 / (4 * ((K : ℝ) + 1))
  have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by
    dsimp [ε]
    apply (div_lt_one (by positivity : (0 : ℝ) < 4 * ((K : ℝ) + 1))).mpr
    nlinarith
  have hp : ((-ε, 0) : plane) ∈ detourDomain := by
    apply mem_union_left rightShape
    apply mem_union_left bridge
    apply mem_union_left leftArm
    simp only [leftBase, mem_prod, mem_Ioo]
    constructor <;> constructor <;> linarith
  have hq : ((ε, 0) : plane) ∈ detourDomain := by
    apply mem_union_right (leftShape ∪ bridge)
    apply mem_union_left rightArm
    simp only [rightBase, mem_prod, mem_Ioo]
    constructor <;> constructor <;> linarith
  have hpl : ((-ε, 0) : plane) ∈ leftBase := by
    simp only [leftBase, mem_prod, mem_Ioo]
    constructor <;> constructor <;> linarith
  have hqr : ((ε, 0) : plane) ∈ rightBase := by
    simp only [rightBase, mem_prod, mem_Ioo]
    constructor <;> constructor <;> linarith
  have hfp : detourFunction ((-ε, 0) : plane) = 0 :=
    detourFunction_eqOn_leftBase hpl
  have hfq : detourFunction ((ε, 0) : plane) = 1 :=
    detourFunction_eqOn_rightBase hqr
  have hdist : dist ((-ε, 0) : plane) ((ε, 0) : plane) = 2 * ε := by
    simp only [dist_prod_same_right, Real.dist_eq]
    rw [show -ε - ε = -(2 * ε) by ring, abs_neg,
      abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hε)]
  have h := hlip.dist_le_mul ((-ε, 0) : plane) hp ((ε, 0) : plane) hq
  rw [hfp, hfq, hdist] at h
  norm_num [Real.dist_eq] at h
  have hsmall : (K : ℝ) * (2 * ε) < 1 := by
    have heq : (K : ℝ) * (2 * ε) = (K : ℝ) / (2 * ((K : ℝ) + 1)) := by
      dsimp [ε]
      field_simp
      ring
    rw [heq]
    apply (div_lt_one (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1))).mpr
    nlinarith
  exact (not_le_of_gt hsmall) h

/-- The complete geometric obstruction: all hypotheses hold on a bounded, open,
connected set, yet no global Lipschitz constant exists. -/
theorem bounded_derivative_not_lipschitz_detour :
    IsOpen detourDomain ∧ IsConnected detourDomain ∧
      Bornology.IsBounded detourDomain ∧
      ContDiffOn ℝ 1 detourFunction detourDomain ∧
      (∃ C : ℝ, ∀ p ∈ detourDomain,
        ‖fderivWithin ℝ detourFunction detourDomain p‖ ≤ C) ∧
      ∀ K : NNReal, ¬ LipschitzOnWith K detourFunction detourDomain :=
  ⟨isOpen_detourDomain, isConnected_detourDomain, isBounded_detourDomain,
    contDiffOn_detourFunction, exists_fderivWithin_detourFunction_bound,
    not_lipschitzOnWith_detourFunction⟩

end

end CountingOMinimal.Counterexamples

#print axioms CountingOMinimal.Counterexamples.isConnected_detourDomain
#print axioms CountingOMinimal.Counterexamples.exists_deriv_smoothTransition_bound
#print axioms CountingOMinimal.Counterexamples.contDiffOn_detourFunction
#print axioms CountingOMinimal.Counterexamples.exists_fderivWithin_detourFunction_bound
#print axioms CountingOMinimal.Counterexamples.not_lipschitzOnWith_detourFunction
#print axioms CountingOMinimal.Counterexamples.bounded_derivative_not_lipschitz_detour
