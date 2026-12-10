/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §3 tool: definability of the derivative, and one-variable differentiability off a finite set

These are the two base-case inputs a C¹ (or Lipschitz) cell decomposition needs from o-minimality
in dimension one, and they are the reason the one-variable monotonicity theorem
(`Section3/Monotonicity.exists_breakpoints`) is usable for regularity rather than only for
piecewise monotonicity:

* `definable_hasDerivAt_graph`, `definable_differentiableAt_locus`, `definable_deriv_graph` —
  for a definable `f : ℝ → ℝ`, the set of `(x, d)` with `HasDerivAt f d x`, the set of
  differentiability points, and the graph of Mathlib's total `deriv f` are definable.  The route
  is the definable slope graph plus the continuity locus `cont5` of `Section3/VerticalEndpoints`
  and `hasDerivAt_iff_tendsto_slope_zero`; no §5 input is used.
* `finite_nondifferentiableOn_Ioo` — a definable `f : ℝ → ℝ` is differentiable outside a *finite*
  set on every bounded interval.  The bad set is definable (previous item); if it contained an
  interval, `exists_breakpoints` would produce a monotone piece inside it, and a monotone function
  is differentiable at some point of every interval (Mathlib's a.e. differentiability of monotone
  functions, against positive measure).

This file is §3 material (definability of definable functions and their derivatives), stated for
the abstract `OMinStructure`; it is independent of `Section5Sets.lean`/`Section5Area.lean`.
Provenance: swarm `smxdwv9oz`, member m2; every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section3.VerticalEndpoints
import CountingOMinimal.Section3.Peak
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Restrict

open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace CountingOMinimal
namespace DefinableDeriv

noncomputable section

variable (S : OMinStructure)

/-- The extended difference quotient, with the candidate derivative at zero. -/
def slopeFun (f : ℝ → ℝ) (u : Space 2) (h : ℝ) : ℝ :=
  if h = 0 then u 1 else h⁻¹ * (f (u 0 + h) - f (u 0))

/-- Coordinates `(x,l,h,s,u,fx,fu)` making the extended-slope graph first-order. -/
def slopeBig (f : ℝ → ℝ) : Set (Space 7) :=
  ({q : Space 7 | q 4 = q 0 + q 2} ∩ {q : Space 7 | q 5 = f (q 0)} ∩
      {q : Space 7 | q 6 = f (q 4)}) ∩
    (({q : Space 7 | q 2 = 0} ∩ {q : Space 7 | q 3 = q 1}) ∪
      ({q : Space 7 | q 2 ≠ 0} ∩ {q : Space 7 | q 2 * q 3 = q 6 - q 5}))

/-- The graph of the parametrized extended slope, in coordinates `(x,l,h,s)`. -/
def slopeGraph (f : ℝ → ℝ) : Set (Space 4) :=
  {q : Space 4 | ∃ z : Space 3, pair q z ∈ slopeBig f}

private theorem definable_coord_add_eq (i j k : Fin 7) :
    S.Definable 7 {q : Space 7 | q k = q i + q j} := by
  have h := S.semialgebraic 7
    (IsSemialgebraic.zero (MvPolynomial.X i + MvPolynomial.X j - MvPolynomial.X k :
      MvPolynomial (Fin 7) ℝ))
  convert h using 2
  ext q
  simp only [MvPolynomial.eval_add, MvPolynomial.eval_sub, MvPolynomial.eval_X]
  constructor <;> intro hq <;> linarith

private theorem definable_coord_eq_zero (i : Fin 7) :
    S.Definable 7 {q : Space 7 | q i = 0} := by
  have h := S.semialgebraic 7
    (IsSemialgebraic.zero (MvPolynomial.X i : MvPolynomial (Fin 7) ℝ))
  convert h using 2
  ext q
  simp

theorem definable_slopeBig {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 7 (slopeBig f) := by
  unfold slopeBig
  apply lemma_3_1_i_proof S
  · apply lemma_3_1_i_proof S
    · apply lemma_3_1_i_proof S
      · exact definable_coord_add_eq S 0 2 4
      · exact def_graph_at S hf 0 5
    · exact def_graph_at S hf 4 6
  · apply S.definable_union 7
    · exact lemma_3_1_i_proof S (definable_coord_eq_zero S 2) (S.definable_eq 7 3 1)
    · exact lemma_3_1_i_proof S (S.definable_compl 7 (definable_coord_eq_zero S 2))
        (def_coord_mul_eq S 2 3 6 5)

theorem definable_slopeGraph {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 4 (slopeGraph f) := by
  exact definable_projLast S 3 (definable_slopeBig S hf)

@[simp] private theorem pair43_zero (q : Space 4) (z : Space 3) : pair q z 0 = q 0 := by
  have h : (0 : Fin 7) = Fin.castAdd 3 (0 : Fin 4) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_left]

@[simp] private theorem pair43_one (q : Space 4) (z : Space 3) : pair q z 1 = q 1 := by
  have h : (1 : Fin 7) = Fin.castAdd 3 (1 : Fin 4) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_left]

@[simp] private theorem pair43_two (q : Space 4) (z : Space 3) : pair q z 2 = q 2 := by
  have h : (2 : Fin 7) = Fin.castAdd 3 (2 : Fin 4) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_left]

@[simp] private theorem pair43_three (q : Space 4) (z : Space 3) : pair q z 3 = q 3 := by
  have h : (3 : Fin 7) = Fin.castAdd 3 (3 : Fin 4) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_left]

@[simp] private theorem pair43_four (q : Space 4) (z : Space 3) : pair q z 4 = z 0 := by
  have h : (4 : Fin 7) = Fin.natAdd 4 (0 : Fin 3) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_right]

@[simp] private theorem pair43_five (q : Space 4) (z : Space 3) : pair q z 5 = z 1 := by
  have h : (5 : Fin 7) = Fin.natAdd 4 (1 : Fin 3) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_right]

@[simp] private theorem pair43_six (q : Space 4) (z : Space 3) : pair q z 6 = z 2 := by
  have h : (6 : Fin 7) = Fin.natAdd 4 (2 : Fin 3) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_right]

theorem mem_slopeGraph_iff {f : ℝ → ℝ} (q : Space 4) :
    q ∈ slopeGraph f ↔ q 3 = slopeFun f ![q 0, q 1] (q 2) := by
  unfold slopeGraph slopeBig slopeFun
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, pair43_zero,
    pair43_one, pair43_two, pair43_three, pair43_four, pair43_five, pair43_six]
  constructor
  · intro hq
    rcases hq with ⟨z, hz⟩
    have hu : z 0 = q 0 + q 2 := hz.1.1.1
    have hfx : z 1 = f (q 0) := hz.1.1.2
    have hfu : z 2 = f (z 0) := hz.1.2
    have hcase := hz.2
    rcases hcase with hzero | hnonzero
    · have h0 := hzero.1
      have hs := hzero.2
      simp [h0, hs]
    · have h0 := hnonzero.1
      have hs := hnonzero.2
      have heq : f (q 0 + q 2) - f (q 0) = q 2 * q 3 := by
        rw [hs, hfu, hfx, hu]
      simp only [h0, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [heq, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  · intro h
    by_cases h0 : q 2 = 0
    · let z : Space 3 := ![q 0 + q 2, f (q 0), f (q 0 + q 2)]
      refine ⟨z, ⟨⟨?_, ?_⟩, ?_⟩, Or.inl ⟨h0, ?_⟩⟩
      · simp [z]
      · simp [z]
      · simp [z]
      · simpa [slopeFun, h0] using h
    · let z : Space 3 := ![q 0 + q 2, f (q 0), f (q 0 + q 2)]
      refine ⟨z, ⟨⟨?_, ?_⟩, ?_⟩, Or.inr ⟨h0, ?_⟩⟩
      · simp [z]
      · simp [z]
      · simp [z]
      · simp only [h0, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one] at h
        have hs : q 3 = (f (q 0 + q 2) - f (q 0)) / q 2 := by
          simpa only [div_eq_mul_inv, mul_comm] using h
        have hs' := (eq_div_iff h0).1 hs
        simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons]
        rw [mul_comm]
        simpa using hs'

private theorem definable_coord_eq_const4 (i : Fin 4) (c : ℝ) :
    S.Definable 4 {q : Space 4 | q i = c} := by
  have h := S.semialgebraic 4
    (IsSemialgebraic.zero (MvPolynomial.X i - MvPolynomial.C c :
      MvPolynomial (Fin 4) ℝ))
  convert h using 2
  ext q
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]

/-- The fixed-point continuity predicate with `(r,t)=(1,0)`. -/
def fixedSlopeCont (f : ℝ → ℝ) : Set (Space 4) :=
  cont5 2 (slopeGraph f) (-1) ∩ {q : Space 4 | q 2 = 1} ∩ {q : Space 4 | q 3 = 0}

/-- The graph `{(x,l) | HasDerivAt f l x}`. -/
def derivativeGraph (f : ℝ → ℝ) : Set (Space 2) :=
  {u : Space 2 | ∃ z : Space 2, pair u z ∈ fixedSlopeCont f}

/-- The locus where the real function is differentiable. -/
def differentiabilityLocus (f : ℝ → ℝ) : Set (Space 1) :=
  {x : Space 1 | ∃ z : Space 1, pair x z ∈ derivativeGraph f}

theorem definable_fixedSlopeCont {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 4 (fixedSlopeCont f) := by
  exact lemma_3_1_i_proof S
    (lemma_3_1_i_proof S (definable_cont5 (S := S) (definable_slopeGraph S hf) (-1))
      (definable_coord_eq_const4 S 2 1)) (definable_coord_eq_const4 S 3 0)

theorem definable_derivativeGraph {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 2 (derivativeGraph f) := by
  exact definable_projLast S 2 (definable_fixedSlopeCont S hf)

theorem definable_differentiabilityLocus {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 1 (differentiabilityLocus f) := by
  exact definable_projLast S 1 (definable_derivativeGraph S hf)

private theorem pair_u_rt (u : Space 2) (r t : ℝ) :
    pair u ![r, t] = snocPt (snocPt u r) t := by
  funext i
  fin_cases i <;> rfl

private theorem vec_two_self (u : Space 2) : ![u 0, u 1] = u := by
  funext i
  fin_cases i <;> rfl

@[simp] private theorem slopePt_zero (u : Space 2) (h s : ℝ) :
    snocPt (snocPt u h) s 0 = u 0 := rfl
@[simp] private theorem slopePt_one (u : Space 2) (h s : ℝ) :
    snocPt (snocPt u h) s 1 = u 1 := rfl
@[simp] private theorem slopePt_two (u : Space 2) (h s : ℝ) :
    snocPt (snocPt u h) s 2 = h := rfl
@[simp] private theorem slopePt_three (u : Space 2) (h s : ℝ) :
    snocPt (snocPt u h) s 3 = s := rfl

private theorem mem_slopeGraph_snoc {f : ℝ → ℝ} (u : Space 2) (h s : ℝ) :
    snocPt (snocPt u h) s ∈ slopeGraph f ↔ s = slopeFun f u h := by
  rw [mem_slopeGraph_iff]
  simp only [slopePt_zero, slopePt_one, slopePt_two, slopePt_three, vec_two_self]

private theorem real_dist_lt_iff {a b e : ℝ} :
    dist a b < e ↔ a - b < e ∧ b - a < e := by
  rw [Real.dist_eq, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem mem_cont5_fixedSlope_iff {f : ℝ → ℝ} (u : Space 2) :
    pair u ![1, 0] ∈ cont5 2 (slopeGraph f) (-1) ↔
      ContinuousAt (slopeFun f u) 0 := by
  have hchain : pair u ![1, 0] ∈ cont5 2 (slopeGraph f) (-1) ↔
      ∀ e : ℝ, ∃ d : ℝ, ∀ h s s' : ℝ,
        nest6 (snocPt u 1) 0 e d h s s' ∈ contBody 2 (slopeGraph f) (-1) := by
    rw [pair_u_rt]
    simp only [mem_cont5, mem_cont4, mem_cont3, mem_cont2, mem_cont1]
    exact Iff.rfl
  rw [hchain]
  simp only [mem_contBody_nest6, init_snocPt, lastCoord_snocPt]
  norm_num
  rw [Metric.continuousAt_iff]
  simp only [real_dist_lt_iff, sub_zero]
  constructor
  · intro hc e he
    obtain ⟨d, hb⟩ := hc e
    have hd : 0 < d := (hb 0 (slopeFun f u 0) (slopeFun f u 0) he).1
    refine ⟨min d (1 / 2), lt_min hd (by norm_num), ?_⟩
    intro h hh
    have hbh := hb h (slopeFun f u 0) (slopeFun f u h) he
    have hd' : h < d := lt_of_lt_of_le hh.1 (min_le_left d (1 / 2 : ℝ))
    have hdn : -h < d := by
      have hm := min_le_left d (1 / 2 : ℝ)
      linarith [hh.2]
    have hlo : -1 < h := by
      have hm := min_le_right d (1 / 2 : ℝ)
      linarith [hh.2]
    have hhi : h < 1 := by
      have hm := min_le_right d (1 / 2 : ℝ)
      linarith [hh.1]
    exact hbh.2 hlo hhi ((mem_slopeGraph_snoc (f := f) u 0 _).2 rfl)
      ((mem_slopeGraph_snoc (f := f) u h _).2 rfl) hd' hdn
  · intro hc e
    by_cases he : 0 < e
    · obtain ⟨δ, hδ, hbound⟩ := hc e he
      refine ⟨min δ (1 / 2), ?_⟩
      intro h s s' he'
      refine ⟨lt_min hδ (by norm_num), ?_⟩
      intro hlo hhi hg0 hgh hhd hdn
      have hs : s = slopeFun f u 0 := (mem_slopeGraph_snoc (f := f) u 0 s).1 hg0
      have hs' : s' = slopeFun f u h := (mem_slopeGraph_snoc (f := f) u h s').1 hgh
      subst s
      subst s'
      apply hbound
      refine ⟨lt_of_lt_of_le hhd (min_le_left δ (1 / 2 : ℝ)), ?_⟩
      have hm := min_le_left δ (1 / 2 : ℝ)
      linarith [hdn]
    · refine ⟨1, ?_⟩
      intro h s s' he'
      exact (he he').elim

theorem continuousAt_slopeFun_iff {f : ℝ → ℝ} (u : Space 2) :
    ContinuousAt (slopeFun f u) 0 ↔ HasDerivAt f (u 1) (u 0) := by
  let g : ℝ → ℝ := fun h => h⁻¹ • (f (u 0 + h) - f (u 0))
  have heq : slopeFun f u = Function.update g 0 (u 1) := by
    funext h
    by_cases hh : h = 0
    · subst h
      simp [slopeFun, g]
    · simp [slopeFun, g, hh, smul_eq_mul]
  rw [heq, continuousAt_update_same]
  exact hasDerivAt_iff_tendsto_slope_zero.symm

private theorem pair22_zero (u z : Space 2) : pair u z 0 = u 0 := by
  have h : (0 : Fin 4) = Fin.castAdd 2 (0 : Fin 2) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_left]

private theorem pair22_one (u z : Space 2) : pair u z 1 = u 1 := by
  have h : (1 : Fin 4) = Fin.castAdd 2 (1 : Fin 2) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_left]

private theorem pair22_two (u z : Space 2) : pair u z 2 = z 0 := by
  have h : (2 : Fin 4) = Fin.natAdd 2 (0 : Fin 2) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_right]

private theorem pair22_three (u z : Space 2) : pair u z 3 = z 1 := by
  have h : (3 : Fin 4) = Fin.natAdd 2 (1 : Fin 2) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_right]

private theorem pair11_zero (u z : Space 1) : pair u z 0 = u 0 := by
  have h : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_left]

private theorem pair11_one (u z : Space 1) : pair u z 1 = z 0 := by
  have h : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_right]

 theorem mem_derivativeGraph_iff {f : ℝ → ℝ} (u : Space 2) :
    u ∈ derivativeGraph f ↔ HasDerivAt f (u 1) (u 0) := by
  unfold derivativeGraph fixedSlopeCont
  constructor
  · rintro ⟨z, hz⟩
    have hc := hz.1.1
    have hz0 : z 0 = 1 := by
      have h := hz.1.2
      change pair u z 2 = 1 at h
      rw [pair22_two] at h
      exact h
    have hz1 : z 1 = 0 := by
      have h := hz.2
      change pair u z 3 = 0 at h
      rw [pair22_three] at h
      exact h
    have hzeq : z = ![1, 0] := by
      funext i
      fin_cases i
      · exact hz0
      · exact hz1
    rw [hzeq] at hc
    exact continuousAt_slopeFun_iff u |>.1 ((mem_cont5_fixedSlope_iff (f := f) u).1 hc)
  · intro hu
    refine ⟨![1, 0], ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact (mem_cont5_fixedSlope_iff (f := f) u).2 ((continuousAt_slopeFun_iff u).2 hu)
    · change pair u ![1, 0] 2 = 1
      rw [pair22_two]
      rfl
    · change pair u ![1, 0] 3 = 0
      rw [pair22_three]
      rfl

 theorem mem_differentiabilityLocus_iff {f : ℝ → ℝ} (x : Space 1) :
    x ∈ differentiabilityLocus f ↔ DifferentiableAt ℝ f (x 0) := by
  unfold differentiabilityLocus
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_derivativeGraph_iff, pair11_one, pair11_zero] at hz
    exact hz.differentiableAt
  · intro hx
    refine ⟨fun _ : Fin 1 => deriv f (x 0), ?_⟩
    rw [mem_derivativeGraph_iff, pair11_one, pair11_zero]
    exact hasDerivAt_deriv_iff.mpr hx

 theorem definable_hasDerivAt_graph {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 2 {u : Space 2 | HasDerivAt f (u 1) (u 0)} := by
  have h := definable_derivativeGraph S hf
  rw [show {u : Space 2 | HasDerivAt f (u 1) (u 0)} = derivativeGraph f from by
    ext u
    exact (mem_derivativeGraph_iff u).symm]
  exact h

 theorem definable_differentiableAt_locus {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 1 {x : Space 1 | DifferentiableAt ℝ f (x 0)} := by
  have h := definable_differentiabilityLocus S hf
  rw [show {x : Space 1 | DifferentiableAt ℝ f (x 0)} = differentiabilityLocus f from by
    ext x
    exact (mem_differentiabilityLocus_iff x).symm]
  exact h

private theorem definable_coord_eq_zero2 (i : Fin 2) :
    S.Definable 2 {q : Space 2 | q i = 0} := by
  have h := S.semialgebraic 2
    (IsSemialgebraic.zero (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ))
  convert h using 2
  ext q
  simp

/-- The graph of Mathlib's total `deriv` function is definable as soon as `f` is. -/
theorem definable_deriv_graph {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 2 {u : Space 2 | u 1 = deriv f (u 0)} := by
  let e : Fin 1 → Fin 2 := fun _ => 0
  have hdiff : S.Definable 1 {u : Space 1 | DifferentiableAt ℝ f (u 0)} :=
    definable_differentiableAt_locus S hf
  have hdiff2 : S.Definable 2 {u : Space 2 | DifferentiableAt ℝ f (u 0)} := by
    have h := definable_coordMap_preimage S e hdiff
    convert h using 2
    ext u
    change DifferentiableAt ℝ f (u 0) ↔ DifferentiableAt ℝ f ((coordMap e u) 0)
    simp only [coordMap_apply, e]
  have hbad : S.Definable 2 {u : Space 2 | u 1 = 0 ∧ ¬ DifferentiableAt ℝ f (u 0)} := by
    change S.Definable 2 ({u : Space 2 | u 1 = 0} ∩ {u : Space 2 | ¬ DifferentiableAt ℝ f (u 0)})
    exact lemma_3_1_i_proof S (definable_coord_eq_zero2 S 1) (S.definable_compl 2 hdiff2)
  have hgood := definable_hasDerivAt_graph S hf
  have hset : {u : Space 2 | u 1 = deriv f (u 0)} =
      {u : Space 2 | HasDerivAt f (u 1) (u 0)} ∪
      {u : Space 2 | u 1 = 0 ∧ ¬ DifferentiableAt ℝ f (u 0)} := by
    ext u
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro hu
      by_cases hd : DifferentiableAt ℝ f (u 0)
      · exact Or.inl (by rw [hu]; exact hasDerivAt_deriv_iff.mpr hd)
      · have hz : u 1 = 0 := hu.trans (deriv_zero_of_not_differentiableAt hd)
        exact Or.inr ⟨hz, hd⟩
    · intro hu
      rcases hu with hu | ⟨hu, hd⟩
      · exact hu.deriv.symm
      · exact hu.trans (deriv_zero_of_not_differentiableAt hd).symm
  rw [hset]
  exact S.definable_union 2 hgood hbad

private theorem exists_differentiableAt_of_monotoneOn_Ioo {f : ℝ → ℝ} {c d : ℝ}
    (hcd : c < d) (hm : MonotoneOn f (Ioo c d)) :
    ∃ x ∈ Ioo c d, DifferentiableAt ℝ f x := by
  have hpos : volume (Ioo c d) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hcd)
  have hdiff := hm.ae_differentiableWithinAt measurableSet_Ioo
  obtain ⟨x, hxK, hx⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hpos hdiff
  exact ⟨x, hxK, hx.differentiableAt (Ioo_mem_nhds hxK.1 hxK.2)⟩

private theorem exists_differentiableAt_of_antitoneOn_Ioo {f : ℝ → ℝ} {c d : ℝ}
    (hcd : c < d) (hm : AntitoneOn f (Ioo c d)) :
    ∃ x ∈ Ioo c d, DifferentiableAt ℝ f x := by
  have hneg : MonotoneOn (fun x => -f x) (Ioo c d) := by
    intro x hx y hy hxy
    exact neg_le_neg (hm hx hy hxy)
  obtain ⟨x, hx, hd⟩ := exists_differentiableAt_of_monotoneOn_Ioo hcd hneg
  exact ⟨x, hx, by simpa using hd.neg⟩

/-- A definable real function is differentiable outside a finite set on every bounded interval. -/
theorem finite_nondifferentiableOn_Ioo {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (_hab : a < b) :
    {x : ℝ | x ∈ Ioo a b ∧ ¬ DifferentiableAt ℝ f x}.Finite := by
  have hbad : S.Definable 1 {x : Space 1 | ¬ DifferentiableAt ℝ f (x 0)} := by
    have h := S.definable_compl 1 (definable_differentiableAt_locus S hf)
    convert h using 2
  have hI : S.Definable 1 {x : Space 1 | a < x 0 ∧ x 0 < b} :=
    lemma_3_1_i_proof S (def_coord_const_lt S (n := 1) a 0)
      (def_coord_lt_const S (n := 1) 0 b)
  have hA : S.Definable 1 {x : Space 1 | x 0 ∈
      {x : ℝ | x ∈ Ioo a b ∧ ¬ DifferentiableAt ℝ f x}} := by
    exact lemma_3_1_i_proof S hI hbad
  refine definable_finite_of_no_interval S hA ?_
  intro u v huv hsub
  obtain ⟨F, _hF, hpieces⟩ := exists_breakpoints S hf huv
  obtain ⟨c, d, huc, hcd, hdv, havoid⟩ := exists_Ioo_avoid F.finite_toSet huv
  have havoid' : ∀ z ∈ F, ¬ (c < z ∧ z < d) := by
    intro z hzF hz
    have hz' : z ∈ Ioo c d ∩ (F : Set ℝ) := ⟨hz, hzF⟩
    rw [havoid] at hz'
    exact hz'
  have hp := hpieces c d huc.le hcd hdv.le havoid'
  have hKsub : Ioo c d ⊆ {x : ℝ | x ∈ Ioo a b ∧ ¬ DifferentiableAt ℝ f x} := by
    intro x hx
    exact hsub ⟨huc.trans hx.1, hx.2.trans hdv⟩
  obtain ⟨x, hx, hdiff⟩ : ∃ x ∈ Ioo c d, DifferentiableAt ℝ f x := by
    rcases hp.2 with hconst | hmono | hanti
    · let x : ℝ := (c + d) / 2
      have hx : x ∈ Ioo c d := by constructor <;> dsimp [x] <;> linarith
      refine ⟨x, hx, ?_⟩
      have heq : f =ᶠ[nhds x] (fun _ => f x) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hconst y hy x hx
      exact (differentiableAt_const (c := f x)).congr_of_eventuallyEq heq
    · exact exists_differentiableAt_of_monotoneOn_Ioo hcd hmono.monotoneOn
    · exact exists_differentiableAt_of_antitoneOn_Ioo hcd hanti.antitoneOn
  have hnot := (hKsub hx).2
  exact hnot hdiff

#print axioms CountingOMinimal.DefinableDeriv.definable_slopeGraph
#print axioms CountingOMinimal.DefinableDeriv.mem_cont5_fixedSlope_iff
#print axioms CountingOMinimal.DefinableDeriv.mem_derivativeGraph_iff
#print axioms CountingOMinimal.DefinableDeriv.mem_differentiabilityLocus_iff
#print axioms CountingOMinimal.DefinableDeriv.definable_hasDerivAt_graph
#print axioms CountingOMinimal.DefinableDeriv.definable_differentiableAt_locus
#print axioms CountingOMinimal.DefinableDeriv.definable_deriv_graph
#print axioms CountingOMinimal.DefinableDeriv.finite_nondifferentiableOn_Ioo

end
end DefinableDeriv
end CountingOMinimal
