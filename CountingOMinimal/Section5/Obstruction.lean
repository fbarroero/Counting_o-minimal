/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: a machine-checked obstruction for derivative-free rectifiability

Paper context: §5, Proposition 5.6 and the reduction in `Section5/Reduction.lean`.

The graph of `(x,t) ↦ √x` over the bounded open square `(0,1)²` is bounded, continuous,
semialgebraic — hence definable in **every** o-minimal structure of this development — and its
vertical slices are constant, so they are monotone.  Nevertheless `√x` is not Lipschitz on
`(0,1)` for any constant (test points `r²` and `(r/2)²`).

Consequence for the §5 programme: the hypothesis "the defining function is horizontally
Lipschitz" cannot be dropped from the monotone-slab engine, and vertical monotonicity alone does
not supply it.  The example does *not* refute rectifiability of the square-root graph — that
graph is rectifiable — it refutes only the tempting shortcut, which is why the missing input in
`Section5/Reduction.lean` is genuine horizontal regularity and not a technicality.

Provenance: swarm `smxdwv9oz`, member m4.
-/
import CountingOMinimal.Section3.Param

open Set Function Metric Bornology
open scoped NNReal ENNReal

namespace CountingOMinimal
namespace MonotoneGraph

noncomputable section


/-- The square root is not Lipschitz on the open unit interval.  The two test
points are `r^2` and `(r/2)^2`, with `r = 1/(2(K+1))`. -/
theorem not_lipschitzOnWith_sqrt (K : NNReal) :
    ¬ LipschitzOnWith K Real.sqrt (Ioo 0 1) := by
  intro h
  let r : ℝ := (2 * ((K : ℝ) + 1))⁻¹
  have hK : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr1 : r ≤ 1 / 2 := by
    dsimp [r]
    rw [inv_le_comm₀ (by positivity : (0 : ℝ) < 2 * ((K : ℝ) + 1)) (by norm_num)]
    nlinarith
  let x : ℝ := r ^ 2
  let y : ℝ := (r / 2) ^ 2
  have hx : x ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [x]; positivity
    · dsimp [x]; nlinarith
  have hy : y ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [y]; positivity
    · have hx1 := hx.2
      have hxy : y ≤ x := by dsimp [x, y]; nlinarith
      exact lt_of_le_of_lt hxy hx1
  have hlip := h.dist_le_mul x hx y hy
  have hsqrtx : Real.sqrt x = r := Real.sqrt_sq hr.le
  have hsqrty : Real.sqrt y = r / 2 := Real.sqrt_sq (by positivity)
  have hdiff1 : 0 ≤ r - r / 2 := by linarith
  have hdiff2 : 0 ≤ x - y := by dsimp [x, y]; nlinarith
  rw [Real.dist_eq, Real.dist_eq, hsqrtx, hsqrty, abs_of_nonneg hdiff1,
    abs_of_nonneg hdiff2] at hlip
  have hcancel : (1 / 2 : ℝ) ≤ (K : ℝ) * (3 * r / 4) := by
    apply le_of_mul_le_mul_left (a := r) ?_ hr
    calc
      r * (1 / 2 : ℝ) = r - r / 2 := by ring
      _ ≤ (K : ℝ) * (x - y) := hlip
      _ = r * ((K : ℝ) * (3 * r / 4)) := by dsimp [x, y]; ring
  dsimp [r] at hcancel
  field_simp at hcancel
  nlinarith

/-- A bounded continuous function, constant in the vertical variable, for which the
horizontal-Lipschitz hypothesis of the monotone graph theorem fails for every K. -/
theorem exists_bounded_continuous_vertical_constant_not_horizontal_lipschitz :
    ∃ U : Set ℝ, ∃ f : ℝ → ℝ → ℝ,
      Bornology.IsBounded U ∧ Continuous (Function.uncurry f) ∧
      (∀ x ∈ U, MonotoneOn (f x) (Ioo 0 1)) ∧
      (∀ x ∈ U, ∀ t ∈ Ioo (0 : ℝ) 1, |f x t| ≤ 1) ∧
      ∀ K : NNReal, ∃ x ∈ U, ∃ y ∈ U, ∃ t ∈ Ioo (0 : ℝ) 1,
        (K : ℝ) * dist x y < dist (f x t) (f y t) := by
  refine ⟨Ioo 0 1, fun x _ => Real.sqrt x, Metric.isBounded_Ioo 0 1,
    Real.continuous_sqrt.comp continuous_fst, ?_, ?_, ?_⟩
  · intro x hx
    exact monotoneOn_const
  · intro x hx t ht
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr hx.2.le
  · intro K
    by_contra! h
    exact not_lipschitzOnWith_sqrt K (LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
      have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
      exact h x hx y hy (1 / 2) ht))

/-- The graph of `(x,t) ↦ √x` over the bounded open square `(0,1)^2`. -/
def sqrtGraph : Set (Space 3) :=
  {q | 0 < q 0 ∧ q 0 < 1 ∧ 0 < q 1 ∧ q 1 < 1 ∧ 0 ≤ q 2 ∧ q 2 = Real.sqrt (q 0)}

/-- A visibly semialgebraic presentation of the same graph. -/
def sqrtGraphAlgebraic : Set (Space 3) :=
  {q | 0 < q 0 ∧ q 0 < 1 ∧ 0 < q 1 ∧ q 1 < 1 ∧ 0 ≤ q 2 ∧ q 2 ^ 2 = q 0}

private lemma semialgebraic_inter {n : ℕ} {A B : Set (Space n)}
    (hA : IsSemialgebraic n A) (hB : IsSemialgebraic n B) :
    IsSemialgebraic n (A ∩ B) := by
  rw [show A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ by ext; simp]
  exact IsSemialgebraic.compl (IsSemialgebraic.union hA.compl hB.compl)

lemma isSemialgebraic_sqrtGraphAlgebraic : IsSemialgebraic 3 sqrtGraphAlgebraic := by
  have h0 : IsSemialgebraic 3 {q : Space 3 | 0 < q 0} := by
    simpa using (IsSemialgebraic.lt (-MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ))
  have h1 : IsSemialgebraic 3 {q : Space 3 | q 0 < 1} := by
    convert (IsSemialgebraic.lt
      (MvPolynomial.X (0 : Fin 3) - MvPolynomial.C 1 : MvPolynomial (Fin 3) ℝ)) using 1
    ext q
    simp [sub_lt_zero]
  have h2 : IsSemialgebraic 3 {q : Space 3 | 0 < q 1} := by
    simpa using (IsSemialgebraic.lt (-MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ))
  have h3 : IsSemialgebraic 3 {q : Space 3 | q 1 < 1} := by
    convert (IsSemialgebraic.lt
      (MvPolynomial.X (1 : Fin 3) - MvPolynomial.C 1 : MvPolynomial (Fin 3) ℝ)) using 1
    ext q
    simp [sub_lt_zero]
  have h4 : IsSemialgebraic 3 {q : Space 3 | 0 ≤ q 2} := by
    convert (IsSemialgebraic.compl
      (IsSemialgebraic.lt (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℝ))) using 1
    ext q
    simp
  have h5 : IsSemialgebraic 3 {q : Space 3 | q 2 ^ 2 = q 0} := by
    convert (IsSemialgebraic.zero
      (MvPolynomial.X (2 : Fin 3) ^ 2 - MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ)) using 1
    ext q
    simp [sub_eq_zero]
  exact semialgebraic_inter h0 (semialgebraic_inter h1 (semialgebraic_inter h2
    (semialgebraic_inter h3 (semialgebraic_inter h4 h5))))

lemma sqrtGraph_eq_algebraic : sqrtGraph = sqrtGraphAlgebraic := by
  ext q
  simp only [sqrtGraph, sqrtGraphAlgebraic, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    refine ⟨h0, h1, h2, h3, h4, ?_⟩
    rw [h5, Real.sq_sqrt h0.le]
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    refine ⟨h0, h1, h2, h3, h4, ?_⟩
    apply (sq_eq_sq₀ h4 (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt h0.le]
    exact h5

lemma isSemialgebraic_sqrtGraph : IsSemialgebraic 3 sqrtGraph := by
  rw [sqrtGraph_eq_algebraic]
  exact isSemialgebraic_sqrtGraphAlgebraic

/-- In particular the square-root counterexample is definable in every abstract
structure in the repository, not merely continuous and bounded. -/
theorem definable_sqrtGraph (S : OMinStructure) : S.Definable 3 sqrtGraph :=
  S.semialgebraic 3 isSemialgebraic_sqrtGraph

end

end MonotoneGraph

end CountingOMinimal

#print axioms CountingOMinimal.MonotoneGraph.not_lipschitzOnWith_sqrt
#print axioms CountingOMinimal.MonotoneGraph.exists_bounded_continuous_vertical_constant_not_horizontal_lipschitz
#print axioms CountingOMinimal.MonotoneGraph.isSemialgebraic_sqrtGraph
#print axioms CountingOMinimal.MonotoneGraph.definable_sqrtGraph
