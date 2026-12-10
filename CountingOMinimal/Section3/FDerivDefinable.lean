/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §3: definability of the Fréchet derivative in every dimension, and the C¹ locus

Paper context: §5, Proposition 5.6, through `Section3/C1Decomposition.lean`, whose remaining
cell-side input at dimension two is `OpenSubsetContDiffOC S 2`.  This file supplies the
*definability* half of that input in every dimension and reduces the whole input to a single
density statement.

* `definable_hasFDerivAt_graph`, `mem_fderivLocus_pair_iff` — the relation `(x, L) ↦ HasFDerivAt f L x`
  is definable (the derivative is encoded as the vector `l` with `L h = ∑ i, l i * h i`,
  `dotCLM`), together with `definable_fderivLocus`;
* `definable_differentiableAt_locusN`, `definable_fderivCoord_graph`,
  `definable_fderivCoord_apply_graph`, `definable_fderivCoordContinuousLocus` — the
  differentiability locus, the coordinate functions of Mathlib's totalised `fderiv`, and their
  continuity locus are definable, in every `n`;
* `contDiffAt_one_iff_mem_interior_contDiffOneGoodLocus` and `definable_contDiffAt_one_locus` —
  `ContDiffAt ℝ 1 f x` holds exactly on the interior of the "good" locus
  `{x | DifferentiableAt f x} ∩ {x | ContinuousAt (fderivCoord f) x}`, hence **the C¹ locus of a
  definable function is definable**, in every dimension;
* `DenseContDiffOC S n` — the remaining half alone: the C¹ locus of a definable scalar function
  meets every nonempty definable open set.  From it,
  `openSubsetContDiffOC_of_dense : DenseContDiffOC S n → OpenSubsetContDiffOC S n` and
  `dim_nonContDiff_lt_of_dense` (the non-C¹ locus has dimension `< n`);
* `denseContDiffOC_of_piecewiseContDiff` and `openSubsetContDiffOC_one`,
  `dim_nonContDiff_one` — dimension one is unconditional: `OpenSubsetContDiffOC S 1`.

So on the C¹ route the input `OpenSubsetContDiffOC S 2` of `Section3/C1Decomposition.lean` is now
exactly `DenseContDiffOC S 2` — the standard o-minimal statement that the C¹ locus of a definable
function is dense.

Provenance: swarm `smxei0lx1`, member m1 (its run ended before submitting; the results were
verified here independently).  Every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section3.DerivDefinable
import CountingOMinimal.Section3.FamilyContinuity
import CountingOMinimal.Section3.PCStep
import CountingOMinimal.Section3.FibreExtremaK
import CountingOMinimal.Section3.C1Decomposition

open Set Function Filter Topology
open scoped BigOperators

namespace CountingOMinimal
namespace DefinableFDeriv

noncomputable section


/-- The linear functional with the given coordinate vector. -/
def dotLinear {n : ℕ} (l : Space n) : Space n →ₗ[ℝ] ℝ where
  toFun h := ∑ i, l i * h i
  map_add' x y := by
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RingHom.id_apply]
    ring

/-- Every coordinate functional is continuous, since its domain is finite-dimensional. -/
def dotCLM {n : ℕ} (l : Space n) : Space n →L[ℝ] ℝ :=
  (dotLinear l).toContinuousLinearMap

@[simp] theorem dotCLM_apply {n : ℕ} (l h : Space n) :
    dotCLM l h = ∑ i, l i * h i := rfl

/-- Coordinates of a linear functional in the standard basis. -/
def clmCoords {n : ℕ} (L : Space n →L[ℝ] ℝ) : Space n :=
  fun i => L ((Pi.basisFun ℝ (Fin n)) i)

@[simp] theorem dotCLM_clmCoords {n : ℕ} (L : Space n →L[ℝ] ℝ) :
    dotCLM (clmCoords L) = L := by
  ext h
  have hb := congrArg (fun v : Space n => L v) ((Pi.basisFun ℝ (Fin n)).sum_repr h)
  simpa [clmCoords, Pi.basisFun_repr, map_sum, map_smul, smul_eq_mul, mul_comm] using hb

@[simp] theorem clmCoords_dotCLM {n : ℕ} (l : Space n) : clmCoords (dotCLM l) = l := by
  funext i
  simp [clmCoords, Pi.basisFun_apply, Pi.single_apply]

/-- Construction of `dotCLM`, as a continuous linear map in its coefficients. -/
def dotCLMLinearMap {n : ℕ} : Space n →ₗ[ℝ] (Space n →L[ℝ] ℝ) where
  toFun := dotCLM
  map_add' l₁ l₂ := by
    ext h
    simp [dotCLM_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c l := by
    ext h
    simp [dotCLM_apply, Finset.mul_sum, mul_assoc]

/-- `dotCLM` is continuous in its coefficients. -/
def dotCLMMap {n : ℕ} : Space n →L[ℝ] (Space n →L[ℝ] ℝ) :=
  dotCLMLinearMap.toContinuousLinearMap

@[simp] theorem dotCLMMap_apply {n : ℕ} (l : Space n) : dotCLMMap l = dotCLM l := rfl

/-- `clmCoords`, as a continuous linear map. -/
def clmCoordsLinearMap {n : ℕ} : (Space n →L[ℝ] ℝ) →ₗ[ℝ] Space n where
  toFun := clmCoords
  map_add' L₁ L₂ := by
    funext i
    simp [clmCoords]
  map_smul' c L := by
    funext i
    simp [clmCoords]

/-- Coordinate extraction is continuous. -/
def clmCoordsMap {n : ℕ} : (Space n →L[ℝ] ℝ) →L[ℝ] Space n :=
  clmCoordsLinearMap.toContinuousLinearMap

@[simp] theorem clmCoordsMap_apply {n : ℕ} (L : Space n →L[ℝ] ℝ) :
    clmCoordsMap L = clmCoords L := rfl

/-- The coordinate vector of Mathlib's totalized Fréchet derivative. -/
def fderivCoord {n : ℕ} (f : Space n → ℝ) (x : Space n) : Space n :=
  clmCoords (fderiv ℝ f x)

@[simp] theorem dotCLM_fderivCoord {n : ℕ} (f : Space n → ℝ) (x : Space n) :
    dotCLM (fderivCoord f x) = fderiv ℝ f x :=
  dotCLM_clmCoords _

noncomputable section

/-- A first-order description of `r = ‖h‖` in the product (supremum) norm.  The
`r = 0` alternative also handles the empty coordinate type. -/
def IsMaxAbs {n : ℕ} (h : Space n) (r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ i, |h i| ≤ r) ∧ (r = 0 ∨ ∃ i, |h i| = r)

theorem isMaxAbs_iff {n : ℕ} (h : Space n) (r : ℝ) :
    IsMaxAbs h r ↔ r = ‖h‖ := by
  constructor
  · rintro ⟨hr, hupper, hzero | ⟨i, hi⟩⟩
    · apply le_antisymm
      · rw [hzero]
        exact norm_nonneg h
      · exact (pi_norm_le_iff_of_nonneg hr).2 (fun i => by simpa using hupper i)
    · apply le_antisymm
      · rw [← hi]
        simpa using norm_le_pi_norm h i
      · exact (pi_norm_le_iff_of_nonneg hr).2 (fun i => by simpa using hupper i)
  · intro hr
    subst r
    refine ⟨norm_nonneg h, (fun i => by simpa using norm_le_pi_norm h i), ?_⟩
    by_cases hn : n = 0
    · left
      subst n
      simp only [Pi.norm_def]
      simp
    · right
      haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      obtain ⟨i, hi⟩ := (IsGreatest.pi_norm h).1
      exact ⟨i, by simpa using hi⟩

/-! ### Coordinates of a first-order formula for the Fréchet derivative -/

/-- The full space has blocks `x,l,ε,δ,h,y,r,a,b`; the last three scalar
coordinates represent `‖h‖`, `f x`, and `f (x+h)`. -/
abbrev FDerivSpace (n : ℕ) := (n + n) + 1 + 1 + (n + n + 1 + 1 + 1)

def fderivBaseIdx {n : ℕ} (i : Fin (n + n)) : Fin (FDerivSpace n) :=
  Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ i))

def fderivXIdx {n : ℕ} (i : Fin n) : Fin (FDerivSpace n) :=
  fderivBaseIdx (Fin.castAdd n i)

def fderivLIdx {n : ℕ} (i : Fin n) : Fin (FDerivSpace n) :=
  fderivBaseIdx (Fin.natAdd n i)

def fderivEpsIdx {n : ℕ} : Fin (FDerivSpace n) :=
  Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd (n + n) (0 : Fin 1)))

def fderivDeltaIdx {n : ℕ} : Fin (FDerivSpace n) :=
  Fin.castAdd _ (Fin.natAdd (n + n + 1) (0 : Fin 1))

def fderivQIdx {n : ℕ} (i : Fin (n + n + 1 + 1 + 1)) : Fin (FDerivSpace n) :=
  Fin.natAdd _ i

def fderivHIdx {n : ℕ} (i : Fin n) : Fin (FDerivSpace n) :=
  fderivQIdx (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd n i))))

def fderivYIdx {n : ℕ} (i : Fin n) : Fin (FDerivSpace n) :=
  fderivQIdx (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd n i))))

def fderivRIdx {n : ℕ} : Fin (FDerivSpace n) :=
  fderivQIdx (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd (n + n) (0 : Fin 1))))

def fderivAIdx {n : ℕ} : Fin (FDerivSpace n) :=
  fderivQIdx (Fin.castAdd _ (Fin.natAdd (n + n + 1) (0 : Fin 1)))

def fderivBIdx {n : ℕ} : Fin (FDerivSpace n) :=
  fderivQIdx (Fin.natAdd (n + n + 1 + 1) (0 : Fin 1))

/-- Coordinates selecting `(x, f x)` from the full formula space. -/
def fderivFXMap {n : ℕ} : Fin (n + 1) → Fin (FDerivSpace n) :=
  Fin.lastCases fderivAIdx fderivXIdx

/-- Coordinates selecting `(y, f y)` from the full formula space. -/
def fderivFYMap {n : ℕ} : Fin (n + 1) → Fin (FDerivSpace n) :=
  Fin.lastCases fderivBIdx fderivYIdx

/-- A canonical point of the quantifier block `(h,y,r,a,b)`. -/
def fderivQData {n : ℕ} (h y : Space n) (r a b : ℝ) :
    Space (n + n + 1 + 1 + 1) :=
  pair (pair (pair (pair h y) (fun _ : Fin 1 => r)) (fun _ : Fin 1 => a))
    (fun _ : Fin 1 => b)

/-- A canonical point of the full formula space. -/
def fderivData {n : ℕ} (x l h y : Space n) (ε δ r a b : ℝ) : Space (FDerivSpace n) :=
  pair (pair (pair (pair x l) (fun _ : Fin 1 => ε)) (fun _ : Fin 1 => δ))
    (fderivQData h y r a b)

@[simp] theorem fderivData_x {n : ℕ} (x l h y : Space n) (ε δ r a b : ℝ) (i : Fin n) :
    fderivData x l h y ε δ r a b (fderivXIdx i) = x i := by
  simp [fderivData, fderivXIdx, fderivBaseIdx]

@[simp] theorem fderivData_l {n : ℕ} (x l h y : Space n) (ε δ r a b : ℝ) (i : Fin n) :
    fderivData x l h y ε δ r a b (fderivLIdx i) = l i := by
  simp [fderivData, fderivLIdx, fderivBaseIdx]
  simpa only [Fin.natAdd_eq_addNat, pair] using Fin.append_right x l i

@[simp] theorem fderivData_eps {n : ℕ} (x l h y : Space n) (ε δ r a b : ℝ) :
    fderivData x l h y ε δ r a b fderivEpsIdx = ε := by
  simp [fderivData, fderivEpsIdx]

@[simp] theorem fderivData_delta {n : ℕ} (x l h y : Space n) (ε δ r a b : ℝ) :
    fderivData x l h y ε δ r a b fderivDeltaIdx = δ := by
  simp [fderivData, fderivDeltaIdx]

@[simp] theorem fderivData_h {n : ℕ} (x l h y : Space n) (ε δ r a b : ℝ) (i : Fin n) :
    fderivData x l h y ε δ r a b (fderivHIdx i) = h i := by
  simp [fderivData, fderivQData, fderivHIdx, fderivQIdx]

@[simp] theorem fderivData_y {n : ℕ} (x l h y : Space n) (ε δ r a b : ℝ) (i : Fin n) :
    fderivData x l h y ε δ r a b (fderivYIdx i) = y i := by
  simp [fderivData, fderivQData, fderivYIdx, fderivQIdx]
  simpa only [Fin.natAdd_eq_addNat, pair] using Fin.append_right h y i

@[simp] theorem fderivData_r {n : ℕ} (x l h y : Space n) (ε δ r a b : ℝ) :
    fderivData x l h y ε δ r a b fderivRIdx = r := by
  simp [fderivData, fderivQData, fderivRIdx, fderivQIdx]

@[simp] theorem fderivData_a {n : ℕ} (x l h y : Space n) (ε δ r a b : ℝ) :
    fderivData x l h y ε δ r a b fderivAIdx = a := by
  simp [fderivData, fderivQData, fderivAIdx, fderivQIdx]

@[simp] theorem fderivData_b {n : ℕ} (x l h y : Space n) (ε δ r a b : ℝ) :
    fderivData x l h y ε δ r a b fderivBIdx = b := by
  simp [fderivData, fderivQData, fderivBIdx, fderivQIdx]

/-! ### The semialgebraic pieces of the formula -/

theorem coordMap_fderivFXMap {n : ℕ} (p : Space (FDerivSpace n)) :
    coordMap fderivFXMap p = snocPt (fun i => p (fderivXIdx i)) (p fderivAIdx) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [fderivFXMap, coordMap_apply, snocPt]
  · simp [fderivFXMap, coordMap_apply, snocPt]

theorem coordMap_fderivFYMap {n : ℕ} (p : Space (FDerivSpace n)) :
    coordMap fderivFYMap p = snocPt (fun i => p (fderivYIdx i)) (p fderivBIdx) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [fderivFYMap, coordMap_apply, snocPt]
  · simp [fderivFYMap, coordMap_apply, snocPt]

theorem definable_fderivFXGraph (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable (FDerivSpace n) {p | f (fun i => p (fderivXIdx i)) = p fderivAIdx} := by
  have h := definable_coordMap_preimage S fderivFXMap hf
  convert h using 2
  ext p
  simp [graphOn, coordMap_fderivFXMap]

theorem definable_fderivFYGraph (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable (FDerivSpace n) {p | f (fun i => p (fderivYIdx i)) = p fderivBIdx} := by
  have h := definable_coordMap_preimage S fderivFYMap hf
  convert h using 2
  ext p
  simp [graphOn, coordMap_fderivFYMap]

private theorem definable_poly_eq_zero (S : OMinStructure) {N : ℕ}
    (q : MvPolynomial (Fin N) ℝ) : S.Definable N {p | MvPolynomial.eval p q = 0} :=
  S.semialgebraic N (IsSemialgebraic.zero q)

private theorem definable_poly_le_zero (S : OMinStructure) {N : ℕ}
    (q : MvPolynomial (Fin N) ℝ) : S.Definable N {p | MvPolynomial.eval p q ≤ 0} := by
  have h := S.semialgebraic N (IsSemialgebraic.lt (-q))
  have hc := S.definable_compl N h
  convert hc using 2
  ext p
  refine Iff.trans ?_ (Set.mem_compl_iff _ p)
  simp only [Set.mem_ofPred_eq, MvPolynomial.eval_neg]
  change MvPolynomial.eval p q ≤ 0 ↔ ¬ (-MvPolynomial.eval p q < 0)
  constructor <;> intro hp <;> linarith

/-- The coordinate equations for `y = x + h`. -/
def fderivNearSet {n : ℕ} : Set (Space (FDerivSpace n)) :=
  ⋂ i : Fin n, {p | p (fderivYIdx i) = p (fderivXIdx i) + p (fderivHIdx i)}

@[simp] theorem mem_fderivNearSet {n : ℕ} {p : Space (FDerivSpace n)} :
    p ∈ fderivNearSet ↔ ∀ i, p (fderivYIdx i) = p (fderivXIdx i) + p (fderivHIdx i) := by
  simp [fderivNearSet]

theorem definable_fderivNearSet (S : OMinStructure) {n : ℕ} :
    S.Definable (FDerivSpace n) fderivNearSet := by
  apply definable_setOf_forall S
  intro i
  have h := definable_poly_eq_zero S
    (MvPolynomial.X (fderivYIdx i) - MvPolynomial.X (fderivXIdx i) -
      MvPolynomial.X (fderivHIdx i) : MvPolynomial (Fin (FDerivSpace n)) ℝ)
  convert h using 2
  ext p
  simp only [Set.mem_setOf_eq, MvPolynomial.eval_sub, MvPolynomial.eval_X]
  constructor <;> intro hp <;> linarith

private theorem definable_abs_coord_le (S : OMinStructure) {N : ℕ} (i r : Fin N) :
    S.Definable N {p : Space N | |p i| ≤ p r} := by
  have h₁ := definable_poly_le_zero S (MvPolynomial.X i - MvPolynomial.X r)
  have h₂ := definable_poly_le_zero S (-MvPolynomial.X i - MvPolynomial.X r)
  have h := lemma_3_1_i_proof S h₁ h₂
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_neg, MvPolynomial.eval_X]
  change |p i| ≤ p r ↔ ((p i - p r ≤ 0) ∧ (-p i - p r ≤ 0))
  rw [abs_le]
  constructor
  · rintro ⟨h₁', h₂'⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁', h₂'⟩
    exact ⟨by linarith, by linarith⟩

private theorem definable_abs_coord_eq (S : OMinStructure) {N : ℕ} (i r : Fin N) :
    S.Definable N {p : Space N | |p i| = p r} := by
  have h₁ := definable_poly_eq_zero S (MvPolynomial.X i - MvPolynomial.X r)
  have h₂ := definable_poly_eq_zero S (-MvPolynomial.X i - MvPolynomial.X r)
  have h₀ := definable_poly_le_zero S (-MvPolynomial.X r)
  have h := lemma_3_1_i_proof S (S.definable_union N h₁ h₂) h₀
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_neg, MvPolynomial.eval_X]
  change |p i| = p r ↔ (((p i - p r = 0) ∨ (-p i - p r = 0)) ∧ -p r ≤ 0)
  constructor
  · intro hp
    have hr : 0 ≤ p r := by rw [← hp]; exact abs_nonneg (p i)
    have hor := (abs_eq hr).1 hp
    exact ⟨hor.imp (fun heq => by linarith) (fun heq => by linarith), by linarith⟩
  · intro hp
    have hr : 0 ≤ p r := by linarith [hp.2]
    apply (abs_eq hr).2
    exact hp.1.imp (fun heq => by linarith) (fun heq => by linarith)

/-- The first-order sup-norm relation on the full formula space. -/
def fderivMaxSet {n : ℕ} : Set (Space (FDerivSpace n)) :=
  {p | 0 ≤ p fderivRIdx} ∩
    (⋂ i : Fin n, {p | |p (fderivHIdx i)| ≤ p fderivRIdx}) ∩
      ({p | p fderivRIdx = 0} ∪ ⋃ i : Fin n, {p | |p (fderivHIdx i)| = p fderivRIdx})

@[simp] theorem mem_fderivMaxSet {n : ℕ} {p : Space (FDerivSpace n)} :
    p ∈ fderivMaxSet ↔ IsMaxAbs (fun i => p (fderivHIdx i)) (p fderivRIdx) := by
  simp only [fderivMaxSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
    Set.mem_iUnion, Set.mem_setOf_eq, IsMaxAbs]
  tauto

theorem definable_fderivMaxSet (S : OMinStructure) {n : ℕ} :
    S.Definable (FDerivSpace n) fderivMaxSet := by
  unfold fderivMaxSet
  apply lemma_3_1_i_proof S
  · apply lemma_3_1_i_proof S
    · have h := definable_poly_le_zero S (-MvPolynomial.X (fderivRIdx (n := n)))
      convert h using 2
      ext p
      simp only [Set.mem_setOf_eq, MvPolynomial.eval_neg, MvPolynomial.eval_X]
      constructor <;> intro hp <;> linarith
    · exact definable_setOf_forall S _ (fun i =>
        definable_abs_coord_le S (fderivHIdx i) fderivRIdx)
  · apply S.definable_union
    · have h := definable_poly_eq_zero S (MvPolynomial.X (fderivRIdx (n := n)))
      convert h using 2
      ext p
      simp
    · exact definable_iUnion_fintype S (fun i =>
        definable_abs_coord_eq S (fderivHIdx i) fderivRIdx)

/-- The polynomial `∑ lᵢhᵢ` on the full formula space. -/
def fderivDotPoly {n : ℕ} : MvPolynomial (Fin (FDerivSpace n)) ℝ :=
  ∑ i : Fin n, MvPolynomial.X (fderivLIdx i) * MvPolynomial.X (fderivHIdx i)

/-- The polynomial `b-a-∑lᵢhᵢ`. -/
def fderivRemPoly {n : ℕ} : MvPolynomial (Fin (FDerivSpace n)) ℝ :=
  MvPolynomial.X fderivBIdx - MvPolynomial.X fderivAIdx - fderivDotPoly

/-- |`b-a-∑lᵢhᵢ`| `≤ εr`, encoded by two polynomial inequalities. -/
def fderivErrorSet {n : ℕ} : Set (Space (FDerivSpace n)) :=
  {p | MvPolynomial.eval p
      (fderivRemPoly - MvPolynomial.X fderivEpsIdx * MvPolynomial.X fderivRIdx) ≤ 0} ∩
    {p | MvPolynomial.eval p
      (-fderivRemPoly - MvPolynomial.X fderivEpsIdx * MvPolynomial.X fderivRIdx) ≤ 0}

@[simp] theorem mem_fderivErrorSet {n : ℕ} {p : Space (FDerivSpace n)} :
    p ∈ fderivErrorSet ↔
      |p fderivBIdx - p fderivAIdx - ∑ i, p (fderivLIdx i) * p (fderivHIdx i)| ≤
        p fderivEpsIdx * p fderivRIdx := by
  simp only [fderivErrorSet, Set.mem_inter_iff, Set.mem_ofPred_eq, MvPolynomial.eval_sub,
    MvPolynomial.eval_neg, MvPolynomial.eval_mul, MvPolynomial.eval_X, fderivRemPoly,
    fderivDotPoly, map_sum]
  rw [abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

theorem definable_fderivErrorSet (S : OMinStructure) {n : ℕ} :
    S.Definable (FDerivSpace n) fderivErrorSet := by
  exact lemma_3_1_i_proof S (definable_poly_le_zero S _) (definable_poly_le_zero S _)

/-- The hypotheses in the innermost matrix of the derivative formula. -/
def fderivAntecedentSet {n : ℕ} (f : Space n → ℝ) : Set (Space (FDerivSpace n)) :=
  {p | f (fun i => p (fderivXIdx i)) = p fderivAIdx} ∩
    {p | f (fun i => p (fderivYIdx i)) = p fderivBIdx} ∩
      fderivNearSet ∩ fderivMaxSet ∩ {p | p fderivRIdx < p fderivDeltaIdx}

@[simp] theorem mem_fderivAntecedentSet {n : ℕ} {f : Space n → ℝ}
    {p : Space (FDerivSpace n)} :
    p ∈ fderivAntecedentSet f ↔
      f (fun i => p (fderivXIdx i)) = p fderivAIdx ∧
        f (fun i => p (fderivYIdx i)) = p fderivBIdx ∧
          (∀ i, p (fderivYIdx i) = p (fderivXIdx i) + p (fderivHIdx i)) ∧
            IsMaxAbs (fun i => p (fderivHIdx i)) (p fderivRIdx) ∧
              p fderivRIdx < p fderivDeltaIdx := by
  simp only [fderivAntecedentSet, Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_fderivNearSet, mem_fderivMaxSet]
  tauto

/-- The matrix of the derivative formula, as an implication. -/
def fderivBody {n : ℕ} (f : Space n → ℝ) : Set (Space (FDerivSpace n)) :=
  {p | p ∈ fderivAntecedentSet f → p ∈ fderivErrorSet}

@[simp] theorem fderivData_mem_body {n : ℕ} (f : Space n → ℝ)
    (x l h y : Space n) (ε δ r a b : ℝ) :
    fderivData x l h y ε δ r a b ∈ fderivBody f ↔
      ((f x = a ∧ f y = b ∧
          (∀ i, y i = x i + h i) ∧ IsMaxAbs h r ∧ r < δ) →
        |b - a - ∑ i, l i * h i| ≤ ε * r) := by
  simp [fderivBody]

theorem definable_fderivAntecedentSet (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable (FDerivSpace n) (fderivAntecedentSet f) := by
  apply lemma_3_1_i_proof S
  · apply lemma_3_1_i_proof S
    · apply lemma_3_1_i_proof S
      · apply lemma_3_1_i_proof S
        · exact definable_fderivFXGraph S hf
        · exact definable_fderivFYGraph S hf
      · exact definable_fderivNearSet S
    · exact definable_fderivMaxSet S
  · have h := definable_poly_lt S
      (MvPolynomial.X (fderivRIdx (n := n)) - MvPolynomial.X (fderivDeltaIdx (n := n)))
    convert h using 2
    ext p
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X]
    constructor <;> intro hp <;> linarith

theorem definable_fderivBody (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) : S.Definable (FDerivSpace n) (fderivBody f) := by
  have hset : fderivBody f = (fderivAntecedentSet f)ᶜ ∪ fderivErrorSet := by
    ext p
    change (p ∈ fderivAntecedentSet f → p ∈ fderivErrorSet) ↔
      (p ∉ fderivAntecedentSet f ∨ p ∈ fderivErrorSet)
    tauto
  rw [hset]
  exact S.definable_union _ (S.definable_compl _ (definable_fderivAntecedentSet S hf))
    (definable_fderivErrorSet S)

/-- The part of the formula depending on `δ` (including `0 < δ`). -/
def fderivDeltaLocus {n : ℕ} (f : Space n → ℝ) : Set (Space ((n + n) + 1 + 1)) :=
  {p | 0 < p (Fin.natAdd (n + n + 1) (0 : Fin 1)) ∧
    ∀ q : Space (n + n + 1 + 1 + 1), pair p q ∈ fderivBody f}

/-- Existence of `δ` for a fixed `(x,l,ε)`. -/
def fderivEpsilonLocus {n : ℕ} (f : Space n → ℝ) : Set (Space ((n + n) + 1)) :=
  {p | ∃ d : Space 1, pair p d ∈ fderivDeltaLocus f}

/-- For nonpositive `ε` the matrix is irrelevant; for positive `ε` use the previous locus. -/
def fderivOuterLocus {n : ℕ} (f : Space n → ℝ) : Set (Space ((n + n) + 1)) :=
  {p | p (Fin.natAdd (n + n) (0 : Fin 1)) ≤ 0} ∪ fderivEpsilonLocus f

/-- A definable set whose semantical interpretation is the graph of `HasFDerivAt`. -/
def fderivLocus {n : ℕ} (f : Space n → ℝ) : Set (Space (n + n)) :=
  {p | ∀ e : Space 1, pair p e ∈ fderivOuterLocus f}

theorem definable_fderivDeltaLocus (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable ((n + n) + 1 + 1) (fderivDeltaLocus f) := by
  change S.Definable ((n + n) + 1 + 1)
    ({p | 0 < p (Fin.natAdd (n + n + 1) (0 : Fin 1))} ∩
      {p | ∀ q : Space (n + n + 1 + 1 + 1), pair p q ∈ fderivBody f})
  apply lemma_3_1_i_proof S
  · have h := definable_poly_lt S (-MvPolynomial.X (Fin.natAdd (n + n + 1) (0 : Fin 1)))
    convert h using 2
    ext p
    simp only [MvPolynomial.eval_neg, MvPolynomial.eval_X]
    constructor <;> intro hp <;> linarith
  · exact definable_forallBlock S _ (definable_fderivBody S hf)

theorem definable_fderivEpsilonLocus (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable ((n + n) + 1) (fderivEpsilonLocus f) := by
  exact definable_projLast S 1 (definable_fderivDeltaLocus S hf)

theorem definable_fderivOuterLocus (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable ((n + n) + 1) (fderivOuterLocus f) := by
  apply S.definable_union
  · have h := definable_poly_le_zero S (MvPolynomial.X (Fin.natAdd (n + n) (0 : Fin 1)))
    convert h using 2
    ext p
    simp only [MvPolynomial.eval_X]
  · exact definable_fderivEpsilonLocus S hf

/-- **Definability of the Fréchet-derivative relation**, in all dimensions. -/
theorem definable_fderivLocus (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) : S.Definable (n + n) (fderivLocus f) := by
  exact definable_forallBlock S 1 (definable_fderivOuterLocus S hf)

/-- Increments supported on coordinate `i`. -/
def fderivDirectionSet {n : ℕ} (i : Fin n) : Set (Space (FDerivSpace n)) :=
  ⋂ j : Fin n, {p | j = i ∨ p (fderivHIdx j) = 0}

/-- The derivative matrix outside the directed increments is vacuous. -/
def fderivDirectionBody {n : ℕ} (f : Space n → ℝ) (i : Fin n) :
    Set (Space (FDerivSpace n)) := fderivBody f ∪ (fderivDirectionSet i)ᶜ

/-- The restricted derivative locus, with full coordinate vector of candidates. -/
def fderivDirectionDeltaLocus {n : ℕ} (f : Space n → ℝ) (i : Fin n) :
    Set (Space ((n + n) + 1 + 1)) :=
  {p | 0 < p (Fin.natAdd (n + n + 1) (0 : Fin 1)) ∧
    ∀ q : Space (n + n + 1 + 1 + 1), pair p q ∈ fderivDirectionBody f i}

def fderivDirectionEpsilonLocus {n : ℕ} (f : Space n → ℝ) (i : Fin n) :
    Set (Space ((n + n) + 1)) :=
  {p | ∃ d : Space 1, pair p d ∈ fderivDirectionDeltaLocus f i}

def fderivDirectionOuterLocus {n : ℕ} (f : Space n → ℝ) (i : Fin n) :
    Set (Space ((n + n) + 1)) :=
  {p | p (Fin.natAdd (n + n) (0 : Fin 1)) ≤ 0} ∪ fderivDirectionEpsilonLocus f i

def fderivDirectionLocus {n : ℕ} (f : Space n → ℝ) (i : Fin n) : Set (Space (n + n)) :=
  {p | ∀ e : Space 1, pair p e ∈ fderivDirectionOuterLocus f i}

theorem definable_fderivDirectionSet (S : OMinStructure) {n : ℕ} (i : Fin n) :
    S.Definable (FDerivSpace n) (fderivDirectionSet i) := by
  unfold fderivDirectionSet
  apply definable_setOf_forall S
  intro j
  by_cases hj : j = i
  · have hset : {p : Space (FDerivSpace n) | j = i ∨ p (fderivHIdx j) = 0} = univ := by
      ext p
      simp [hj]
    rw [hset]
    exact definable_univ S _
  · have hset : {p : Space (FDerivSpace n) | j = i ∨ p (fderivHIdx j) = 0} =
        {p | p (fderivHIdx j) = 0} := by
      ext p
      simp [hj]
    rw [hset]
    have h := definable_poly_eq_zero S (MvPolynomial.X (fderivHIdx j))
    convert h using 2
    ext p
    simp

theorem definable_fderivDirectionLocus (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (i : Fin n) :
    S.Definable (n + n) (fderivDirectionLocus f i) := by
  have hbody : S.Definable (FDerivSpace n) (fderivDirectionBody f i) :=
    S.definable_union _ (definable_fderivBody S hf)
      (S.definable_compl _ (definable_fderivDirectionSet S i))
  have hdelta : S.Definable ((n + n) + 1 + 1) (fderivDirectionDeltaLocus f i) := by
    change S.Definable ((n + n) + 1 + 1)
      ({p | 0 < p (Fin.natAdd (n + n + 1) (0 : Fin 1))} ∩
        {p | ∀ q : Space (n + n + 1 + 1 + 1), pair p q ∈ fderivDirectionBody f i})
    apply lemma_3_1_i_proof S
    · have h := definable_poly_lt S (-MvPolynomial.X (Fin.natAdd (n + n + 1) (0 : Fin 1)))
      convert h using 2
      ext p
      simp only [MvPolynomial.eval_neg, MvPolynomial.eval_X]
      constructor <;> intro hp <;> linarith
    · exact definable_forallBlock S _ hbody
  have heps : S.Definable ((n + n) + 1) (fderivDirectionEpsilonLocus f i) :=
    definable_projLast S 1 hdelta
  have hout : S.Definable ((n + n) + 1) (fderivDirectionOuterLocus f i) := by
    apply S.definable_union
    · have h := definable_poly_le_zero S (MvPolynomial.X (Fin.natAdd (n + n) (0 : Fin 1)))
      convert h using 2
      ext p
      simp only [MvPolynomial.eval_X]
    · exact heps
  exact definable_forallBlock S 1 hout

/-- An elementary `ε`-`δ` formulation of the Fréchet derivative. -/
def FDerivCondition {n : ℕ} (f : Space n → ℝ) (x l : Space n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : Space n, ‖h‖ < δ →
    |f (x + h) - f x - ∑ i, l i * h i| ≤ ε * ‖h‖

theorem hasFDerivAt_dotCLM_iff {n : ℕ} (f : Space n → ℝ) (x l : Space n) :
    HasFDerivAt f (dotCLM l) x ↔ FDerivCondition f x l := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  constructor
  · intro hf ε hε
    have hev := hf hε
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hbound⟩ := hev
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have hb := hbound (by simpa [dist_zero_right] using hh)
    simpa only [dotCLM_apply, Real.norm_eq_abs] using hb
  · intro hf c hc
    obtain ⟨δ, hδ, hbound⟩ := hf c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun h hh => ?_⟩
    have hn : ‖h‖ < δ := by simpa [dist_zero_right] using hh
    simpa only [dotCLM_apply, Real.norm_eq_abs] using hbound h hn

@[simp] theorem fderivFull_x {n : ℕ} (x l : Space n) (e d : Space 1)
    (q : Space (n + n + 1 + 1 + 1)) (i : Fin n) :
    pair (pair (pair (pair x l) e) d) q (fderivXIdx i) = x i := by
  simp [fderivXIdx, fderivBaseIdx]

@[simp] theorem fderivFull_l {n : ℕ} (x l : Space n) (e d : Space 1)
    (q : Space (n + n + 1 + 1 + 1)) (i : Fin n) :
    pair (pair (pair (pair x l) e) d) q (fderivLIdx i) = l i := by
  simp [fderivLIdx, fderivBaseIdx]
  simpa only [Fin.natAdd_eq_addNat, pair] using Fin.append_right x l i

@[simp] theorem fderivFull_eps {n : ℕ} (x l : Space n) (e d : Space 1)
    (q : Space (n + n + 1 + 1 + 1)) :
    pair (pair (pair (pair x l) e) d) q fderivEpsIdx = e 0 := by
  simp [fderivEpsIdx]

@[simp] theorem fderivFull_delta {n : ℕ} (x l : Space n) (e d : Space 1)
    (q : Space (n + n + 1 + 1 + 1)) :
    pair (pair (pair (pair x l) e) d) q fderivDeltaIdx = d 0 := by
  simp [fderivDeltaIdx]

/-- The derivative condition using only increments supported on one coordinate. -/
def DirectionCondition {n : ℕ} (f : Space n → ℝ) (x l : Space n) (i : Fin n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : Space n,
    (∀ j, j ≠ i → h j = 0) → ‖h‖ < δ →
      |f (x + h) - f x - ∑ j, l j * h j| ≤ ε * ‖h‖

@[simp] theorem mem_fderivDirectionSet_fderivData {n : ℕ}
    (x l h : Space n) (i : Fin n) (y : Space n) (ε δ r a b : ℝ) :
    fderivData x l h y ε δ r a b ∈ fderivDirectionSet i ↔
      ∀ j, j ≠ i → h j = 0 := by
  simp only [fderivDirectionSet, Set.mem_iInter, Set.mem_ofPred_eq, fderivData_h]
  constructor
  · intro h j hji
    rcases h j with hEq | hzero
    · exact (hji hEq).elim
    · exact hzero
  · intro h j
    by_cases hji : j = i
    · exact Or.inl hji
    · exact Or.inr (h j hji)

/-- Semantics of the directed derivative relation. -/
theorem mem_fderivDirectionLocus_pair_iff {n : ℕ} (f : Space n → ℝ)
    (x l : Space n) (i : Fin n) :
    pair x l ∈ fderivDirectionLocus f i ↔ DirectionCondition f x l i := by
  constructor
  · intro hu ε hε
    have ho := hu (fun _ : Fin 1 => ε)
    change (pair (pair x l) (fun _ : Fin 1 => ε)
        (Fin.natAdd (n + n) (0 : Fin 1)) ≤ 0) ∨
      pair (pair x l) (fun _ : Fin 1 => ε) ∈ fderivDirectionEpsilonLocus f i at ho
    have heval : pair (pair x l) (fun _ : Fin 1 => ε)
        (Fin.natAdd (n + n) (0 : Fin 1)) = ε := by simp
    rw [heval] at ho
    have heps : pair (pair x l) (fun _ : Fin 1 => ε) ∈
        fderivDirectionEpsilonLocus f i := ho.resolve_left (by linarith)
    obtain ⟨d, hd⟩ := heps
    let δ := d 0
    have hdeq : d = (fun _ : Fin 1 => δ) := by
      funext i'
      fin_cases i'
      rfl
    rw [hdeq] at hd
    simp only [fderivDirectionDeltaLocus, Set.mem_ofPred_eq] at hd
    have hδpos : 0 < δ := by simpa [fderivDeltaIdx] using hd.1
    refine ⟨δ, hδpos, fun h hsupp hh => ?_⟩
    have hbdir := hd.2 (fderivQData h (x + h) ‖h‖ (f x) (f (x + h)))
    have hs : fderivData x l h (x + h) ε δ ‖h‖ (f x) (f (x + h)) ∈
        fderivDirectionSet i := (mem_fderivDirectionSet_fderivData x l h i _ _ _ _ _ _).2 hsupp
    change fderivData x l h (x + h) ε δ ‖h‖ (f x) (f (x + h)) ∈ fderivDirectionBody f i at hbdir
    rcases hbdir with hb | hbad
    · exact (fderivData_mem_body f x l h (x + h) ε δ ‖h‖ (f x) (f (x + h))).1 hb
        ⟨rfl, rfl, (fun j => by simp), (isMaxAbs_iff h ‖h‖).2 rfl, hh⟩
    · exact (hbad hs).elim
  · intro hf e
    by_cases he : e 0 ≤ 0
    · left
      change pair (pair x l) e (Fin.natAdd (n + n) (0 : Fin 1)) ≤ 0
      simpa using he
    · right
      obtain ⟨δ, hδ, hbound⟩ := hf (e 0) (lt_of_not_ge he)
      refine ⟨(fun _ : Fin 1 => δ), ?_⟩
      change pair (pair (pair x l) e) (fun _ : Fin 1 => δ) ∈ fderivDirectionDeltaLocus f i
      simp only [fderivDirectionDeltaLocus, Set.mem_ofPred_eq]
      refine ⟨by simpa [fderivDeltaIdx] using hδ, fun q => ?_⟩
      let p : Space (FDerivSpace n) :=
        pair (pair (pair (pair x l) e) (fun _ : Fin 1 => δ)) q
      change p ∈ fderivBody f ∪ (fderivDirectionSet i)ᶜ
      by_cases hs : p ∈ fderivDirectionSet i
      · left
        change p ∈ fderivAntecedentSet f → p ∈ fderivErrorSet
        intro hp
        rw [mem_fderivAntecedentSet] at hp
        let H : Space n := fun j => p (fderivHIdx j)
        let Y : Space n := fun j => p (fderivYIdx j)
        let r : ℝ := p fderivRIdx
        have hsupp : ∀ j, j ≠ i → H j = 0 := by
          have hs' : ∀ j, j = i ∨ p (fderivHIdx j) = 0 := by
            simpa only [fderivDirectionSet, Set.mem_iInter, Set.mem_ofPred_eq] using hs
          intro j hji
          rcases hs' j with hEq | hzero
          · exact (hji hEq).elim
          · exact hzero
        have ha : f x = p fderivAIdx := by
          simpa only [H, Y, r, p, fderivFull_x] using hp.1
        have hb : f Y = p fderivBIdx := by
          simpa only [H, Y, r, p] using hp.2.1
        have hnear : ∀ j, Y j = x j + H j := by
          simpa only [H, Y, r, p, fderivFull_x] using hp.2.2.1
        have hmax : IsMaxAbs H r := by
          simpa only [H, Y, r, p] using hp.2.2.2.1
        have hsmall : r < δ := by
          simpa only [H, Y, r, p, fderivFull_delta] using hp.2.2.2.2
        have hY : Y = x + H := by
          funext j
          exact hnear j
        have hr : r = ‖H‖ := (isMaxAbs_iff H r).1 hmax
        have hnorm : ‖H‖ < δ := by rwa [← hr]
        have hmain := hbound H hsupp hnorm
        have hb' : f (x + H) = p fderivBIdx := by rwa [← hY]
        rw [ha, hb', ← hr] at hmain
        rw [mem_fderivErrorSet]
        simpa only [H, Y, r, p, fderivFull_l, fderivFull_eps] using hmain
      · exact Or.inr hs


@[simp] theorem add_single_eq_update {n : ℕ} (x : Space n) (i : Fin n) (k : ℝ) :
    x + Pi.single i k = Function.update x i (x i + k) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.single, hj]

@[simp] theorem sum_single_mul {n : ℕ} (i : Fin n) (a : ℝ) (h : Space n) :
    (∑ j, (Pi.single i a : Space n) j * h j) = a * h i := by
  classical
  simp [Pi.single_apply]

/-- The ordinary directional derivative condition with candidate coordinate `a`. -/
def PartialCondition {n : ℕ} (f : Space n → ℝ) (x : Space n) (i : Fin n) (a : ℝ) : Prop :=
  DirectionCondition f x (Pi.single i a) i

/-- **The directed locus at candidate `a eᵢ` is the ordinary one-variable derivative.** -/
theorem partialCondition_iff_hasDerivAt {n : ℕ} (f : Space n → ℝ)
    (x : Space n) (i : Fin n) (a : ℝ) :
    PartialCondition f x i a ↔ HasDerivAt (fun t => f (Function.update x i t)) a (x i) := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  constructor
  · intro hf c hc
    obtain ⟨δ, hδ, hbound⟩ := hf c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun k hk => ?_⟩
    let h : Space n := Pi.single i k
    have hsupp : ∀ j, j ≠ i → h j = 0 := by
      intro j hji
      simp [h, Pi.single, hji]
    have hnorm : ‖h‖ < δ := by
      dsimp only [h]
      rw [Pi.norm_single, Real.norm_eq_abs]
      simpa [dist_zero_right] using hk
    have hmain := hbound h hsupp hnorm
    simpa [h, Pi.norm_single, Real.norm_eq_abs, mul_comm] using hmain
  · intro hf ε hε
    have hev := hf hε
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hbound⟩ := hev
    refine ⟨δ, hδ, fun h hsupp hh => ?_⟩
    let k := h i
    have heq : h = Pi.single i k := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [k, Pi.single]
      · simp [k, Pi.single, hji, hsupp j hji]
    have hk : |k| < δ := by
      have hle : |h i| ≤ ‖h‖ := by
        simpa using norm_le_pi_norm h i
      exact lt_of_le_of_lt hle hh
    have hb := hbound (by simpa [dist_zero_right] using hk)
    have hmain : |f (x + h) - f x - ∑ j, (Pi.single i a : Space n) j * h j| ≤ ε * ‖h‖ := by
      rw [heq, add_single_eq_update, sum_single_mul, Pi.norm_single, Real.norm_eq_abs]
      simpa [k, mul_comm] using hb
    exact hmain

/-- The map inserting the candidate `a` as the `i`-th coordinate of the derivative vector. -/
def partialBaseMap {n : ℕ} (i : Fin n) (u : Space (n + 1)) : Space (n + n) :=
  pair (init u) (Pi.single i (lastCoord u))

@[simp] theorem partialBaseMap_castAdd {n : ℕ} (i : Fin n) (u : Space (n + 1)) (j : Fin n) :
    partialBaseMap i u (Fin.castAdd n j) = init u j := by
  exact Fin.append_left _ _ _

@[simp] theorem partialBaseMap_natAdd {n : ℕ} (i : Fin n) (u : Space (n + 1)) (j : Fin n) :
    partialBaseMap i u (Fin.natAdd n j) = (Pi.single i (lastCoord u) : Space n) j := by
  exact Fin.append_right _ _ _

@[simp] theorem partialBaseMap_addNat {n : ℕ} (i : Fin n) (u : Space (n + 1)) (j : Fin n) :
    partialBaseMap i u (j.addNat n) = (Pi.single i (lastCoord u) : Space n) j := by
  rw [← Fin.natAdd_eq_addNat]
  exact partialBaseMap_natAdd i u j

/-- Coordinates used in the graph of `partialBaseMap`. -/
def partialInputXIdx {n : ℕ} (j : Fin n) : Fin ((n + 1) + (n + n)) :=
  Fin.castAdd (n + n) (Fin.castAdd 1 j)

def partialInputAIdx {n : ℕ} : Fin ((n + 1) + (n + n)) :=
  Fin.castAdd (n + n) (Fin.natAdd n (0 : Fin 1))

def partialOutputXIdx {n : ℕ} (j : Fin n) : Fin ((n + 1) + (n + n)) :=
  Fin.natAdd (n + 1) (Fin.castAdd n j)

def partialOutputLIdx {n : ℕ} (j : Fin n) : Fin ((n + 1) + (n + n)) :=
  Fin.natAdd (n + 1) (Fin.natAdd n j)

/-- The insertion map is definable; each output coordinate is an input coordinate or zero. -/
theorem dmapOn_partialBaseMap (S : OMinStructure) {n : ℕ} (i : Fin n) :
    DMapOn S univ (partialBaseMap i) := by
  apply dmapOn_univ_of_graphOf
  have hset : graphOf (partialBaseMap i) =
      (⋂ j : Fin n, {q : Space ((n + 1) + (n + n)) |
        q (partialOutputXIdx j) = q (partialInputXIdx j)}) ∩
        (⋂ j : Fin n, if j = i then
          {q : Space ((n + 1) + (n + n)) |
            q (partialOutputLIdx j) = q partialInputAIdx}
        else
          {q : Space ((n + 1) + (n + n)) | q (partialOutputLIdx j) = 0}) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hq
      have heq : snd q = partialBaseMap i (fst q) := hq.symm
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have hc := congrFun heq (Fin.castAdd n j)
        simpa [partialBaseMap, pair, partialOutputXIdx, partialInputXIdx, fst, snd,
          Fin.append_right] using hc
      · by_cases hji : j = i
        · subst j
          simp only [if_pos rfl]
          have hc := congrFun heq (Fin.natAdd n i)
          simpa [partialBaseMap_natAdd, partialOutputLIdx, partialInputAIdx, fst, snd] using hc
        · simp only [if_neg hji]
          have hc := congrFun heq (Fin.natAdd n j)
          simpa [partialBaseMap_natAdd, partialOutputLIdx, partialInputAIdx, Pi.single, hji,
            fst, snd, Fin.append_right] using hc
    · rintro ⟨hx, hl⟩
      funext k
      refine Fin.addCases (m := n) (n := n) ?_ ?_ k
      · intro j
        simpa [partialBaseMap, pair, partialOutputXIdx, partialInputXIdx, fst, snd,
          Fin.append_right] using (hx j).symm
      · intro j
        by_cases hji : j = i
        · subst j
          have hli := hl i
          simp only [if_pos rfl, Set.mem_ofPred_eq] at hli
          simpa [partialBaseMap_natAdd, partialOutputLIdx, partialInputAIdx, fst, snd] using hli.symm
        · have hlj := hl j
          simp only [if_neg hji, Set.mem_ofPred_eq] at hlj
          simpa [partialBaseMap_natAdd, partialOutputLIdx, partialInputAIdx, Pi.single, hji,
            fst, snd, Fin.append_right] using hlj.symm
  rw [hset]
  apply lemma_3_1_i_proof S
  · apply definable_setOf_forall S
    exact fun j => S.definable_eq _ (partialOutputXIdx j) (partialInputXIdx j)
  · apply definable_setOf_forall S
    intro j
    by_cases hji : j = i
    · subst j
      simp only [if_pos rfl]
      exact S.definable_eq _ (partialOutputLIdx i) partialInputAIdx
    · simp only [if_neg hji]
      have h := definable_poly_eq_zero S (MvPolynomial.X (partialOutputLIdx j))
      convert h using 2
      ext q
      simp

/-- The exact graph of the ordinary one-variable derivative along the `i`-th coordinate. -/
theorem definable_hasDerivAt_update_graph (S : OMinStructure) {n : ℕ}
    {f : Space n → ℝ} (hf : S.Definable (n + 1) (graphOn f)) (i : Fin n) :
    S.Definable (n + 1) {u : Space (n + 1) |
      HasDerivAt (fun t => f (Function.update (init u) i t)) (lastCoord u) (init u i)} := by
  have h := definableMap_preimage S (dmapOn_partialBaseMap S i)
    (definable_fderivDirectionLocus S hf i)
  have hset : {u : Space (n + 1) |
      HasDerivAt (fun t => f (Function.update (init u) i t)) (lastCoord u) (init u i)} =
      {u : Space (n + 1) | u ∈ (univ : Set (Space (n + 1))) ∧
        partialBaseMap i u ∈ fderivDirectionLocus f i} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    rw [← partialCondition_iff_hasDerivAt]
    change PartialCondition f (init u) i (lastCoord u) ↔
      pair (init u) (Pi.single i (lastCoord u)) ∈ fderivDirectionLocus f i
    exact (mem_fderivDirectionLocus_pair_iff f (init u) (Pi.single i (lastCoord u)) i).symm
  rw [hset]
  exact h

/-- Semantics of the first-order locus: it is exactly the Fréchet-derivative relation. -/
theorem mem_fderivLocus_pair_iff {n : ℕ} (f : Space n → ℝ) (x l : Space n) :
    pair x l ∈ fderivLocus f ↔ HasFDerivAt f (dotCLM l) x := by
  rw [hasFDerivAt_dotCLM_iff]
  constructor
  · intro hu ε hε
    have ho := hu (fun _ : Fin 1 => ε)
    change (pair (pair x l) (fun _ : Fin 1 => ε)
        (Fin.natAdd (n + n) (0 : Fin 1)) ≤ 0) ∨
      pair (pair x l) (fun _ : Fin 1 => ε) ∈ fderivEpsilonLocus f at ho
    have heval : pair (pair x l) (fun _ : Fin 1 => ε)
        (Fin.natAdd (n + n) (0 : Fin 1)) = ε := by simp
    rw [heval] at ho
    have heps : pair (pair x l) (fun _ : Fin 1 => ε) ∈ fderivEpsilonLocus f :=
      ho.resolve_left (by linarith)
    obtain ⟨d, hd⟩ := heps
    let δ := d 0
    have hdeq : d = (fun _ : Fin 1 => δ) := by
      funext i
      fin_cases i
      rfl
    rw [hdeq] at hd
    simp only [fderivDeltaLocus, Set.mem_ofPred_eq] at hd
    have hδpos : 0 < δ := by simpa [fderivDeltaIdx] using hd.1
    refine ⟨δ, hδpos, fun h hh => ?_⟩
    have hb := hd.2 (fderivQData h (x + h) ‖h‖ (f x) (f (x + h)))
    change fderivData x l h (x + h) ε δ ‖h‖ (f x) (f (x + h)) ∈ fderivBody f at hb
    exact (fderivData_mem_body f x l h (x + h) ε δ ‖h‖ (f x) (f (x + h))).1 hb
      ⟨rfl, rfl, (fun i => by simp), (isMaxAbs_iff h ‖h‖).2 rfl, hh⟩
  · intro hf e
    by_cases he : e 0 ≤ 0
    · left
      change pair (pair x l) e (Fin.natAdd (n + n) (0 : Fin 1)) ≤ 0
      simpa using he
    · right
      obtain ⟨δ, hδ, hbound⟩ := hf (e 0) (lt_of_not_ge he)
      refine ⟨(fun _ : Fin 1 => δ), ?_⟩
      change pair (pair (pair x l) e) (fun _ : Fin 1 => δ) ∈ fderivDeltaLocus f
      simp only [fderivDeltaLocus, Set.mem_ofPred_eq]
      refine ⟨by simpa [fderivDeltaIdx] using hδ, fun q => ?_⟩
      let p : Space (FDerivSpace n) :=
        pair (pair (pair (pair x l) e) (fun _ : Fin 1 => δ)) q
      change p ∈ fderivAntecedentSet f → p ∈ fderivErrorSet
      intro hp
      rw [mem_fderivAntecedentSet] at hp
      let H : Space n := fun i => p (fderivHIdx i)
      let Y : Space n := fun i => p (fderivYIdx i)
      let r : ℝ := p fderivRIdx
      have ha : f x = p fderivAIdx := by
        simpa only [H, Y, r, p, fderivFull_x] using hp.1
      have hb : f Y = p fderivBIdx := by
        simpa only [H, Y, r, p] using hp.2.1
      have hnear : ∀ i, Y i = x i + H i := by
        simpa only [H, Y, r, p, fderivFull_x] using hp.2.2.1
      have hmax : IsMaxAbs H r := by
        simpa only [H, Y, r, p] using hp.2.2.2.1
      have hsmall : r < δ := by
        simpa only [H, Y, r, p, fderivFull_delta] using hp.2.2.2.2
      have hY : Y = x + H := by
        funext i
        exact hnear i
      have hr : r = ‖H‖ := (isMaxAbs_iff H r).1 hmax
      have hnorm : ‖H‖ < δ := by rwa [← hr]
      have hmain := hbound H hnorm
      have hb' : f (x + H) = p fderivBIdx := by rwa [← hY]
      rw [ha, hb', ← hr] at hmain
      rw [mem_fderivErrorSet]
      simpa only [H, Y, r, p, fderivFull_l, fderivFull_eps] using hmain

@[simp] theorem mem_fderivLocus_iff {n : ℕ} {f : Space n → ℝ} {u : Space (n + n)} :
    u ∈ fderivLocus f ↔ HasFDerivAt f (dotCLM (snd u)) (fst u) := by
  let x := fst u
  let l := snd u
  have h := mem_fderivLocus_pair_iff f x l
  have heq : pair x l = u := pair_fst_snd u
  rw [heq] at h
  simpa only [x, l] using h

/-- **The graph of the Fréchet-derivative relation is definable in every dimension.**
The first `n` coordinates are the base point and the last `n` are the coordinates of the
candidate derivative. -/
theorem definable_hasFDerivAt_graph (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable (n + n) {u : Space (n + n) | HasFDerivAt f (dotCLM (snd u)) (fst u)} := by
  have hset : {u : Space (n + n) | HasFDerivAt f (dotCLM (snd u)) (fst u)} =
      fderivLocus f := by
    ext u
    exact mem_fderivLocus_iff.symm
  rw [hset]
  exact definable_fderivLocus S hf

/-- The projected locus on which some coordinate derivative exists. -/
def differentiabilityLocusN {n : ℕ} (f : Space n → ℝ) : Set (Space n) :=
  {x | ∃ l : Space n, pair x l ∈ fderivLocus f}

@[simp] theorem mem_differentiabilityLocusN_iff {n : ℕ} {f : Space n → ℝ} {x : Space n} :
    x ∈ differentiabilityLocusN f ↔ DifferentiableAt ℝ f x := by
  constructor
  · rintro ⟨l, hl⟩
    exact ((mem_fderivLocus_pair_iff f x l).1 hl).differentiableAt
  · intro hd
    refine ⟨fderivCoord f x, (mem_fderivLocus_pair_iff f x _).2 ?_⟩
    rw [dotCLM_fderivCoord]
    exact hd.hasFDerivAt

/-- **Definability of the Fréchet-differentiability locus in every dimension.** -/
theorem definable_differentiableAt_locusN (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable n {x : Space n | DifferentiableAt ℝ f x} := by
  have h := definable_projLast S n (definable_fderivLocus S hf)
  have hset : {x : Space n | DifferentiableAt ℝ f x} = differentiabilityLocusN f := by
    ext x
    exact mem_differentiabilityLocusN_iff.symm
  rw [hset]
  exact h

@[simp] theorem fderivCoord_eq_zero_of_not_differentiableAt {n : ℕ}
    {f : Space n → ℝ} {x : Space n} (hd : ¬ DifferentiableAt ℝ f x) :
    fderivCoord f x = 0 := by
  rw [fderivCoord, fderiv_zero_of_not_differentiableAt hd]
  funext i
  simp [clmCoords]

/-- **The graph of the totalized Fréchet derivative is definable in every dimension.** -/
theorem definable_fderivCoord_graph (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable (n + n) {u : Space (n + n) | snd u = fderivCoord f (fst u)} := by
  have hdiffN := definable_differentiableAt_locusN S hf
  have hdiffNN : S.Definable (n + n) {u : Space (n + n) | DifferentiableAt ℝ f (fst u)} := by
    have h := definable_coordMap_preimage S (Fin.castAdd n) hdiffN
    convert h using 2
    ext u
    rfl
  have hsnd : S.Definable (n + n) {u : Space (n + n) | snd u = 0} := by
    have hset : {u : Space (n + n) | snd u = 0} =
        ⋂ i : Fin n, {u : Space (n + n) | u (Fin.natAdd n i) = 0} := by
      ext u
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hu i
        exact congrFun hu i
      · intro hu
        funext i
        exact hu i
    rw [hset]
    apply definable_setOf_forall S
    intro i
    have h := definable_poly_eq_zero S (MvPolynomial.X (Fin.natAdd n i))
    convert h using 2
    ext u
    simp
  have hset : {u : Space (n + n) | snd u = fderivCoord f (fst u)} =
      fderivLocus f ∪ ({u : Space (n + n) | snd u = 0} ∩
        {u : Space (n + n) | ¬ DifferentiableAt ℝ f (fst u)}) := by
    ext u
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hu
      by_cases hd : DifferentiableAt ℝ f (fst u)
      · left
        rw [mem_fderivLocus_iff]
        have heq : dotCLM (snd u) = fderiv ℝ f (fst u) := by
          rw [hu, dotCLM_fderivCoord]
        rw [heq]
        exact hd.hasFDerivAt
      · exact Or.inr ⟨hu.trans (fderivCoord_eq_zero_of_not_differentiableAt hd), hd⟩
    · rintro (hu | ⟨hu, hd⟩)
      · have hf := mem_fderivLocus_iff.1 hu
        unfold fderivCoord
        rw [hf.fderiv, clmCoords_dotCLM]
      · exact hu.trans (fderivCoord_eq_zero_of_not_differentiableAt hd).symm
  rw [hset]
  exact S.definable_union _ (definable_fderivLocus S hf)
    (lemma_3_1_i_proof S hsnd (S.definable_compl _ hdiffNN))

/-- Reindexing used to project the total derivative graph onto one derivative coordinate. -/
def fderivCoordComponentMap {n : ℕ} : Fin (n + n) → Fin ((n + 1) + n) :=
  Fin.addCases
    (fun j => Fin.castAdd n (Fin.castAdd 1 j))
    (fun j => Fin.natAdd (n + 1) j)

def fderivCoordOutIdx {n : ℕ} : Fin ((n + 1) + n) :=
  Fin.castAdd n (Fin.natAdd n (0 : Fin 1))

def fderivCoordComponentIdx {n : ℕ} (i : Fin n) : Fin ((n + 1) + n) :=
  Fin.natAdd (n + 1) i

/-- Auxiliary graph before eliminating the unused derivative coordinates. -/
def fderivCoordComponentAux {n : ℕ} (f : Space n → ℝ) (i : Fin n) :
    Set (Space ((n + 1) + n)) :=
  {p | coordMap fderivCoordComponentMap p ∈
      {u : Space (n + n) | snd u = fderivCoord f (fst u)}} ∩
    {p | p fderivCoordOutIdx = p (fderivCoordComponentIdx i)}

@[simp] theorem coordMap_fderivCoordComponentMap {n : ℕ}
    (u : Space (n + 1)) (l : Space n) :
    coordMap fderivCoordComponentMap (pair u l) = pair (init u) l := by
  funext j
  refine Fin.addCases (m := n) (n := n) ?_ ?_ j
  · intro k
    simp only [coordMap_apply, fderivCoordComponentMap, Fin.addCases_left,
      pair_apply_castAdd, pair_apply_natAdd, Fin.append_left]
    exact congrArg u (Fin.ext rfl)
  · intro k
    simp only [coordMap_apply, fderivCoordComponentMap, Fin.addCases_right,
      pair_apply_natAdd, Fin.append_right]

theorem definable_fderivCoordComponentAux (S : OMinStructure) {n : ℕ}
    {f : Space n → ℝ} (hf : S.Definable (n + 1) (graphOn f)) (i : Fin n) :
    S.Definable ((n + 1) + n) (fderivCoordComponentAux f i) := by
  exact lemma_3_1_i_proof S
    (definable_coordMap_preimage S fderivCoordComponentMap (definable_fderivCoord_graph S hf))
    (S.definable_eq _ fderivCoordOutIdx (fderivCoordComponentIdx i))

/-- **Each coordinate of the totalized derivative has a definable graph.** -/
theorem definable_fderivCoord_apply_graph (S : OMinStructure) {n : ℕ}
    {f : Space n → ℝ} (hf : S.Definable (n + 1) (graphOn f)) (i : Fin n) :
    S.Definable (n + 1) (graphOn (fun x => fderivCoord f x i)) := by
  have h := definable_projLast S n (definable_fderivCoordComponentAux S hf i)
  have hset : {u : Space (n + 1) | ∃ l : Space n, pair u l ∈ fderivCoordComponentAux f i} =
      graphOn (fun x => fderivCoord f x i) := by
    ext u
    constructor
    · rintro ⟨l, hg, heq⟩
      change coordMap fderivCoordComponentMap (pair u l) ∈
        {v : Space (n + n) | snd v = fderivCoord f (fst v)} at hg
      rw [coordMap_fderivCoordComponentMap] at hg
      have hgl : l = fderivCoord f (init u) := by simpa using hg
      change pair u l fderivCoordOutIdx = pair u l (fderivCoordComponentIdx i) at heq
      have heq' : lastCoord u = l i := by
        simpa [fderivCoordOutIdx, fderivCoordComponentIdx] using heq
      change fderivCoord f (init u) i = lastCoord u
      rw [← hgl, ← heq']
    · intro hu
      change fderivCoord f (init u) i = lastCoord u at hu
      refine ⟨fderivCoord f (init u), ?_, ?_⟩
      · change coordMap fderivCoordComponentMap (pair u (fderivCoord f (init u))) ∈
          {v : Space (n + n) | snd v = fderivCoord f (fst v)}
        rw [coordMap_fderivCoordComponentMap]
        simp
      · simpa [fderivCoordOutIdx, fderivCoordComponentIdx] using hu.symm
  rw [← hset]
  exact h

/-- **Definability of the continuity locus of every totalized derivative coordinate.** -/
theorem definable_continuousAt_fderivCoord_apply_locus (S : OMinStructure) {n : ℕ}
    {f : Space n → ℝ} (hf : S.Definable (n + 1) (graphOn f)) (i : Fin n) :
    S.Definable n {x : Space n | ContinuousAt (fun y => fderivCoord f y i) x} := by
  exact definable_continuousAt_locus (definable_fderivCoord_apply_graph S hf i)

/-- Joint continuity of the derivative in coordinates. -/
def fderivCoordContinuousLocus {n : ℕ} (f : Space n → ℝ) : Set (Space n) :=
  ⋂ i : Fin n, {x : Space n | ContinuousAt (fun y => fderivCoord f y i) x}

@[simp] theorem mem_fderivCoordContinuousLocus_iff {n : ℕ} {f : Space n → ℝ} {x : Space n} :
    x ∈ fderivCoordContinuousLocus f ↔ ContinuousAt (fderivCoord f) x := by
  simp only [fderivCoordContinuousLocus, Set.mem_iInter, Set.mem_ofPred_eq]
  exact continuousAt_pi.symm

/-- **Definability of the joint continuity locus of the derivative in arbitrary finite dimension.** -/
theorem definable_fderivCoordContinuousLocus (S : OMinStructure) {n : ℕ}
    {f : Space n → ℝ} (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable n (fderivCoordContinuousLocus f) := by
  exact definable_setOf_forall S _ (fun i => definable_continuousAt_fderivCoord_apply_locus S hf i)

/-- Points satisfying both pointwise conditions needed for a local $C^1$ chart. -/
def contDiffOneGoodLocus {n : ℕ} (f : Space n → ℝ) : Set (Space n) :=
  {x | DifferentiableAt ℝ f x} ∩ fderivCoordContinuousLocus f

/-- **The local $C^1$ locus is the interior of the differentiability and derivative-continuity
locus.**  This formulation uses coordinates, so no space of continuous linear maps needs to be
quantified over in the o-minimal structure. -/
theorem contDiffAt_one_iff_mem_interior_contDiffOneGoodLocus {n : ℕ}
    (f : Space n → ℝ) (x : Space n) :
    ContDiffAt ℝ 1 f x ↔ x ∈ interior (contDiffOneGoodLocus f) := by
  constructor
  · intro hx
    rcases contDiffAt_one_iff.1 hx with ⟨f', u, hu, hcont, hderiv⟩
    rw [mem_interior_iff_mem_nhds]
    obtain ⟨v, hvu, hvopen, hxv⟩ := mem_nhds_iff.1 hu
    apply Filter.mem_of_superset (hvopen.mem_nhds hxv)
    intro y hyv
    have hyu : y ∈ u := hvu hyv
    refine ⟨(hderiv y hyu).differentiableAt, mem_fderivCoordContinuousLocus_iff.2 ?_⟩
    have huY : u ∈ 𝓝 y := Filter.mem_of_superset (hvopen.mem_nhds hyv) hvu
    have hf' : ContinuousAt f' y := (hcont y hyu).continuousAt huY
    have hc : ContinuousAt (fun z => clmCoords (f' z)) y := by
      simpa only [clmCoordsMap_apply, Function.comp_def] using
        (clmCoordsMap (n := n)).continuous.continuousAt.comp hf'
    apply hc.congr_of_eventuallyEq
    filter_upwards [huY] with z hz
    change fderivCoord f z = clmCoords (f' z)
    rw [fderivCoord, (hderiv z hz).fderiv]
  · intro hx
    rw [mem_interior_iff_mem_nhds] at hx
    apply contDiffAt_one_iff.2
    refine ⟨fun z => dotCLM (fderivCoord f z), contDiffOneGoodLocus f, hx, ?_, ?_⟩
    · intro y hy
      have hyc : ContinuousAt (fderivCoord f) y := mem_fderivCoordContinuousLocus_iff.1 hy.2
      have hc : ContinuousAt (fun z => dotCLM (fderivCoord f z)) y := by
        simpa only [dotCLMMap_apply, Function.comp_def] using
          (dotCLMMap (n := n)).continuous.continuousAt.comp hyc
      exact hc.continuousWithinAt
    · intro y hy
      change HasFDerivAt f (dotCLM (fderivCoord f y)) y
      rw [dotCLM_fderivCoord]
      exact hy.1.hasFDerivAt

/-- **Definability of the exact pointwise $C^1$ locus in arbitrary finite dimension.** -/
theorem definable_contDiffAt_one_locus (S : OMinStructure) {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable n {x : Space n | ContDiffAt ℝ 1 f x} := by
  have hgood : S.Definable n (contDiffOneGoodLocus f) :=
    lemma_3_1_i_proof S (definable_differentiableAt_locusN S hf)
      (definable_fderivCoordContinuousLocus S hf)
  have hset : {x : Space n | ContDiffAt ℝ 1 f x} = interior (contDiffOneGoodLocus f) := by
    ext x
    exact contDiffAt_one_iff_mem_interior_contDiffOneGoodLocus f x
  rw [hset]
  exact definable_interior_set S hgood

/-- The remaining density input for open-cell decomposition. -/
def DenseContDiffOC (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ (f : Space n → ℝ), S.Definable (n + 1) (graphOn f) →
    ∀ U : Set (Space n), S.Definable n U → IsOpen U → U.Nonempty →
      ∃ x ∈ U, ContDiffAt ℝ 1 f x

/-- A finite C¹ cell decomposition supplies the open-set density condition: full-index cells
in its cover are open and dense, and `ContDiffOn` on an open cell gives `ContDiffAt`. -/
theorem denseContDiffOC_of_piecewiseContDiff (S : OMinStructure) {n : ℕ}
    (hpc : PiecewiseContDiff S n) : DenseContDiffOC S n := by
  intro f hf U _hUdef hUopen hUne
  obtain ⟨D, hcell, _hdisj, hcov, hcont⟩ := hpc f hf
  obtain ⟨x, hxU, C, hC, hxC, d, hd, _hdn, hCopen⟩ :=
    exists_mem_open_of_fullCellSet S D hcell hcov hUopen hUne
  exact ⟨x, hxU, (hcont C hC).contDiffAt (hCopen.mem_nhds hxC)⟩

/-- The one-variable C¹ density theorem, from the landed one-variable decomposition. -/
theorem denseContDiffOC_one (S : OMinStructure) : DenseContDiffOC S 1 :=
  denseContDiffOC_of_piecewiseContDiff S (piecewiseContDiff_one (S := S))

/-- The definability half of `OpenSubsetContDiffOC` is unconditional; only density
remains as a separate hypothesis. -/
theorem openSubsetContDiffOC_of_dense (S : OMinStructure) {n : ℕ}
    (hdense : DenseContDiffOC S n) : OpenSubsetContDiffOC S n := by
  intro f hf
  exact ⟨definable_contDiffAt_one_locus S hf, hdense f hf⟩

/-- The complete one-variable open-cell regularity theorem. -/
theorem openSubsetContDiffOC_one (S : OMinStructure) : OpenSubsetContDiffOC S 1 :=
  openSubsetContDiffOC_of_dense S (denseContDiffOC_one S)

/-- **Dimension of the non-$C^1$ locus from open-set density.**  This isolates the remaining
mathematical input without asserting it: if a cell of full index were contained in the bad
locus, it would be a nonempty open set on which density produces a regular point. -/
theorem dim_nonContDiff_lt_of_dense (S : OMinStructure) {n : ℕ}
    (hdense : DenseContDiffOC S n) {f : Space n → ℝ}
    (_hf : S.Definable (n + 1) (graphOn f)) :
    dim S n {x : Space n | ¬ ContDiffAt ℝ 1 f x} < (n : WithBot ℕ) := by
  by_cases hn : n = 0
  · subst n
    have hset : {x : Space 0 | ¬ ContDiffAt ℝ 1 f x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      apply hx
      have hfun : f = (fun _ : Space 0 => f x) := by
        funext y
        exact congrArg f (Subsingleton.elim y x)
      rw [hfun]
      exact contDiffAt_const
    rw [hset, dim_empty]
    exact WithBot.bot_lt_coe 0
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    by_contra hnot
    have hnle : (n : WithBot ℕ) ≤ dim S n {x : Space n | ¬ ContDiffAt ℝ 1 f x} :=
      le_of_not_gt hnot
    have hcell : ∃ C : Set (Space n), IsCell S n C n ∧
        C ⊆ {x : Space n | ¬ ContDiffAt ℝ 1 f x} := by
      by_contra hno
      have hle : dim S n {x : Space n | ¬ ContDiffAt ℝ 1 f x} ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
        rw [dim_le_iff]
        intro C k hC hsub
        have hkn : k ≤ n := IsCell.index_le hC
        have hkne : k ≠ n := by
          intro hkn'
          subst k
          exact hno ⟨C, hC, hsub⟩
        omega
      have hcontra : (n : WithBot ℕ) ≤ ((n - 1 : ℕ) : WithBot ℕ) := hnle.trans hle
      have hcontra' : n ≤ n - 1 := by exact_mod_cast hcontra
      omega
    obtain ⟨C, hC, hsub⟩ := hcell
    rcases isCell_dimension_dichotomy S hC with ⟨hdn, hopen⟩ | ⟨hdn, _⟩
    · obtain ⟨x, hx⟩ := IsCell.nonempty hC
      obtain ⟨y, hyC, hyreg⟩ := hdense f _hf C (IsCell.definable S hC) hopen ⟨x, hx⟩
      exact hsub hyC hyreg
    · omega

/-- The sharp one-variable dimension bound, unconditionally. -/
theorem dim_nonContDiff_one (S : OMinStructure) {f : Space 1 → ℝ}
    (hf : S.Definable 2 (graphOn f)) :
    dim S 1 {x : Space 1 | ¬ ContDiffAt ℝ 1 f x} < (1 : WithBot ℕ) :=
  dim_nonContDiff_lt_of_dense S (denseContDiffOC_one S) hf

end
end

end DefinableFDeriv
end CountingOMinimal

#print axioms CountingOMinimal.DefinableFDeriv.mem_fderivLocus_pair_iff
#print axioms CountingOMinimal.DefinableFDeriv.definable_fderivLocus
#print axioms CountingOMinimal.DefinableFDeriv.definable_hasFDerivAt_graph
#print axioms CountingOMinimal.DefinableFDeriv.definable_differentiableAt_locusN
#print axioms CountingOMinimal.DefinableFDeriv.definable_fderivCoord_graph
#print axioms CountingOMinimal.DefinableFDeriv.dotCLM_clmCoords
#print axioms CountingOMinimal.DefinableFDeriv.definable_fderivCoord_apply_graph
#print axioms CountingOMinimal.DefinableFDeriv.definable_fderivCoordContinuousLocus
#print axioms CountingOMinimal.DefinableFDeriv.contDiffAt_one_iff_mem_interior_contDiffOneGoodLocus
#print axioms CountingOMinimal.DefinableFDeriv.definable_contDiffAt_one_locus
#print axioms CountingOMinimal.DefinableFDeriv.openSubsetContDiffOC_of_dense
#print axioms CountingOMinimal.DefinableFDeriv.dim_nonContDiff_lt_of_dense
#print axioms CountingOMinimal.DefinableFDeriv.denseContDiffOC_of_piecewiseContDiff
#print axioms CountingOMinimal.DefinableFDeriv.openSubsetContDiffOC_one
#print axioms CountingOMinimal.DefinableFDeriv.dim_nonContDiff_one
