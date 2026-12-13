/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: finite tensor-separable surfaces are finitely 2-rectifiable

Paper context: §5, Proposition 5.6, through `Ruled.boundedCellTwoFiniteRectification_of_graph`.
This file generalises both the additive (`Extras/Supplements/Section5/SeparableSurfaces.lean`) and the product
(`Extras/Supplements/Section5/SurfaceOperations.lean`) families at once:

* `Tensor.finiteJRectification_tensorGraph_of_definable` — for a finite family of definable one
  variable functions `f i, g i : ℝ → ℝ` with common value bounds on the intervals, the graph of
  `F(x, y) = ∑ i, f i x * g i y` over the open rectangle `Ioo a b × Ioo c d` is a **finite** exact
  union of bounded Lipschitz images, with chart constant `L + K + ∑ i (Cf * K + Cg * L)`;
* `Tensor.isHJRctifiable_tensorGraph_of_definable` — the finite-H² corollary.

The construction simultaneously rectifies the augmented vector curves `x ↦ (x, f i x)ᵢ` and
`y ↦ (y, g i y)ᵢ` using the landed finite curve theorem, then pairs their charts — again with no
differentiability or `C¹` input.

Not covered: defining functions that are not of tensor-separable form, and arbitrary bases.

Provenance: swarm `smxek4d9l`, member m4; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.LipschitzCells
import CountingOMinimal.Section5.RuledSurfaces

namespace CountingOMinimal
namespace Tensor

open Set Function Metric Bornology
open scoped NNReal ENNReal BigOperators

noncomputable section

/-- Lipschitz-on-a-set estimates are closed under finite sums, with the sum of
the constants. -/
lemma lipschitzOnWith_finset_sum {α : Type*} [PseudoMetricSpace α]
    {ι : Type*} (s : Finset ι) (F : ι → α → ℝ) (M : ι → NNReal) (B : Set α)
    (h : ∀ i ∈ s, LipschitzOnWith (M i) (F i) B) :
    LipschitzOnWith (∑ i ∈ s, M i) (fun x => ∑ i ∈ s, F i x) B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha] using
        (h a (Finset.mem_insert_self a s)).add
          (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

def pairedDomain (B D : Set (Space 1)) : Set (Space 2) :=
  (Fin.appendIsometry 1 1) '' (B ×ˢ D)

lemma isBounded_pairedDomain {B D : Set (Space 1)}
    (hB : Bornology.IsBounded B) (hD : Bornology.IsBounded D) :
    Bornology.IsBounded (pairedDomain B D) :=
  (Fin.appendIsometry 1 1).isometry.lipschitzWith.isBounded_image (hB.prod hD)

def leftEval (φ : Space 1 → Space (1 + r)) (j : Fin (1 + r)) (p : Space 2) : ℝ :=
  φ ((Fin.appendIsometry 1 1).symm p).1 j

def rightEval (ψ : Space 1 → Space (1 + r)) (j : Fin (1 + r)) (p : Space 2) : ℝ :=
  ψ ((Fin.appendIsometry 1 1).symm p).2 j

lemma lipschitzOnWith_leftEval {D E : Set (Space 1)} {φ : Space 1 → Space (1 + r)}
    {L : NNReal} (hφ : LipschitzOnWith L φ D) (j : Fin (1 + r)) :
    LipschitzOnWith L (leftEval φ j) (pairedDomain D E) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro p ⟨u, hu, rfl⟩ q ⟨v, hv, rfl⟩
  let e := Fin.appendIsometry 1 1 (α := ℝ)
  have huv : dist u v = dist (e u) (e v) := (e.dist_eq u v).symm
  have hu1 : dist u.1 v.1 ≤ dist (e u) (e v) := by
    rw [← huv, Prod.dist_eq]
    exact le_max_left _ _
  simp only [leftEval, IsometryEquiv.symm_apply_apply]
  calc
    dist (φ u.1 j) (φ v.1 j) ≤ dist (φ u.1) (φ v.1) := dist_le_pi_dist _ _ _
    _ ≤ (L : ℝ) * dist u.1 v.1 := hφ.dist_le_mul _ hu.1 _ hv.1
    _ ≤ (L : ℝ) * dist (e u) (e v) := mul_le_mul_of_nonneg_left hu1 L.coe_nonneg

lemma lipschitzOnWith_rightEval {D E : Set (Space 1)} {ψ : Space 1 → Space (1 + r)}
    {K : NNReal} (hψ : LipschitzOnWith K ψ E) (j : Fin (1 + r)) :
    LipschitzOnWith K (rightEval ψ j) (pairedDomain D E) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro p ⟨u, hu, rfl⟩ q ⟨v, hv, rfl⟩
  let e := Fin.appendIsometry 1 1 (α := ℝ)
  have huv : dist u v = dist (e u) (e v) := (e.dist_eq u v).symm
  have hu2 : dist u.2 v.2 ≤ dist (e u) (e v) := by
    rw [← huv, Prod.dist_eq]
    exact le_max_right _ _
  simp only [rightEval, IsometryEquiv.symm_apply_apply]
  calc
    dist (ψ u.2 j) (ψ v.2 j) ≤ dist (ψ u.2) (ψ v.2) := dist_le_pi_dist _ _ _
    _ ≤ (K : ℝ) * dist u.2 v.2 := hψ.dist_le_mul _ hu.2 _ hv.2
    _ ≤ (K : ℝ) * dist (e u) (e v) := mul_le_mul_of_nonneg_left hu2 K.coe_nonneg

/-- The last coordinate of a tensor-separable chart. -/
def tensorLast (φ ψ : Space 1 → Space (1 + r)) (p : Space 2) : ℝ :=
  ∑ i : Fin r, leftEval φ (Fin.natAdd 1 i) p * rightEval ψ (Fin.natAdd 1 i) p

lemma lipschitzOnWith_tensorLast {D E : Set (Space 1)}
    {φ ψ : Space 1 → Space (1 + r)} {L K Cf Cg : NNReal}
    (hφ : LipschitzOnWith L φ D) (hψ : LipschitzOnWith K ψ E)
    (hφb : ∀ u ∈ D, ∀ i : Fin r, |φ u (Fin.natAdd 1 i)| ≤ (Cf : ℝ))
    (hψb : ∀ v ∈ E, ∀ i : Fin r, |ψ v (Fin.natAdd 1 i)| ≤ (Cg : ℝ)) :
    LipschitzOnWith (∑ _i : Fin r, (Cf * K + Cg * L))
      (tensorLast φ ψ) (pairedDomain D E) := by
  apply lipschitzOnWith_finset_sum Finset.univ
    (fun i => fun p => leftEval φ (Fin.natAdd 1 i) p * rightEval ψ (Fin.natAdd 1 i) p)
    (fun _i => Cf * K + Cg * L)
  intro i _
  apply lipschitzOnWith_mul_of_bounded
    (lipschitzOnWith_leftEval hφ (Fin.natAdd 1 i))
    (lipschitzOnWith_rightEval hψ (Fin.natAdd 1 i))
  · rintro p ⟨u, hu, rfl⟩
    simpa [leftEval] using hφb u.1 hu.1 i
  · rintro p ⟨v, hv, rfl⟩
    simpa [rightEval] using hψb v.2 hv.2 i

/-- The exact tensor-separable surface chart. -/
def tensorParam (φ ψ : Space 1 → Space (1 + r)) (p : Space 2) : Space 3 :=
  let u := (Fin.appendIsometry 1 1).symm p
  ![φ u.1 0, ψ u.2 0, tensorLast φ ψ p]

lemma lipschitzOnWith_tensorParam {D E : Set (Space 1)}
    {φ ψ : Space 1 → Space (1 + r)} {L K Cf Cg : NNReal}
    (hφ : LipschitzOnWith L φ D) (hψ : LipschitzOnWith K ψ E)
    (hφb : ∀ u ∈ D, ∀ i : Fin r, |φ u (Fin.natAdd 1 i)| ≤ (Cf : ℝ))
    (hψb : ∀ v ∈ E, ∀ i : Fin r, |ψ v (Fin.natAdd 1 i)| ≤ (Cg : ℝ)) :
    LipschitzOnWith (L + K + ∑ _i : Fin r, (Cf * K + Cg * L))
      (tensorParam φ ψ) (pairedDomain D E) := by
  let R : NNReal := L + K + ∑ _i : Fin r, (Cf * K + Cg * L)
  have hLast := lipschitzOnWith_tensorLast hφ hψ hφb hψb
  apply LipschitzOnWith.of_dist_le_mul
  rintro p ⟨u, hu, rfl⟩ q ⟨v, hv, rfl⟩
  let e := Fin.appendIsometry 1 1 (α := ℝ)
  have huv : dist u v = dist (e u) (e v) := (e.dist_eq u v).symm
  have hu1 : dist u.1 v.1 ≤ dist (e u) (e v) := by
    rw [← huv, Prod.dist_eq]
    exact le_max_left _ _
  have hu2 : dist u.2 v.2 ≤ dist (e u) (e v) := by
    rw [← huv, Prod.dist_eq]
    exact le_max_right _ _
  have hφ' : dist (φ u.1) (φ v.1) ≤ (L : ℝ) * dist (e u) (e v) :=
    (hφ.dist_le_mul _ hu.1 _ hv.1).trans
      (mul_le_mul_of_nonneg_left hu1 L.coe_nonneg)
  have hψ' : dist (ψ u.2) (ψ v.2) ≤ (K : ℝ) * dist (e u) (e v) :=
    (hψ.dist_le_mul _ hu.2 _ hv.2).trans
      (mul_le_mul_of_nonneg_left hu2 K.coe_nonneg)
  apply (dist_pi_le_iff (mul_nonneg R.coe_nonneg dist_nonneg)).2
  intro j
  have hφcoord (k : Fin (1 + r)) : dist (φ u.1 k) (φ v.1 k) ≤
      (R : ℝ) * dist (e u) (e v) := by
    calc
      dist (φ u.1 k) (φ v.1 k) ≤ dist (φ u.1) (φ v.1) := dist_le_pi_dist _ _ _
      _ ≤ (L : ℝ) * dist (e u) (e v) := hφ'
      _ ≤ (R : ℝ) * dist (e u) (e v) := by
        apply mul_le_mul_of_nonneg_right ?_ dist_nonneg
        dsimp [R]
        nlinarith [K.coe_nonneg]
  have hψcoord (k : Fin (1 + r)) : dist (ψ u.2 k) (ψ v.2 k) ≤
      (R : ℝ) * dist (e u) (e v) := by
    calc
      dist (ψ u.2 k) (ψ v.2 k) ≤ dist (ψ u.2) (ψ v.2) := dist_le_pi_dist _ _ _
      _ ≤ (K : ℝ) * dist (e u) (e v) := hψ'
      _ ≤ (R : ℝ) * dist (e u) (e v) := by
        apply mul_le_mul_of_nonneg_right ?_ dist_nonneg
        dsimp [R]
        nlinarith [L.coe_nonneg]
  fin_cases j
  · simpa [tensorParam, e, R] using hφcoord 0
  · simpa [tensorParam, e, R] using hψcoord 0
  · have hdist := hLast.dist_le_mul _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    simp only [tensorParam]
    change dist (tensorLast φ ψ (e u)) (tensorLast φ ψ (e v)) ≤
      (R : ℝ) * dist (e u) (e v)
    apply hdist.trans
    apply mul_le_mul_of_nonneg_right ?_ dist_nonneg
    dsimp [R]
    nlinarith [L.coe_nonneg, K.coe_nonneg]

/-- Set image of the tensor operation on two augmented curves. -/
def tensorImage (A B : Set (Space (1 + r))) : Set (Space 3) :=
  {q | ∃ p ∈ A, ∃ z ∈ B, q 0 = p 0 ∧ q 1 = z 0 ∧
    q 2 = ∑ i : Fin r, p (Fin.natAdd 1 i) * z (Fin.natAdd 1 i)}

lemma tensorParam_image (D E : Set (Space 1)) (φ ψ : Space 1 → Space (1 + r)) :
    tensorParam φ ψ '' pairedDomain D E = tensorImage (φ '' D) (ψ '' E) := by
  ext q
  constructor
  · rintro ⟨p, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨φ u.1, ⟨u.1, hu.1, rfl⟩, ψ u.2, ⟨u.2, hu.2, rfl⟩, ?_, ?_, ?_⟩ <;>
      simp [tensorParam, tensorLast, leftEval, rightEval]
  · rintro ⟨p, ⟨u, huD, rfl⟩, z, ⟨v, hvE, rfl⟩, hq0, hq1, hq2⟩
    let e := Fin.appendIsometry 1 1 (α := ℝ)
    refine ⟨e (u, v), ⟨(u, v), ⟨huD, hvE⟩, rfl⟩, ?_⟩
    funext j
    fin_cases j
    · simpa [tensorParam, e] using hq0.symm
    · simpa [tensorParam, e] using hq1.symm
    · simpa [tensorParam, tensorLast, leftEval, rightEval, tensorImage, e] using hq2.symm

/-- Two augmented curve charts give one exact Lipschitz chart for their
finite tensor-separable image. -/
theorem isJRectifiable_tensorImage {A B : Set (Space (1 + r))} {Cf Cg : NNReal}
    (hA : IsJRectifiable A 1) (hB : IsJRectifiable B 1)
    (hAb : ∀ p ∈ A, ∀ i : Fin r, |p (Fin.natAdd 1 i)| ≤ (Cf : ℝ))
    (hBb : ∀ z ∈ B, ∀ i : Fin r, |z (Fin.natAdd 1 i)| ≤ (Cg : ℝ)) :
    IsJRectifiable (tensorImage A B) 2 := by
  obtain ⟨D, L, φ, hD, hφ, hφim⟩ := hA
  obtain ⟨E, K, ψ, hE, hψ, hψim⟩ := hB
  have hφb : ∀ u ∈ D, ∀ i : Fin r, |φ u (Fin.natAdd 1 i)| ≤ (Cf : ℝ) := by
    intro u hu i
    apply hAb
    rw [← hφim]
    exact ⟨u, hu, rfl⟩
  have hψb : ∀ v ∈ E, ∀ i : Fin r, |ψ v (Fin.natAdd 1 i)| ≤ (Cg : ℝ) := by
    intro v hv i
    apply hBb
    rw [← hψim]
    exact ⟨v, hv, rfl⟩
  exact ⟨pairedDomain D E, L + K + ∑ _i : Fin r, (Cf * K + Cg * L),
    tensorParam φ ψ, isBounded_pairedDomain hD hE,
    lipschitzOnWith_tensorParam hφ hψ hφb hψb,
    by rw [tensorParam_image, hφim, hψim]⟩

end
end Tensor
end CountingOMinimal


namespace CountingOMinimal
namespace Tensor

open Set Function Metric Bornology
open scoped NNReal ENNReal BigOperators

noncomputable section

/-- Finite rectifications of the two augmented curves assemble pairwise. -/
theorem finiteJRectification_tensorImage {A B : Set (Space (1 + r))} {Cf Cg : NNReal}
    (hA : Ruled.FiniteJRectification A 1) (hB : Ruled.FiniteJRectification B 1)
    (hAb : ∀ p ∈ A, ∀ i : Fin r, |p (Fin.natAdd 1 i)| ≤ (Cf : ℝ))
    (hBb : ∀ z ∈ B, ∀ i : Fin r, |z (Fin.natAdd 1 i)| ≤ (Cg : ℝ)) :
    Ruled.FiniteJRectification (tensorImage A B) 2 := by
  obtain ⟨T, hTf, hT, hAeq⟩ := hA
  obtain ⟨U, hUf, hU, hBeq⟩ := hB
  rw [hAeq, hBeq]
  refine ⟨Set.image2 tensorImage T U, Set.Finite.image2 tensorImage hTf hUf, ?_, ?_⟩
  · rintro C ⟨A, hAmem, B, hBmem, rfl⟩
    apply isJRectifiable_tensorImage (hT A hAmem) (hU B hBmem)
    · intro p hp i
      apply hAb
      rw [hAeq]
      exact ⟨A, hAmem, hp⟩
    · intro z hz i
      apply hBb
      rw [hBeq]
      exact ⟨B, hBmem, hz⟩
  · ext q
    constructor
    · rintro ⟨p, ⟨A, hAmem, hpA⟩, z, ⟨B, hBmem, hzB⟩, hq0, hq1, hq2⟩
      exact ⟨tensorImage A B, ⟨A, hAmem, B, hBmem, rfl⟩,
        ⟨p, hpA, z, hzB, hq0, hq1, hq2⟩⟩
    · rintro ⟨C, ⟨A, hAmem, B, hBmem, rfl⟩, p, hpA, z, hzB, hq0, hq1, hq2⟩
      exact ⟨p, ⟨A, hAmem, hpA⟩, z, ⟨B, hBmem, hzB⟩, hq0, hq1, hq2⟩

/-- The augmented curve of a finite family, with the source variable in
coordinate zero and factor `i` in coordinate `Fin.natAdd 1 i`. -/
def vectorCurve (f : Fin r → ℝ → ℝ) (t : ℝ) : Space (1 + r) :=
  pair (OneDim.oneReal t) (fun i => f i t)

@[simp] lemma vectorCurve_zero (f : Fin r → ℝ → ℝ) (t : ℝ) : vectorCurve f t 0 = t := by
  change Fin.append (OneDim.oneReal t) (fun i => f i t) 0 = t
  rw [show (0 : Fin (1 + r)) = Fin.castAdd r (0 : Fin 1) from Fin.ext rfl]
  exact Fin.append_left _ _ _

@[simp] lemma vectorCurve_factor (f : Fin r → ℝ → ℝ) (t : ℝ) (i : Fin r) :
    vectorCurve f t (Fin.natAdd 1 i) = f i t := by
  change Fin.append (OneDim.oneReal t) (fun i => f i t) (Fin.natAdd 1 i) = f i t
  exact Fin.append_right _ _ _

lemma mem_vectorCurve_iff {f : Fin r → ℝ → ℝ} {I : Set ℝ} {p : Space (1 + r)} :
    p ∈ vectorCurve f '' I ↔
      p 0 ∈ I ∧ ∀ i : Fin r, p (Fin.natAdd 1 i) = f i (p 0) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simpa using ht, fun i => by simp⟩
  · rintro ⟨hp0, hfac⟩
    refine ⟨p 0, hp0, ?_⟩
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro k
      rw [Subsingleton.elim k 0]
      rw [show (Fin.castAdd r (0 : Fin 1) : Fin (1 + r)) = 0 from Fin.ext rfl,
        vectorCurve_zero]
    · intro i
      change Fin.append (OneDim.oneReal (p 0)) (fun j => f j (p 0)) (Fin.natAdd 1 i) =
        p (Fin.natAdd 1 i)
      exact (Fin.append_right _ _ _).trans (hfac i).symm

/-- The finite tensor-separable graph over `I × J`. -/
def tensorGraph (f g : Fin r → ℝ → ℝ) (I J : Set ℝ) : Set (Space 3) :=
  {q | q 0 ∈ I ∧ q 1 ∈ J ∧
    q 2 = ∑ i : Fin r, f i (q 0) * g i (q 1)}

lemma tensorImage_vectorCurve (f g : Fin r → ℝ → ℝ) (I J : Set ℝ) :
    tensorImage (vectorCurve f '' I) (vectorCurve g '' J) = tensorGraph f g I J := by
  ext q
  constructor
  · rintro ⟨p, hp, z, hz, hq0, hq1, hq2⟩
    rw [mem_vectorCurve_iff] at hp hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hq0]
      exact hp.1
    · rw [hq1]
      exact hz.1
    · calc
        q 2 = ∑ i : Fin r, p (Fin.natAdd 1 i) * z (Fin.natAdd 1 i) := hq2
        _ = ∑ i : Fin r, f i (q 0) * g i (q 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hp.2 i, hz.2 i, ← hq0, ← hq1]
  · intro hq
    refine ⟨vectorCurve f (q 0), ⟨q 0, hq.1, rfl⟩,
      vectorCurve g (q 1), ⟨q 1, hq.2.1, rfl⟩, by simp, by simp, ?_⟩
    simpa using hq.2.2

lemma definable_graphF_id (S : OMinStructure) : S.Definable 2 (graphF (fun t : ℝ => t)) := by
  have h := S.semialgebraic 2 (IsSemialgebraic.zero
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))
  convert h using 2
  ext p
  simp only [graphF, MvPolynomial.eval_sub, MvPolynomial.eval_X]
  constructor <;> intro hp <;> linarith

lemma definable_vectorCurve (S : OMinStructure) {f : Fin r → ℝ → ℝ}
    (hf : ∀ i, S.Definable 2 (graphF (f i))) :
    ∀ j, S.Definable 2 (graphF (fun t => vectorCurve f t j)) := by
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro k
    rw [Subsingleton.elim k 0]
    rw [show (Fin.castAdd r (0 : Fin 1) : Fin (1 + r)) = 0 from Fin.ext rfl]
    simpa only [vectorCurve_zero] using definable_graphF_id S
  · intro i
    simpa only [vectorCurve_factor] using hf i

/-- Simultaneous finite rectification of a bounded definable family and its
source interval. -/
theorem finiteJRectification_vectorCurve (S : OMinStructure) {f : Fin r → ℝ → ℝ}
    (hf : ∀ i, S.Definable 2 (graphF (f i))) {a b : ℝ} (hab : a < b)
    (Cf : NNReal) (hfC : ∀ i, ∀ t ∈ Ioo a b, |f i t| ≤ (Cf : ℝ)) :
    Ruled.FiniteJRectification (vectorCurve f '' Ioo a b) 1 := by
  let C : ℝ := max (|a| + |b|) (Cf : ℝ)
  have hC : 0 ≤ C :=
    (add_nonneg (abs_nonneg a) (abs_nonneg b)).trans (le_max_left _ _)
  apply Ruled.finiteJRectification_curve_of_definable_coordinates S
    (definable_vectorCurve S hf) hab hC
  intro t ht j
  refine Fin.addCases ?_ ?_ j
  · intro k
    rw [Subsingleton.elim k 0]
    rw [show (Fin.castAdd r (0 : Fin 1) : Fin (1 + r)) = 0 from Fin.ext rfl,
      vectorCurve_zero]
    have htC : |t| ≤ |a| + |b| := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2, neg_abs_le a, neg_abs_le b,
        le_abs_self a, le_abs_self b]
    exact htC.trans (le_max_left _ _)
  · intro i
    rw [vectorCurve_factor]
    exact (hfC i t ht).trans (le_max_right _ _)

/-- **Finite tensor-separable graphs.** Each factor family is simultaneously
reparametrized, so the final cover is finite and exact. -/
theorem finiteJRectification_tensorGraph_of_definable
    (S : OMinStructure) {f g : Fin r → ℝ → ℝ}
    (hf : ∀ i, S.Definable 2 (graphF (f i)))
    (hg : ∀ i, S.Definable 2 (graphF (g i)))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (Cf Cg : NNReal)
    (hfC : ∀ i, ∀ t ∈ Ioo a b, |f i t| ≤ (Cf : ℝ))
    (hgC : ∀ i, ∀ t ∈ Ioo c d, |g i t| ≤ (Cg : ℝ)) :
    Ruled.FiniteJRectification (tensorGraph f g (Ioo a b) (Ioo c d)) 2 := by
  rw [← tensorImage_vectorCurve]
  apply finiteJRectification_tensorImage
    (finiteJRectification_vectorCurve S hf hab Cf hfC)
    (finiteJRectification_vectorCurve S hg hcd Cg hgC)
  · intro p hp i
    rw [mem_vectorCurve_iff] at hp
    rw [hp.2 i]
    exact hfC i _ hp.1
  · intro z hz i
    rw [mem_vectorCurve_iff] at hz
    rw [hz.2 i]
    exact hgC i _ hz.1

/-- Tensor-separable graphs have full `(H²,2)`-rectifiability, including finite
`H²`. -/
theorem isHJRctifiable_tensorGraph_of_definable
    (S : OMinStructure) {f g : Fin r → ℝ → ℝ}
    (hf : ∀ i, S.Definable 2 (graphF (f i)))
    (hg : ∀ i, S.Definable 2 (graphF (g i)))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (Cf Cg : NNReal)
    (hfC : ∀ i, ∀ t ∈ Ioo a b, |f i t| ≤ (Cf : ℝ))
    (hgC : ∀ i, ∀ t ∈ Ioo c d, |g i t| ≤ (Cg : ℝ)) :
    IsHJRctifiable (tensorGraph f g (Ioo a b) (Ioo c d)) 2 :=
  (finiteJRectification_tensorGraph_of_definable S hf hg hab hcd Cf Cg hfC hgC).isHJRctifiable

end
end Tensor
end CountingOMinimal

#print axioms CountingOMinimal.Tensor.lipschitzOnWith_finset_sum
#print axioms CountingOMinimal.Tensor.lipschitzOnWith_tensorLast
#print axioms CountingOMinimal.Tensor.lipschitzOnWith_tensorParam
#print axioms CountingOMinimal.Tensor.isJRectifiable_tensorImage
#print axioms CountingOMinimal.Tensor.finiteJRectification_tensorImage
#print axioms CountingOMinimal.Tensor.mem_vectorCurve_iff
#print axioms CountingOMinimal.Tensor.tensorImage_vectorCurve
#print axioms CountingOMinimal.Tensor.definable_graphF_id
#print axioms CountingOMinimal.Tensor.definable_vectorCurve
#print axioms CountingOMinimal.Tensor.finiteJRectification_vectorCurve
#print axioms CountingOMinimal.Tensor.finiteJRectification_tensorGraph_of_definable
#print axioms CountingOMinimal.Tensor.isHJRctifiable_tensorGraph_of_definable
