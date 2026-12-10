/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: product surfaces z = f(x)·g(y) are finitely 2-rectifiable, no regularity needed

Paper context: §5, Proposition 5.6, through `Ruled.boundedCellTwoFiniteRectification_of_graph`: the
one shape left in `d = 2` is the `graph` constructor over a two-dimensional base.  This file settles
the *product* family of that shape, the companion of `Section5/SeparableSurfaces.lean`'s additive
family, again with no regularity hypothesis on the factors:

* `SurfaceOp.isJRectifiable_operationImage`, `.finiteJRectification_operationImage` — exact 2-charts
  for `{(x, y, H(u, v)) : (x,u) ∈ A, (y,v) ∈ B}` when `H` is Lipschitz on the bounded value boxes,
  with the explicit chart constant `L + K + M(L+K)`;
* `SurfaceOp.finiteJRectification_mulGraph_of_bounded` — for definable `f, g : ℝ → ℝ` and intervals,
  the surface `z = f x * g y` over the open rectangle is a **finite** exact union of bounded
  Lipschitz images, from definability of the factor graphs and *boundedness of the surface alone*:
  nonzero sections supply the factor bounds and the identically-zero case is flat, so no separate
  bounds, nonvanishing, continuity or differentiability is assumed;
* `SurfaceOp.isCell_and_finiteJRectification_mulGraph_of_bounded` — with interval-local continuity
  the surface is literally an index-two `IsCell.graph`, and cellhood plus finite rectification are
  packaged; `finiteJRectification_sqrtMulGraph` gives `z = √x·√y` on the unit square;
* finite-H² corollaries (`isHJRctifiable_mulGraph_of_bounded`).

Not covered: arbitrary bases and arbitrary defining functions.

Provenance: swarm `smxek4d9l`, member m4; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.LipschitzCells
import CountingOMinimal.Section5.RuledSurfaces

namespace CountingOMinimal
namespace SurfaceOp

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

/-- Apply `H` to the second coordinates and pair the two first coordinates. -/
def operationImage (H : ℝ → ℝ → ℝ) (A B : Set (Space 2)) : Set (Space 3) :=
  {q | ∃ p ∈ A, ∃ r ∈ B, q 0 = p 0 ∧ q 1 = r 0 ∧ q 2 = H (p 1) (r 1)}

/-- The graph of `(x,y) ↦ H (f x) (g y)` over `I × J`. -/
def operationGraph (H : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (I J : Set ℝ) : Set (Space 3) :=
  {q | q 0 ∈ I ∧ q 1 ∈ J ∧ q 2 = H (f (q 0)) (g (q 1))}

lemma mem_realGraph_iff {f : ℝ → ℝ} {I : Set ℝ} {p : Space 2} :
    p ∈ OneDim.realGraph f I ↔ p 0 ∈ I ∧ p 1 = f (p 0) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simpa using ht, by simp⟩
  · rintro ⟨hp0, hp1⟩
    refine ⟨p 0, hp0, ?_⟩
    funext i
    fin_cases i <;> simp [hp1]

lemma operationImage_realGraph (H : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (I J : Set ℝ) :
    operationImage H (OneDim.realGraph f I) (OneDim.realGraph g J) =
      operationGraph H f g I J := by
  ext q
  constructor
  · rintro ⟨p, hp, r, hr, hq0, hq1, hq2⟩
    rw [mem_realGraph_iff] at hp hr
    refine ⟨?_, ?_, ?_⟩
    · rw [hq0]
      exact hp.1
    · rw [hq1]
      exact hr.1
    · rw [hq2, hp.2, hr.2, hq0, hq1]
  · intro hq
    refine ⟨![q 0, f (q 0)], ?_, ![q 1, g (q 1)], ?_, by simp, by simp, ?_⟩
    · exact mem_realGraph_iff.mpr ⟨hq.1, by simp⟩
    · exact mem_realGraph_iff.mpr ⟨hq.2.1, by simp⟩
    · simpa using hq.2.2

/-- Product of two one-dimensional parameter domains, in `Space 2`. -/
def pairedDomain (B D : Set (Space 1)) : Set (Space 2) :=
  (Fin.appendIsometry 1 1) '' (B ×ˢ D)

/-- The surface chart induced by two curve charts and a binary operation. -/
def operationParam (H : ℝ → ℝ → ℝ) (φ ψ : Space 1 → Space 2)
    (p : Space 2) : Space 3 :=
  let u := (Fin.appendIsometry 1 1).symm p
  ![φ u.1 0, ψ u.2 0, H (φ u.1 1) (ψ u.2 1)]

lemma isBounded_pairedDomain {B D : Set (Space 1)}
    (hB : Bornology.IsBounded B) (hD : Bornology.IsBounded D) :
    Bornology.IsBounded (pairedDomain B D) := by
  exact (Fin.appendIsometry 1 1).isometry.lipschitzWith.isBounded_image (hB.prod hD)

lemma lipschitzOnWith_operationParam {B D : Set (Space 1)}
    {H : ℝ → ℝ → ℝ} {φ ψ : Space 1 → Space 2} {L K M : NNReal} {Cf Cg : ℝ}
    (hφ : LipschitzOnWith L φ B) (hψ : LipschitzOnWith K ψ D)
    (hH : LipschitzOnWith M (fun z : ℝ × ℝ => H z.1 z.2)
      (Icc (-Cf) Cf ×ˢ Icc (-Cg) Cg))
    (hφb : ∀ u ∈ B, |φ u 1| ≤ Cf) (hψb : ∀ v ∈ D, |ψ v 1| ≤ Cg) :
    LipschitzOnWith (L + K + M * (L + K)) (operationParam H φ ψ) (pairedDomain B D) := by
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
  have hφmem : (φ u.1 1, ψ u.2 1) ∈ Icc (-Cf) Cf ×ˢ Icc (-Cg) Cg :=
    ⟨abs_le.mp (hφb _ hu.1), abs_le.mp (hψb _ hu.2)⟩
  have hψmem : (φ v.1 1, ψ v.2 1) ∈ Icc (-Cf) Cf ×ˢ Icc (-Cg) Cg :=
    ⟨abs_le.mp (hφb _ hv.1), abs_le.mp (hψb _ hv.2)⟩
  have hpair : dist (φ u.1 1, ψ u.2 1) (φ v.1 1, ψ v.2 1) ≤
      ((L + K : NNReal) : ℝ) * dist (e u) (e v) := by
    rw [Prod.dist_eq]
    apply max_le
    · calc
        dist (φ u.1 1) (φ v.1 1) ≤ dist (φ u.1) (φ v.1) := dist_le_pi_dist _ _ _
        _ ≤ (L : ℝ) * dist (e u) (e v) := hφ'
        _ ≤ ((L + K : NNReal) : ℝ) * dist (e u) (e v) := by
          simp only [NNReal.coe_add]
          nlinarith [dist_nonneg (x := e u) (y := e v), K.coe_nonneg]
    · calc
        dist (ψ u.2 1) (ψ v.2 1) ≤ dist (ψ u.2) (ψ v.2) := dist_le_pi_dist _ _ _
        _ ≤ (K : ℝ) * dist (e u) (e v) := hψ'
        _ ≤ ((L + K : NNReal) : ℝ) * dist (e u) (e v) := by
          simp only [NNReal.coe_add]
          nlinarith [dist_nonneg (x := e u) (y := e v), L.coe_nonneg]
  have hH' := hH.dist_le_mul _ hφmem _ hψmem
  apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤
    ((L + K + M * (L + K) : NNReal) : ℝ) * dist (e u) (e v))).2
  intro i
  have hφcoord (j : Fin 2) :
      dist (φ u.1 j) (φ v.1 j) ≤
        ((L + K + M * (L + K) : NNReal) : ℝ) * dist (e u) (e v) := by
    calc
      dist (φ u.1 j) (φ v.1 j) ≤ dist (φ u.1) (φ v.1) := dist_le_pi_dist _ _ _
      _ ≤ (L : ℝ) * dist (e u) (e v) := hφ'
      _ ≤ ((L + K + M * (L + K) : NNReal) : ℝ) * dist (e u) (e v) := by
        simp only [NNReal.coe_add, NNReal.coe_mul]
        nlinarith [dist_nonneg (x := e u) (y := e v), K.coe_nonneg,
          M.coe_nonneg, L.coe_nonneg, mul_nonneg M.coe_nonneg L.coe_nonneg,
          mul_nonneg M.coe_nonneg K.coe_nonneg]
  have hψcoord (j : Fin 2) :
      dist (ψ u.2 j) (ψ v.2 j) ≤
        ((L + K + M * (L + K) : NNReal) : ℝ) * dist (e u) (e v) := by
    calc
      dist (ψ u.2 j) (ψ v.2 j) ≤ dist (ψ u.2) (ψ v.2) := dist_le_pi_dist _ _ _
      _ ≤ (K : ℝ) * dist (e u) (e v) := hψ'
      _ ≤ ((L + K + M * (L + K) : NNReal) : ℝ) * dist (e u) (e v) := by
        simp only [NNReal.coe_add, NNReal.coe_mul]
        nlinarith [dist_nonneg (x := e u) (y := e v), K.coe_nonneg,
          M.coe_nonneg, L.coe_nonneg, mul_nonneg M.coe_nonneg L.coe_nonneg,
          mul_nonneg M.coe_nonneg K.coe_nonneg]
  fin_cases i
  · simpa [operationParam, e] using hφcoord 0
  · simpa [operationParam, e] using hψcoord 0
  · simp only [operationParam, e, IsometryEquiv.symm_apply_apply]
    calc
      dist (H (φ u.1 1) (ψ u.2 1)) (H (φ v.1 1) (ψ v.2 1)) ≤
          (M : ℝ) * dist (φ u.1 1, ψ u.2 1) (φ v.1 1, ψ v.2 1) := hH'
      _ ≤ (M : ℝ) * (((L + K : NNReal) : ℝ) * dist (e u) (e v)) :=
        mul_le_mul_of_nonneg_left hpair M.coe_nonneg
      _ ≤ ((L + K + M * (L + K) : NNReal) : ℝ) * dist (e u) (e v) := by
        simp only [NNReal.coe_add, NNReal.coe_mul]
        nlinarith [dist_nonneg (x := e u) (y := e v)]

lemma operationParam_image (H : ℝ → ℝ → ℝ) (B D : Set (Space 1))
    (φ ψ : Space 1 → Space 2) :
    operationParam H φ ψ '' pairedDomain B D =
      operationImage H (φ '' B) (ψ '' D) := by
  ext q
  constructor
  · rintro ⟨p, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨φ u.1, ⟨u.1, hu.1, rfl⟩, ψ u.2, ⟨u.2, hu.2, rfl⟩, ?_, ?_, ?_⟩ <;>
      simp [operationParam]
  · rintro ⟨p, ⟨u, huB, rfl⟩, r, ⟨v, hvD, rfl⟩, hq0, hq1, hq2⟩
    let e := Fin.appendIsometry 1 1 (α := ℝ)
    refine ⟨e (u, v), ⟨(u, v), ⟨huB, hvD⟩, rfl⟩, ?_⟩
    funext i
    fin_cases i
    · simpa [operationParam, e] using hq0.symm
    · simpa [operationParam, e] using hq1.symm
    · simpa [operationParam, e] using hq2.symm

/-- Two exact Lipschitz curve charts and a Lipschitz binary operation give an
exact Lipschitz surface chart. -/
theorem isJRectifiable_operationImage {A B : Set (Space 2)} {H : ℝ → ℝ → ℝ}
    {M : NNReal} {Cf Cg : ℝ}
    (hA : IsJRectifiable A 1) (hB : IsJRectifiable B 1)
    (hH : LipschitzOnWith M (fun z : ℝ × ℝ => H z.1 z.2)
      (Icc (-Cf) Cf ×ˢ Icc (-Cg) Cg))
    (hAb : ∀ p ∈ A, |p 1| ≤ Cf) (hBb : ∀ q ∈ B, |q 1| ≤ Cg) :
    IsJRectifiable (operationImage H A B) 2 := by
  obtain ⟨D, L, φ, hD, hφ, hφim⟩ := hA
  obtain ⟨E, K, ψ, hE, hψ, hψim⟩ := hB
  have hφb : ∀ u ∈ D, |φ u 1| ≤ Cf := by
    intro u hu
    apply hAb
    rw [← hφim]
    exact ⟨u, hu, rfl⟩
  have hψb : ∀ v ∈ E, |ψ v 1| ≤ Cg := by
    intro v hv
    apply hBb
    rw [← hψim]
    exact ⟨v, hv, rfl⟩
  exact ⟨pairedDomain D E, L + K + M * (L + K), operationParam H φ ψ,
    isBounded_pairedDomain hD hE,
    lipschitzOnWith_operationParam hφ hψ hH hφb hψb,
    by rw [operationParam_image, hφim, hψim]⟩

end
end SurfaceOp
end CountingOMinimal

namespace CountingOMinimal
namespace SurfaceOp

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

/-- Finite exact rectifications of two curves induce a finite exact
rectification of their operation image. -/
theorem finiteJRectification_operationImage {A B : Set (Space 2)} {H : ℝ → ℝ → ℝ}
    {M : NNReal} {Cf Cg : ℝ}
    (hA : Ruled.FiniteJRectification A 1) (hB : Ruled.FiniteJRectification B 1)
    (hH : LipschitzOnWith M (fun z : ℝ × ℝ => H z.1 z.2)
      (Icc (-Cf) Cf ×ˢ Icc (-Cg) Cg))
    (hAb : ∀ p ∈ A, |p 1| ≤ Cf) (hBb : ∀ q ∈ B, |q 1| ≤ Cg) :
    Ruled.FiniteJRectification (operationImage H A B) 2 := by
  obtain ⟨T, hTf, hT, hAeq⟩ := hA
  obtain ⟨U, hUf, hU, hBeq⟩ := hB
  rw [hAeq, hBeq]
  refine ⟨Set.image2 (operationImage H) T U,
    Set.Finite.image2 (operationImage H) hTf hUf, ?_, ?_⟩
  · rintro C ⟨A, hAmem, B, hBmem, rfl⟩
    apply isJRectifiable_operationImage (hT A hAmem) (hU B hBmem) hH
    · intro p hp
      apply hAb
      rw [hAeq]
      exact ⟨A, hAmem, hp⟩
    · intro q hq
      apply hBb
      rw [hBeq]
      exact ⟨B, hBmem, hq⟩
  · ext q
    constructor
    · rintro ⟨p, ⟨A, hAT, hpA⟩, r, ⟨B, hBU, hrB⟩, hq0, hq1, hq2⟩
      exact ⟨operationImage H A B, ⟨A, hAT, B, hBU, rfl⟩,
        ⟨p, hpA, r, hrB, hq0, hq1, hq2⟩⟩
    · rintro ⟨C, ⟨A, hAT, B, hBU, rfl⟩, p, hpA, r, hrB, hq0, hq1, hq2⟩
      exact ⟨p, ⟨A, hAT, hpA⟩, r, ⟨B, hBU, hrB⟩, hq0, hq1, hq2⟩

/-- Bounded definable one-variable functions have finitely rectifiable
separable-operation graphs whenever the operation is Lipschitz on their value
ranges. -/
theorem finiteJRectification_operationGraph_of_definable
    (S : OMinStructure) {H : ℝ → ℝ → ℝ} {M : NNReal} {Cf Cg : ℝ}
    (hH : LipschitzOnWith M (fun z : ℝ × ℝ => H z.1 z.2)
      (Icc (-Cf) Cf ×ˢ Icc (-Cg) Cg))
    {f g : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hfC : ∀ t ∈ Ioo a b, |f t| ≤ Cf) (hgC : ∀ t ∈ Ioo c d, |g t| ≤ Cg) :
    Ruled.FiniteJRectification (operationGraph H f g (Ioo a b) (Ioo c d)) 2 := by
  rw [← operationImage_realGraph]
  apply finiteJRectification_operationImage
    (Ruled.finiteJRectification_realGraph_of_definable S hf hab hfC)
    (Ruled.finiteJRectification_realGraph_of_definable S hg hcd hgC) hH
  · intro p hp
    rw [mem_realGraph_iff] at hp
    rw [hp.2]
    exact hfC _ hp.1
  · intro q hq
    rw [mem_realGraph_iff] at hq
    rw [hq.2]
    exact hgC _ hq.1

/-- The corresponding full `(H²,2)`-rectifiability statement. -/
theorem isHJRctifiable_operationGraph_of_definable
    (S : OMinStructure) {H : ℝ → ℝ → ℝ} {M : NNReal} {Cf Cg : ℝ}
    (hH : LipschitzOnWith M (fun z : ℝ × ℝ => H z.1 z.2)
      (Icc (-Cf) Cf ×ˢ Icc (-Cg) Cg))
    {f g : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hfC : ∀ t ∈ Ioo a b, |f t| ≤ Cf) (hgC : ∀ t ∈ Ioo c d, |g t| ≤ Cg) :
    IsHJRctifiable (operationGraph H f g (Ioo a b) (Ioo c d)) 2 :=
  (finiteJRectification_operationGraph_of_definable S hH hf hg hab hcd hfC hgC).isHJRctifiable

/-- Multiplication is Lipschitz on a bounded product of real intervals, with
constant `Cf + Cg`. -/
lemma lipschitzOnWith_mul_pair (Cf Cg : NNReal) :
    LipschitzOnWith (Cf + Cg) (fun z : ℝ × ℝ => z.1 * z.2)
      (Icc (-(Cf : ℝ)) (Cf : ℝ) ×ˢ Icc (-(Cg : ℝ)) (Cg : ℝ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  have hz1 : |z.1| ≤ (Cf : ℝ) := abs_le.mpr hz.1
  have hw2 : |w.2| ≤ (Cg : ℝ) := abs_le.mpr hw.2
  have hfst : dist z.1 w.1 ≤ dist z w := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hsnd : dist z.2 w.2 ≤ dist z w := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  rw [Real.dist_eq]
  have hdecomp : z.1 * z.2 - w.1 * w.2 =
      z.1 * (z.2 - w.2) + (z.1 - w.1) * w.2 := by ring
  rw [hdecomp]
  calc
    |z.1 * (z.2 - w.2) + (z.1 - w.1) * w.2| ≤
        |z.1 * (z.2 - w.2)| + |(z.1 - w.1) * w.2| := abs_add_le _ _
    _ = |z.1| * |z.2 - w.2| + |z.1 - w.1| * |w.2| := by
      rw [abs_mul, abs_mul]
    _ ≤ (Cf : ℝ) * dist z w + dist z w * (Cg : ℝ) := by
      apply add_le_add
      · exact mul_le_mul hz1 (by simpa [Real.dist_eq] using hsnd)
          (abs_nonneg _) (by positivity)
      · exact mul_le_mul (by simpa [Real.dist_eq] using hfst) hw2
          (abs_nonneg _) (by positivity)
    _ = ((Cf + Cg : NNReal) : ℝ) * dist z w := by
      simp only [NNReal.coe_add]
      ring

/-- Multiplicative separable graphs of bounded definable one-variable
functions have a finite exact Lipschitz rectification. -/
theorem finiteJRectification_mulGraph_of_definable
    (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (Cf Cg : NNReal)
    (hfC : ∀ t ∈ Ioo a b, |f t| ≤ (Cf : ℝ))
    (hgC : ∀ t ∈ Ioo c d, |g t| ≤ (Cg : ℝ)) :
    Ruled.FiniteJRectification
      (operationGraph (fun x y => x * y) f g (Ioo a b) (Ioo c d)) 2 :=
  finiteJRectification_operationGraph_of_definable S
    (lipschitzOnWith_mul_pair Cf Cg) hf hg hab hcd hfC hgC

/-- The multiplicative surface is `(H²,2)`-rectifiable with finite `H²`. -/
theorem isHJRctifiable_mulGraph_of_definable
    (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (Cf Cg : NNReal)
    (hfC : ∀ t ∈ Ioo a b, |f t| ≤ (Cf : ℝ))
    (hgC : ∀ t ∈ Ioo c d, |g t| ≤ (Cg : ℝ)) :
    IsHJRctifiable (operationGraph (fun x y => x * y) f g (Ioo a b) (Ioo c d)) 2 :=
  (finiteJRectification_mulGraph_of_definable S hf hg hab hcd Cf Cg hfC hgC).isHJRctifiable

end
end SurfaceOp
end CountingOMinimal

#print axioms CountingOMinimal.SurfaceOp.isJRectifiable_operationImage
#print axioms CountingOMinimal.SurfaceOp.finiteJRectification_operationImage
#print axioms CountingOMinimal.SurfaceOp.finiteJRectification_operationGraph_of_definable
#print axioms CountingOMinimal.SurfaceOp.lipschitzOnWith_mul_pair
#print axioms CountingOMinimal.SurfaceOp.finiteJRectification_mulGraph_of_definable
#print axioms CountingOMinimal.SurfaceOp.isHJRctifiable_mulGraph_of_definable


namespace CountingOMinimal
namespace SurfaceOp

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

/-- A bounded open real interval as a cell in `Space 1`. -/
def realIntervalCell (a b : ℝ) : Set (Space 1) := {x | a < x 0 ∧ x 0 < b}

/-- The open rectangle with sides `(a,b)` and `(c,d)`, written as a vertical
band so that its cell structure is immediate. -/
def rectCell (a b c d : ℝ) : Set (Space 2) :=
  Ruled.ruledParamDomain (realIntervalCell a b) (Ioo c d)

lemma isBounded_realIntervalCell (a b : ℝ) :
    Bornology.IsBounded (realIntervalCell a b) := by
  simpa [realIntervalCell] using isBounded_spaceOne_realIoo a b

lemma isBounded_rectCell (a b c d : ℝ) : Bornology.IsBounded (rectCell a b c d) :=
  Ruled.isBounded_ruledParamDomain (isBounded_realIntervalCell a b) (Metric.isBounded_Ioo c d)

lemma isCell_rectCell (S : OMinStructure) {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsCell S 2 (rectCell a b c d) 2 := by
  have hbase : IsCell S 1 (realIntervalCell a b) 1 := by
    simpa [realIntervalCell, EReal.coe_lt_coe_iff] using
      (IsCell.interval (S := S) (a : EReal) (b : EReal) (EReal.coe_lt_coe_iff.mpr hab))
  have hivl := IsCell.ivl (S := S) (f := fun _ : Space 1 => (c : EReal))
    (g := fun _ : Space 1 => (d : EReal)) hbase continuousOn_const continuousOn_const
    (definable_const_eq S (IsCell.definable S hbase) (c : EReal))
    (definable_const_eq S (IsCell.definable S hbase) (d : EReal))
    (fun _ _ => EReal.coe_lt_coe_iff.mpr hcd)
  simpa [rectCell, Ruled.ruledParamDomain, EReal.coe_lt_coe_iff] using hivl

/-- The abstract operation graph is the repository's graph-constructor carrier
over `rectCell`. -/
lemma operationGraph_eq_rectGraph (H : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (a b c d : ℝ) :
    operationGraph H f g (Ioo a b) (Ioo c d) =
      {q : Space 3 | init q ∈ rectCell a b c d ∧
        lastCoord q = H (f (init q 0)) (g (init q 1))} := by
  ext q
  simp only [operationGraph, rectCell, realIntervalCell, Ruled.ruledParamDomain,
    mem_ofPred_eq, mem_Ioo, init, lastCoord]
  have h00 : (Fin.castSucc (Fin.castSucc (0 : Fin 1)) : Fin 3) = 0 := by decide
  have h10 : (Fin.castSucc (Fin.last 1) : Fin 3) = 1 := by decide
  have h20 : (Fin.last 2 : Fin 3) = 2 := by decide
  have h0 : (Fin.castSucc (0 : Fin 2) : Fin 3) = 0 := by decide
  have h1 : (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 := by decide
  simp only [h00, h10, h20, h0, h1]
  exact and_assoc.symm

lemma mem_rectCell_iff {a b c d : ℝ} {z : Space 2} :
    z ∈ rectCell a b c d ↔ z 0 ∈ Ioo a b ∧ z 1 ∈ Ioo c d := by
  change (a < init z 0 ∧ init z 0 < b) ∧ lastCoord z ∈ Ioo c d ↔ _
  have h0 : (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 := by decide
  have h1 : (Fin.last 1 : Fin 2) = 1 := by decide
  simp only [init, lastCoord, h0, h1, mem_Ioo]

/-- Any function which vanishes on a bounded rectangle has a finitely
2-rectifiable graph over that rectangle. -/
lemma finiteJRectification_rectGraph_of_eq_zero {a b c d : ℝ} {F : Space 2 → ℝ}
    (hF : ∀ x ∈ rectCell a b c d, F x = 0) :
    Ruled.FiniteJRectification
      {q : Space 3 | init q ∈ rectCell a b c d ∧ lastCoord q = F (init q)} 2 := by
  apply Ruled.finiteJRectification_of_isJRectifiable
  apply (isJRectifiable_of_isBounded (isBounded_rectCell a b c d)).graph_lipschitzOn
    (K := 0)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp [hF x hx, hF y hy]

/-- A bounded multiplicative graph and a fixed nonzero value of `g` give a
uniform bound on `f`. -/
lemma exists_abs_bound_left_of_mulGraph_bounded {f g : ℝ → ℝ} {I J : Set ℝ}
    (hbdd : Bornology.IsBounded (operationGraph (fun x y => x * y) f g I J))
    {y₀ : ℝ} (hy₀ : y₀ ∈ J) (hgy : g y₀ ≠ 0) :
    ∃ Cf : NNReal, ∀ x ∈ I, |f x| ≤ (Cf : ℝ) := by
  obtain ⟨C, -, hC⟩ := Ruled.exists_coord_bound_of_bounded hbdd
  let Cf : NNReal := ⟨max (C / |g y₀|) 0, le_max_right _ _⟩
  refine ⟨Cf, fun x hx => ?_⟩
  have hmem : (![x, y₀, f x * g y₀] : Space 3) ∈
      operationGraph (fun x y => x * y) f g I J := ⟨hx, hy₀, by simp⟩
  have hm : |f x| * |g y₀| ≤ C := by
    simpa [abs_mul] using hC _ hmem (2 : Fin 3)
  have hdiv : |f x| ≤ C / |g y₀| := (le_div_iff₀ (abs_pos.mpr hgy)).2 hm
  exact hdiv.trans (show C / |g y₀| ≤ (Cf : ℝ) from le_max_left _ _)

/-- A bounded multiplicative graph and a fixed nonzero value of `f` give a
uniform bound on `g`. -/
lemma exists_abs_bound_right_of_mulGraph_bounded {f g : ℝ → ℝ} {I J : Set ℝ}
    (hbdd : Bornology.IsBounded (operationGraph (fun x y => x * y) f g I J))
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hfx : f x₀ ≠ 0) :
    ∃ Cg : NNReal, ∀ y ∈ J, |g y| ≤ (Cg : ℝ) := by
  obtain ⟨C, -, hC⟩ := Ruled.exists_coord_bound_of_bounded hbdd
  let Cg : NNReal := ⟨max (C / |f x₀|) 0, le_max_right _ _⟩
  refine ⟨Cg, fun y hy => ?_⟩
  have hmem : (![x₀, y, f x₀ * g y] : Space 3) ∈
      operationGraph (fun x y => x * y) f g I J := ⟨hx₀, hy, by simp⟩
  have hm : |g y| * |f x₀| ≤ C := by
    simpa [abs_mul, mul_comm] using hC _ hmem (2 : Fin 3)
  have hdiv : |g y| ≤ C / |f x₀| := (le_div_iff₀ (abs_pos.mpr hfx)).2 hm
  exact hdiv.trans (show C / |f x₀| ≤ (Cg : ℝ) from le_max_left _ _)

/-- **Bounded multiplicative graph.** Definability of the two factor graphs
`f,g` and boundedness of the resulting surface suffice for a finite exact
Lipschitz 2-rectification.  There are no separate factor bounds, nonvanishing,
continuity, or differentiability hypotheses. -/
theorem finiteJRectification_mulGraph_of_bounded
    (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    {a b c d : ℝ}
    (hbdd : Bornology.IsBounded
      (operationGraph (fun x y => x * y) f g (Ioo a b) (Ioo c d))) :
    Ruled.FiniteJRectification
      (operationGraph (fun x y => x * y) f g (Ioo a b) (Ioo c d)) 2 := by
  by_cases hfx : ∃ x ∈ Ioo a b, f x ≠ 0
  · obtain ⟨x₀, hx₀, hfx₀⟩ := hfx
    by_cases hgy : ∃ y ∈ Ioo c d, g y ≠ 0
    · obtain ⟨y₀, hy₀, hgy₀⟩ := hgy
      obtain ⟨Cf, hfC⟩ := exists_abs_bound_left_of_mulGraph_bounded hbdd hy₀ hgy₀
      obtain ⟨Cg, hgC⟩ := exists_abs_bound_right_of_mulGraph_bounded hbdd hx₀ hfx₀
      exact finiteJRectification_mulGraph_of_definable S hf hg
        (show a < b from hx₀.1.trans hx₀.2) (show c < d from hy₀.1.trans hy₀.2)
        Cf Cg hfC hgC
    · push Not at hgy
      rw [operationGraph_eq_rectGraph]
      apply finiteJRectification_rectGraph_of_eq_zero
        (F := fun z : Space 2 => f (z 0) * g (z 1))
      intro z hz
      have hg0 : g (z 1) = 0 := hgy _ (mem_rectCell_iff.mp hz).2
      rw [hg0, mul_zero]
  · push Not at hfx
    rw [operationGraph_eq_rectGraph]
    apply finiteJRectification_rectGraph_of_eq_zero
      (F := fun z : Space 2 => f (z 0) * g (z 1))
    intro z hz
    have hf0 : f (z 0) = 0 := hfx _ (mem_rectCell_iff.mp hz).1
    rw [hf0, zero_mul]

/-- The bounded multiplicative graph is `(H²,2)`-rectifiable with finite `H²`. -/
theorem isHJRctifiable_mulGraph_of_bounded
    (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    {a b c d : ℝ}
    (hbdd : Bornology.IsBounded
      (operationGraph (fun x y => x * y) f g (Ioo a b) (Ioo c d))) :
    IsHJRctifiable (operationGraph (fun x y => x * y) f g (Ioo a b) (Ioo c d)) 2 :=
  (finiteJRectification_mulGraph_of_bounded S hf hg hbdd).isHJRctifiable

end
end SurfaceOp
end CountingOMinimal

#print axioms CountingOMinimal.SurfaceOp.isCell_rectCell
#print axioms CountingOMinimal.SurfaceOp.operationGraph_eq_rectGraph
#print axioms CountingOMinimal.SurfaceOp.finiteJRectification_rectGraph_of_eq_zero
#print axioms CountingOMinimal.SurfaceOp.exists_abs_bound_left_of_mulGraph_bounded
#print axioms CountingOMinimal.SurfaceOp.exists_abs_bound_right_of_mulGraph_bounded
#print axioms CountingOMinimal.SurfaceOp.finiteJRectification_mulGraph_of_bounded
#print axioms CountingOMinimal.SurfaceOp.isHJRctifiable_mulGraph_of_bounded


namespace CountingOMinimal
namespace SurfaceOp

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

/-- Products of scalar functions with definable graphs have definable graphs. -/
lemma definable_graphOn_mul {S : OMinStructure} {m : ℕ} {f g : Space m → ℝ}
    (hf : S.Definable (m + 1) (graphOn f)) (hg : S.Definable (m + 1) (graphOn g)) :
    S.Definable (m + 1) (graphOn (fun x => f x * g x)) := by
  have hG : S.Definable 3 {q : Space 3 | q 0 * q 1 = q 2} := by
    have h := S.semialgebraic 3 (IsSemialgebraic.zero
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ))
    convert h using 2
    ext p
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    constructor <;> intro hp <;> linarith
  have hφ := definable_graphOf_pair hf hg
  have h := definable_substitution (S := S) (d := m) (n := 2) hG hφ
  convert h using 2
  ext p
  simp only [mem_ofPred_eq, graphOn]
  rw [snocPt_two_two, snocPt_two_zero, snocPt_two_one, pair_one_zero, pair_one_one,
    fst_eq_init']

/-- Definability of a product of the two coordinates' factor functions. -/
lemma definable_mulCoordinate_graphOn (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g)) :
    S.Definable 3 (graphOn (fun p : Space 2 => f (p 0) * g (p 1))) := by
  have hf1 : S.Definable 2 (graphOn (fun x : Space 1 => f (x 0))) := by
    rw [← graphF_realFun_eq_graphOn]
    convert hf using 1
    ext p
    rfl
  have hg1 : S.Definable 2 (graphOn (fun x : Space 1 => g (x 0))) := by
    rw [← graphF_realFun_eq_graphOn]
    convert hg using 1
    ext p
    rfl
  have hf2 := definable_graphOn_comp S (dmapOn_coord S (0 : Fin 2)) hf1
  have hg2 := definable_graphOn_comp S (dmapOn_coord S (1 : Fin 2)) hg1
  exact definable_graphOn_mul hf2 hg2

/-- The product graph over a rectangular cell is definable. -/
lemma definable_mulRectGraph (S : OMinStructure) {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    (hab : a < b) (hcd : c < d) :
    S.Definable 3 {q : Space 3 | init q ∈ rectCell a b c d ∧
      lastCoord q = f (init q 0) * g (init q 1)} := by
  have hrect : S.Definable 3 {q : Space 3 | init q ∈ rectCell a b c d} :=
    S.definable_cons 2 (IsCell.definable S (isCell_rectCell S hab hcd))
  have hmul := definable_mulCoordinate_graphOn S hf hg
  have hi := lemma_3_1_i_proof S hrect hmul
  convert hi using 1
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, graphOn]
  exact and_congr_right (fun _ => eq_comm)

/-- With continuous factors, the multiplicative surface is literally an
index-two `IsCell.graph` over the rectangular index-two base. -/
theorem isCell_mulGraph (S : OMinStructure) {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo c d))
    (hab : a < b) (hcd : c < d) :
    IsCell S 3 (operationGraph (fun x y => x * y) f g (Ioo a b) (Ioo c d)) 2 := by
  rw [operationGraph_eq_rectGraph]
  apply IsCell.graph (f := fun p : Space 2 => f (p 0) * g (p 1))
    (isCell_rectCell S hab hcd)
  · exact (hfc.comp (continuous_apply 0).continuousOn
      (fun (p : Space 2) (hp : p ∈ rectCell a b c d) => (mem_rectCell_iff.mp hp).1)).mul
      (hgc.comp (continuous_apply 1).continuousOn
        (fun (p : Space 2) (hp : p ∈ rectCell a b c d) => (mem_rectCell_iff.mp hp).2))
  · exact definable_mulRectGraph S hf hg hab hcd

/-- Combined cell and rectification statement for the bounded multiplicative
surface. -/
theorem isCell_and_finiteJRectification_mulGraph_of_bounded
    (S : OMinStructure) {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo c d))
    (hab : a < b) (hcd : c < d)
    (hbdd : Bornology.IsBounded
      (operationGraph (fun x y => x * y) f g (Ioo a b) (Ioo c d))) :
    IsCell S 3 (operationGraph (fun x y => x * y) f g (Ioo a b) (Ioo c d)) 2 ∧
      Ruled.FiniteJRectification
        (operationGraph (fun x y => x * y) f g (Ioo a b) (Ioo c d)) 2 :=
  ⟨isCell_mulGraph S hf hg hfc hgc hab hcd,
    finiteJRectification_mulGraph_of_bounded S hf hg hbdd⟩

/-- A concrete non-ruled example: `z = √x * √y` over `(0,1)²`. -/
theorem finiteJRectification_sqrtMulGraph (S : OMinStructure) :
    Ruled.FiniteJRectification
      (operationGraph (fun x y => x * y) Real.sqrt Real.sqrt (Ioo 0 1) (Ioo 0 1)) 2 := by
  apply finiteJRectification_mulGraph_of_definable S
    (Ruled.definable_graphF_sqrt S) (Ruled.definable_graphF_sqrt S)
    (by norm_num) (by norm_num) 1 1
  · intro t ht
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr ht.2.le
  · intro t ht
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr ht.2.le

end
end SurfaceOp
end CountingOMinimal

#print axioms CountingOMinimal.SurfaceOp.definable_graphOn_mul
#print axioms CountingOMinimal.SurfaceOp.definable_mulCoordinate_graphOn
#print axioms CountingOMinimal.SurfaceOp.definable_mulRectGraph
#print axioms CountingOMinimal.SurfaceOp.isCell_mulGraph
#print axioms CountingOMinimal.SurfaceOp.isCell_and_finiteJRectification_mulGraph_of_bounded
#print axioms CountingOMinimal.SurfaceOp.finiteJRectification_sqrtMulGraph
