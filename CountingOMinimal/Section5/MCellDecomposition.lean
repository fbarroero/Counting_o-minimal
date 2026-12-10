/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the M-cell decomposition route — Theorem 3.8's bookkeeping, base case and induction steps

Paper context: §5, Proposition 5.6, through `Section5/FiniteCharts.lean` and
`Section5/LipschitzCells.lean`.  The plan (Fornasiero–Vasquez Rifo, arXiv:1011.1629, Theorem 3.8
and Corollary 4.5) is: decompose a bounded definable cell finitely into `M`-cells, and use that an
`M`-function on an `M`-cell is Lipschitz; then `Section5/LipschitzCells.lean` finishes.

This file machine-checks everything on that route *except* the two geometric inputs:

* `IsJRectifiable.raise`, `.raise_one` — pad an `e`-chart by dummy unit intervals to any `d ≥ e`;
  needed because Theorem 3.8 outputs pieces of intrinsic index `e ≤ d`;
* `IsPermutedBoundedLipschitzCellPiece`, `isHJRctifiable_of_finite_permutedBoundedLipschitzCellCover`
  — the Theorem-3.8-shaped cover: finitely many pieces, each a bounded Lipschitz cell of intrinsic
  index `e ≤ d` up to a separate ambient isometry (so coordinate permutations are allowed);
* `finiteBoundedLipschitzParametrization_of_finite_exact_cover`,
  `finiteBoundedLipschitzParametrization_of_finite_permutedCover`,
  `finiteLipschitzCellChartsFromTwo_of_permuted` and
  `proposition_5_6_of_finitePermutedLipschitzCellChartsFromTwo` — the adapters to the landed
  reductions, ending in Proposition 5.6 verbatim;
* `finitePermutedBoundedLipschitzCellCover_of_definable_one` — the **base case, unconditional**:
  a bounded definable subset of `ℝ` has a finite cover by Lipschitz point/interval cells;
* `FiniteBoundedLipschitzCellCover.graph`, `.band`, `.band_of_isBounded`, `.ereBand` and the
  permuted versions `FinitePermutedBoundedLipschitzCellCover.graph/.band/.band_of_isBounded/.ereBand`,
  with `snocRealIsometry` and its image lemmas — the **induction steps**: a finite cover lifts
  through the `graph`, band and EReal-band constructors, with intrinsic indices increasing by the
  right amount and the isometries extended by the identity in the last coordinate.

Not proved here, as the member reports: the higher-dimensional *flatness/coordinate-choice* part of
Theorem 3.8 (producing the cover) and the `M`-function ⇒ Lipschitz conversion (Corollary 4.5, via
Whitney arcs).  With those two, `BoundedPositiveProperCellExactRectifiable` follows through the
landed reductions and Proposition 5.6 is proved verbatim.

Provenance: swarm `smxek4d9l`, member m6; every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section5.GraphCharts
import CountingOMinimal.Section5.LipschitzCells
import CountingOMinimal.Section5.RuledSurfaces

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Add a dummy unit-interval parameter to a Lipschitz chart. This raises the
formal rectifiability dimension without changing the image. -/
theorem IsJRectifiable.raise_one {n e : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A e) : IsJRectifiable A (e + 1) := by
  obtain ⟨B, L, φ, hB, hφ, himage⟩ := hA
  refine ⟨verticalUnitDomain B, L, fun u => φ (init u),
    isBounded_verticalUnitDomain hB, ?_, ?_⟩
  · have hmaps : MapsTo (@init e) (verticalUnitDomain B) B := fun _ hu => hu.1
    simpa only [Function.comp_def, mul_one] using
      hφ.comp lipschitzWith_init.lipschitzOnWith hmaps
  · rw [← himage]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨init u, hu.1, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨snocPt b (1 / 2 : ℝ), ⟨?_, ?_, ?_⟩, ?_⟩
      · simpa using hb
      · simp
      · norm_num [verticalUnitDomain]
      · norm_num

/-- A bounded-domain Lipschitz image at dimension `e` is also one at every
formal dimension `d ≥ e`; dummy parameters are simply ignored. -/
theorem IsJRectifiable.raise {n d e : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A e) (hed : e ≤ d) : IsJRectifiable A d := by
  induction d, hed using Nat.le_induction with
  | base => exact hA
  | succ d hed ih => exact ih.raise_one

/-- One piece of a permuted bounded Lipschitz-cell cover, allowing its intrinsic
index to be smaller than the target dimension. -/
def IsPermutedBoundedLipschitzCellPiece {n : ℕ} (A : Set (Space n)) (d : ℕ) : Prop :=
  ∃ (e : ℕ) (C : Set (Space n)) (σ : Space n ≃ᵢ Space n),
    e ≤ d ∧ IsBoundedLipschitzCell n C e ∧ A = σ '' C

theorem IsPermutedBoundedLipschitzCellPiece.isJRectifiable {n d : ℕ}
    {A : Set (Space n)} (hA : IsPermutedBoundedLipschitzCellPiece A d) :
    IsJRectifiable A d := by
  obtain ⟨e, C, σ, hed, hC, rfl⟩ := hA
  exact (hC.isJRectifiable.image_isometryEquiv σ).raise hed

/-- The Theorem-3.8-shaped input: a finite exact cover by bounded Lipschitz cells,
each after its own ambient isometry, of intrinsic index at most `d`. -/
def FinitePermutedBoundedLipschitzCellCover {n : ℕ} (A : Set (Space n)) (d : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Finite ∧ A = ⋃₀ T ∧
    ∀ B ∈ T, IsPermutedBoundedLipschitzCellPiece B d

/-- Such a cover gives finite exact rectifiability at the target dimension. -/
theorem isHJRctifiable_of_finite_permutedBoundedLipschitzCellCover {n d : ℕ}
    {A : Set (Space n)} (hA : FinitePermutedBoundedLipschitzCellCover A d) :
    IsHJRctifiable A d := by
  obtain ⟨T, hTf, hAT, hT⟩ := hA
  exact isHJRctifiable_of_finite_exact_cover hTf
    (fun B hB => (hT B hB).isJRectifiable) hAT

/-- Reindex a finite exact family of Lipschitz charts by `Fin k`. -/
theorem finiteBoundedLipschitzParametrization_of_finite_exact_cover {n d : ℕ}
    {A : Set (Space n)} {T : Set (Set (Space n))}
    (hTf : T.Finite) (hAT : A = ⋃₀ T)
    (hT : ∀ B ∈ T, IsJRectifiable B d) :
    FiniteBoundedLipschitzParametrization (d := d) A := by
  classical
  letI : Fintype T := hTf.fintype
  let k := Fintype.card T
  let e : Fin k ≃ T := (Fintype.equivFin T).symm
  have hrect : ∀ i : Fin k, IsJRectifiable (e i : Set (Space n)) d :=
    fun i => hT (e i) (e i).property
  choose B L φ hB hφ himage using hrect
  refine ⟨k, B, L, φ, hB, hφ, ?_⟩
  rw [hAT]
  ext x
  simp only [mem_sUnion, mem_iUnion]
  constructor
  · rintro ⟨C, hCT, hxC⟩
    let i : Fin k := Fintype.equivFin T ⟨C, hCT⟩
    have hei : e i = ⟨C, hCT⟩ := by simp [i, e]
    refine ⟨i, ?_⟩
    rw [himage i]
    rw [hei]
    exact hxC
  · rintro ⟨i, hi⟩
    refine ⟨(e i : Set (Space n)), (e i).property, ?_⟩
    rw [← himage i]
    exact hi

/-- A finite permuted bounded Lipschitz-cell cover gives the exact finite-chart
interface already consumed by `Section5/FiniteCharts.lean`. -/
theorem finiteBoundedLipschitzParametrization_of_finite_permutedCover {n d : ℕ}
    {A : Set (Space n)} (hA : FinitePermutedBoundedLipschitzCellCover A d) :
    FiniteBoundedLipschitzParametrization (d := d) A := by
  obtain ⟨T, hTf, hAT, hT⟩ := hA
  exact finiteBoundedLipschitzParametrization_of_finite_exact_cover hTf hAT
    (fun B hB => (hT B hB).isJRectifiable)

/-- The remaining geometric input in its native permuted-cell form. -/
def FinitePermutedLipschitzCellChartsFromTwo (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)} {d : ℕ}, IsCell S n C d →
    2 ≤ d → d < n → Bornology.IsBounded C →
      FinitePermutedBoundedLipschitzCellCover C d

/-- The permuted-cell input is sufficient for the landed finite-chart hypothesis. -/
theorem finiteLipschitzCellChartsFromTwo_of_permuted
    (S : OMinStructure) (regular : FinitePermutedLipschitzCellChartsFromTwo S) :
    FiniteLipschitzCellChartsFromTwo S := by
  intro n C d hC hd hdn hCbdd
  exact finiteBoundedLipschitzParametrization_of_finite_permutedCover
    (regular hC hd hdn hCbdd)

/-- Proposition 5.6 verbatim from a finite permuted bounded Lipschitz-cell
cover of every bounded proper cell of index at least two. -/
theorem proposition_5_6_of_finitePermutedLipschitzCellChartsFromTwo
    (S : OMinStructure) (regular : FinitePermutedLipschitzCellChartsFromTwo S)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_finiteLipschitzCellChartsFromTwo S
    (finiteLipschitzCellChartsFromTwo_of_permuted S regular) hdef hbdd hdim hd

/-- A finite exact cover by standard bounded Lipschitz cells of one fixed index. -/
def FiniteBoundedLipschitzCellCover {n : ℕ} (A : Set (Space n)) (d : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Finite ∧ A = ⋃₀ T ∧
    ∀ B ∈ T, IsBoundedLipschitzCell n B d

/-- A single bounded Lipschitz cell is such a cover. -/
theorem IsBoundedLipschitzCell.finiteCover {n d : ℕ} {A : Set (Space n)}
    (hA : IsBoundedLipschitzCell n A d) : FiniteBoundedLipschitzCellCover A d := by
  refine ⟨{A}, Set.finite_singleton A, by simp, ?_⟩
  simpa using hA

/-- The standard fixed-index cover embeds in the permuted variable-index interface. -/
theorem FiniteBoundedLipschitzCellCover.toPermuted {n d : ℕ} {A : Set (Space n)}
    (hA : FiniteBoundedLipschitzCellCover A d) :
    FinitePermutedBoundedLipschitzCellCover A d := by
  obtain ⟨T, hTf, hAT, hT⟩ := hA
  refine ⟨T, hTf, hAT, fun B hB => ⟨d, B, IsometryEquiv.refl _, le_rfl, hT B hB, ?_⟩⟩
  change B = id '' B
  exact (Set.image_id B).symm

/-- Extend an ambient isometry by the identity on the last coordinate. -/
def snocRealIsometry {n : ℕ} (σ : Space n ≃ᵢ Space n) :
    Space (n + 1) ≃ᵢ Space (n + 1) :=
  (MonotoneGraph.prodRealIsometry n).symm.trans
    ((MonotoneGraph.prodIsometry σ (IsometryEquiv.refl ℝ)).trans
      (MonotoneGraph.prodRealIsometry n))

lemma snocRealIsometry_apply {n : ℕ} (σ : Space n ≃ᵢ Space n)
    (x : Space n) (t : ℝ) :
    snocRealIsometry σ (snocPt x t) = snocPt (σ x) t := by
  have hs : (MonotoneGraph.prodRealIsometry n).symm (snocPt x t) = (x, t) := by
    apply (MonotoneGraph.prodRealIsometry n).injective
    simp [MonotoneGraph.prodRealIsometry_apply]
  unfold snocRealIsometry
  simp only [IsometryEquiv.trans_apply]
  rw [hs]
  change MonotoneGraph.prodRealIsometry n (σ x, t) = _
  exact MonotoneGraph.prodRealIsometry_apply n (σ x) t

/-- The real graph over a subset of `Space n`. -/
def mCellGraph {n : ℕ} (X : Set (Space n)) (f : Space n → ℝ) : Set (Space (n + 1)) :=
  {p | init p ∈ X ∧ lastCoord p = f (init p)}

/-- The open real band over a subset of `Space n`. -/
def mCellRealBand {n : ℕ} (X : Set (Space n)) (f g : Space n → ℝ) :
    Set (Space (n + 1)) :=
  {p | init p ∈ X ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p)}

lemma snocRealIsometry_image_mCellGraph {n : ℕ} (σ : Space n ≃ᵢ Space n)
    (C : Set (Space n)) (f : Space n → ℝ) :
    snocRealIsometry σ '' mCellGraph C (fun x => f (σ x)) =
      mCellGraph (σ '' C) f := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [← snocPt_init_lastCoord q, snocRealIsometry_apply]
    simp only [mCellGraph, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
    exact ⟨⟨init q, hq.1, rfl⟩, hq.2⟩
  · intro hp
    change init p ∈ σ '' C ∧ lastCoord p = f (init p) at hp
    obtain ⟨x, hxC, hxσ⟩ := hp.1
    refine ⟨snocPt x (lastCoord p), ?_, ?_⟩
    · simp only [mCellGraph, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
      exact ⟨hxC, by rw [hxσ]; exact hp.2⟩
    · rw [snocRealIsometry_apply, hxσ]
      exact snocPt_init_lastCoord p

lemma snocRealIsometry_image_mCellRealBand {n : ℕ} (σ : Space n ≃ᵢ Space n)
    (C : Set (Space n)) (f g : Space n → ℝ) :
    snocRealIsometry σ '' mCellRealBand C (fun x => f (σ x)) (fun x => g (σ x)) =
      mCellRealBand (σ '' C) f g := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [← snocPt_init_lastCoord q, snocRealIsometry_apply]
    simp only [mCellRealBand, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
    exact ⟨⟨init q, hq.1, rfl⟩, hq.2⟩
  · intro hp
    change init p ∈ σ '' C ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p) at hp
    obtain ⟨x, hxC, hxσ⟩ := hp.1
    refine ⟨snocPt x (lastCoord p), ?_, ?_⟩
    · simp only [mCellRealBand, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
      exact ⟨hxC, by rw [hxσ]; exact hp.2⟩
    · rw [snocRealIsometry_apply, hxσ]
      exact snocPt_init_lastCoord p

/-- **Graph induction step.** Lift a finite bounded-Lipschitz-cell cover of the
base through a Lipschitz graph constructor. -/
theorem FiniteBoundedLipschitzCellCover.graph {n d : ℕ} {X : Set (Space n)}
    {f : Space n → ℝ} {K : NNReal} (hX : FiniteBoundedLipschitzCellCover X d)
    (hf : LipschitzOnWith K f X) : FiniteBoundedLipschitzCellCover (mCellGraph X f) d := by
  obtain ⟨T, hTf, hXT, hT⟩ := hX
  have hsub : ∀ Y ∈ T, Y ⊆ X := by
    intro Y hYT x hx
    rw [hXT]
    exact Set.mem_sUnion.mpr ⟨Y, hYT, hx⟩
  refine ⟨(fun Y => mCellGraph Y f) '' T, hTf.image _, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      change init p ∈ X ∧ lastCoord p = f (init p) at hp
      have hip : init p ∈ ⋃₀ T := by rw [← hXT]; exact hp.1
      obtain ⟨Y, hYT, hipY⟩ := Set.mem_sUnion.mp hip
      refine ⟨mCellGraph Y f, ⟨Y, hYT, rfl⟩, hipY, hp.2⟩
    · intro hp
      obtain ⟨Z, ⟨Y, hYT, rfl⟩, hpZ⟩ := Set.mem_sUnion.mp hp
      change init p ∈ Y ∧ lastCoord p = f (init p) at hpZ
      change init p ∈ X ∧ lastCoord p = f (init p)
      exact ⟨hsub Y hYT hpZ.1, hpZ.2⟩
  · rintro Z ⟨Y, hYT, rfl⟩
    exact (hT Y hYT).graph (hf.mono (hsub Y hYT))

/-- **Band induction step.** Lift a finite bounded-Lipschitz-cell cover of the
base through a band with bounded Lipschitz endpoints. -/
theorem FiniteBoundedLipschitzCellCover.band {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → ℝ} {Kf Kg R : NNReal}
    (hX : FiniteBoundedLipschitzCellCover X d)
    (hf : LipschitzOnWith Kf f X) (hg : LipschitzOnWith Kg g X)
    (hfb : ∀ x ∈ X, |f x| ≤ (R : ℝ)) (hgb : ∀ x ∈ X, |g x| ≤ (R : ℝ))
    (hfg : ∀ x ∈ X, f x < g x) :
    FiniteBoundedLipschitzCellCover (mCellRealBand X f g) (d + 1) := by
  obtain ⟨T, hTf, hXT, hT⟩ := hX
  have hsub : ∀ Y ∈ T, Y ⊆ X := by
    intro Y hYT x hx
    rw [hXT]
    exact Set.mem_sUnion.mpr ⟨Y, hYT, hx⟩
  refine ⟨(fun Y => mCellRealBand Y f g) '' T, hTf.image _, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      change init p ∈ X ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p) at hp
      have hip : init p ∈ ⋃₀ T := by rw [← hXT]; exact hp.1
      obtain ⟨Y, hYT, hipY⟩ := Set.mem_sUnion.mp hip
      exact Set.mem_sUnion.mpr
        ⟨mCellRealBand Y f g, ⟨Y, hYT, rfl⟩, hipY, hp.2⟩
    · intro hp
      obtain ⟨Z, ⟨Y, hYT, rfl⟩, hpZ⟩ := Set.mem_sUnion.mp hp
      change init p ∈ Y ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p) at hpZ
      change init p ∈ X ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p)
      exact ⟨hsub Y hYT hpZ.1, hpZ.2⟩
  · rintro Z ⟨Y, hYT, rfl⟩
    exact (hT Y hYT).band (hf.mono (hsub Y hYT)) (hg.mono (hsub Y hYT))
      (fun x hx => hfb x (hsub Y hYT hx)) (fun x hx => hgb x (hsub Y hYT hx))
      (fun x hx => hfg x (hsub Y hYT hx))

/-- Boundedness of a real band supplies the endpoint bounds, so they need not
be separate hypotheses of the induction step. -/
theorem FiniteBoundedLipschitzCellCover.band_of_isBounded {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → ℝ} {Kf Kg : NNReal}
    (hX : FiniteBoundedLipschitzCellCover X d)
    (hf : LipschitzOnWith Kf f X) (hg : LipschitzOnWith Kg g X)
    (hfg : ∀ x ∈ X, f x < g x)
    (hbdd : Bornology.IsBounded (mCellRealBand X f g)) :
    FiniteBoundedLipschitzCellCover (mCellRealBand X f g) (d + 1) := by
  change Bornology.IsBounded (Ruled.realBand X f g) at hbdd
  obtain ⟨M, hM0, hM⟩ := Ruled.bounded_endpoints_of_realBand hfg hbdd
  let R : NNReal := ⟨M, hM0⟩
  exact hX.band hf hg (R := R) (fun x hx => (hM x hx).1) (fun x hx => (hM x hx).2) hfg

/-- **Actual `IsCell.ivl` induction shape.** A bounded EReal-valued band lifts a
finite base cover when its realified endpoints are Lipschitz. -/
theorem FiniteBoundedLipschitzCellCover.ereBand {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → EReal} {Kf Kg : NNReal}
    (hX : FiniteBoundedLipschitzCellCover X d)
    (hf : LipschitzOnWith Kf (fun x => (f x).toReal) X)
    (hg : LipschitzOnWith Kg (fun x => (g x).toReal) X)
    (hfg : ∀ x ∈ X, f x < g x) (hbdd : Bornology.IsBounded (Ruled.ereBand X f g)) :
    FiniteBoundedLipschitzCellCover (Ruled.ereBand X f g) (d + 1) := by
  have hfin : ∀ x ∈ X, f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ g x ≠ ⊤ ∧ g x ≠ ⊥ :=
    fun x hx => Ruled.finite_endpoints_of_bounded_ereBand hfg hbdd x hx
  have hset : Ruled.realBand X (fun x => (f x).toReal) (fun x => (g x).toReal) =
      Ruled.ereBand X f g := Ruled.realBand_toReal_eq_ereBand hfin
  have hfg' : ∀ x ∈ X, (f x).toReal < (g x).toReal := by
    intro x hx
    have hfc : (((f x).toReal : ℝ) : EReal) = f x :=
      EReal.coe_toReal (hfin x hx).1 (hfin x hx).2.1
    have hgc : (((g x).toReal : ℝ) : EReal) = g x :=
      EReal.coe_toReal (hfin x hx).2.2.1 (hfin x hx).2.2.2
    have h := hfg x hx
    rw [← hfc, ← hgc, EReal.coe_lt_coe_iff] at h
    exact h
  have hbdd' : Bornology.IsBounded
      (Ruled.realBand X (fun x => (f x).toReal) (fun x => (g x).toReal)) := by
    rw [hset]
    exact hbdd
  rw [← hset]
  exact hX.band_of_isBounded hf hg hfg' hbdd'

/-- **Permuted graph induction step.** Different base pieces may use different
coordinate changes; the graph pieces use their last-coordinate extensions. -/
theorem FinitePermutedBoundedLipschitzCellCover.graph {n d : ℕ} {X : Set (Space n)}
    {f : Space n → ℝ} {K : NNReal} (hX : FinitePermutedBoundedLipschitzCellCover X d)
    (hf : LipschitzOnWith K f X) :
    FinitePermutedBoundedLipschitzCellCover (mCellGraph X f) d := by
  obtain ⟨T, hTf, hXT, hT⟩ := hX
  have hsub : ∀ B ∈ T, B ⊆ X := by
    intro B hBT x hx
    rw [hXT]
    exact Set.mem_sUnion.mpr ⟨B, hBT, hx⟩
  refine ⟨(fun B => mCellGraph B f) '' T, hTf.image _, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      change init p ∈ X ∧ lastCoord p = f (init p) at hp
      have hip : init p ∈ ⋃₀ T := by rw [← hXT]; exact hp.1
      obtain ⟨B, hBT, hipB⟩ := Set.mem_sUnion.mp hip
      exact Set.mem_sUnion.mpr ⟨mCellGraph B f, ⟨B, hBT, rfl⟩, hipB, hp.2⟩
    · intro hp
      obtain ⟨Z, ⟨B, hBT, rfl⟩, hpZ⟩ := Set.mem_sUnion.mp hp
      change init p ∈ B ∧ lastCoord p = f (init p) at hpZ
      exact ⟨hsub B hBT hpZ.1, hpZ.2⟩
  · rintro Z ⟨B, hBT, rfl⟩
    obtain ⟨e, C, σ, hed, hC, hBA⟩ := hT B hBT
    have hmaps : MapsTo σ C X := by
      intro x hx
      apply hsub B hBT
      rw [hBA]
      exact ⟨x, hx, rfl⟩
    have hfσ : LipschitzOnWith K (fun x => f (σ x)) C := by
      simpa only [Function.comp_def, mul_one] using
        hf.comp σ.isometry.lipschitzWith.lipschitzOnWith hmaps
    refine ⟨e, mCellGraph C (fun x => f (σ x)), snocRealIsometry σ, hed,
      hC.graph hfσ, ?_⟩
    calc
      mCellGraph B f = mCellGraph (σ '' C) f := congrArg (fun Y => mCellGraph Y f) hBA
      _ = snocRealIsometry σ '' mCellGraph C (fun x => f (σ x)) :=
        (snocRealIsometry_image_mCellGraph σ C f).symm

/-- **Permuted band induction step.** -/
theorem FinitePermutedBoundedLipschitzCellCover.band {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → ℝ} {Kf Kg R : NNReal}
    (hX : FinitePermutedBoundedLipschitzCellCover X d)
    (hf : LipschitzOnWith Kf f X) (hg : LipschitzOnWith Kg g X)
    (hfb : ∀ x ∈ X, |f x| ≤ (R : ℝ)) (hgb : ∀ x ∈ X, |g x| ≤ (R : ℝ))
    (hfg : ∀ x ∈ X, f x < g x) :
    FinitePermutedBoundedLipschitzCellCover (mCellRealBand X f g) (d + 1) := by
  obtain ⟨T, hTf, hXT, hT⟩ := hX
  have hsub : ∀ B ∈ T, B ⊆ X := by
    intro B hBT x hx
    rw [hXT]
    exact Set.mem_sUnion.mpr ⟨B, hBT, hx⟩
  refine ⟨(fun B => mCellRealBand B f g) '' T, hTf.image _, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      change init p ∈ X ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p) at hp
      have hip : init p ∈ ⋃₀ T := by rw [← hXT]; exact hp.1
      obtain ⟨B, hBT, hipB⟩ := Set.mem_sUnion.mp hip
      exact Set.mem_sUnion.mpr
        ⟨mCellRealBand B f g, ⟨B, hBT, rfl⟩, hipB, hp.2⟩
    · intro hp
      obtain ⟨Z, ⟨B, hBT, rfl⟩, hpZ⟩ := Set.mem_sUnion.mp hp
      change init p ∈ B ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p) at hpZ
      exact ⟨hsub B hBT hpZ.1, hpZ.2⟩
  · rintro Z ⟨B, hBT, rfl⟩
    obtain ⟨e, C, σ, hed, hC, hBA⟩ := hT B hBT
    have hmaps : MapsTo σ C X := by
      intro x hx
      apply hsub B hBT
      rw [hBA]
      exact ⟨x, hx, rfl⟩
    have hfσ : LipschitzOnWith Kf (fun x => f (σ x)) C := by
      simpa only [Function.comp_def, mul_one] using
        hf.comp σ.isometry.lipschitzWith.lipschitzOnWith hmaps
    have hgσ : LipschitzOnWith Kg (fun x => g (σ x)) C := by
      simpa only [Function.comp_def, mul_one] using
        hg.comp σ.isometry.lipschitzWith.lipschitzOnWith hmaps
    refine ⟨e + 1,
      mCellRealBand C (fun x => f (σ x)) (fun x => g (σ x)),
      snocRealIsometry σ, Nat.add_le_add_right hed 1,
      hC.band hfσ hgσ (fun x hx => hfb (σ x) (hmaps hx))
        (fun x hx => hgb (σ x) (hmaps hx)) (fun x hx => hfg (σ x) (hmaps hx)), ?_⟩
    calc
      mCellRealBand B f g = mCellRealBand (σ '' C) f g :=
        congrArg (fun Y => mCellRealBand Y f g) hBA
      _ = snocRealIsometry σ ''
          mCellRealBand C (fun x => f (σ x)) (fun x => g (σ x)) :=
        (snocRealIsometry_image_mCellRealBand σ C f g).symm

/-- Boundedness supplies endpoint bounds for the permuted band lift as well. -/
theorem FinitePermutedBoundedLipschitzCellCover.band_of_isBounded {n d : ℕ}
    {X : Set (Space n)} {f g : Space n → ℝ} {Kf Kg : NNReal}
    (hX : FinitePermutedBoundedLipschitzCellCover X d)
    (hf : LipschitzOnWith Kf f X) (hg : LipschitzOnWith Kg g X)
    (hfg : ∀ x ∈ X, f x < g x)
    (hbdd : Bornology.IsBounded (mCellRealBand X f g)) :
    FinitePermutedBoundedLipschitzCellCover (mCellRealBand X f g) (d + 1) := by
  change Bornology.IsBounded (Ruled.realBand X f g) at hbdd
  obtain ⟨M, hM0, hM⟩ := Ruled.bounded_endpoints_of_realBand hfg hbdd
  let R : NNReal := ⟨M, hM0⟩
  exact hX.band hf hg (R := R) (fun x hx => (hM x hx).1) (fun x hx => (hM x hx).2) hfg

/-- The actual EReal-endpoint band constructor over a permuted base cover. -/
theorem FinitePermutedBoundedLipschitzCellCover.ereBand {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → EReal} {Kf Kg : NNReal}
    (hX : FinitePermutedBoundedLipschitzCellCover X d)
    (hf : LipschitzOnWith Kf (fun x => (f x).toReal) X)
    (hg : LipschitzOnWith Kg (fun x => (g x).toReal) X)
    (hfg : ∀ x ∈ X, f x < g x) (hbdd : Bornology.IsBounded (Ruled.ereBand X f g)) :
    FinitePermutedBoundedLipschitzCellCover (Ruled.ereBand X f g) (d + 1) := by
  have hfin : ∀ x ∈ X, f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ g x ≠ ⊤ ∧ g x ≠ ⊥ :=
    fun x hx => Ruled.finite_endpoints_of_bounded_ereBand hfg hbdd x hx
  have hset : Ruled.realBand X (fun x => (f x).toReal) (fun x => (g x).toReal) =
      Ruled.ereBand X f g := Ruled.realBand_toReal_eq_ereBand hfin
  have hfg' : ∀ x ∈ X, (f x).toReal < (g x).toReal := by
    intro x hx
    have hfc : (((f x).toReal : ℝ) : EReal) = f x :=
      EReal.coe_toReal (hfin x hx).1 (hfin x hx).2.1
    have hgc : (((g x).toReal : ℝ) : EReal) = g x :=
      EReal.coe_toReal (hfin x hx).2.2.1 (hfin x hx).2.2.2
    have h := hfg x hx
    rw [← hfc, ← hgc, EReal.coe_lt_coe_iff] at h
    exact h
  have hbdd' : Bornology.IsBounded
      (Ruled.realBand X (fun x => (f x).toReal) (fun x => (g x).toReal)) := by
    rw [hset]
    exact hbdd
  rw [← hset]
  exact hX.band_of_isBounded hf hg hfg' hbdd'

/-- Boundedness forces the lower endpoint of an EReal interval away from `-∞`
and its upper endpoint away from `+∞`. -/
lemma finite_endpoints_of_bounded_eivl {l u : EReal} (hlu : l < u)
    (hbdd : Bornology.IsBounded (eivl l u)) : l ≠ ⊥ ∧ u ≠ ⊤ := by
  let X : Set (Space 0) := Set.univ
  let F : Space 0 → EReal := fun _ => l
  let G : Space 0 → EReal := fun _ => u
  have hset : Ruled.ereBand X F G = eivl l u := by
    ext p
    simp [Ruled.ereBand, eivl, X, F, G, lastCoord]
  have hband : Bornology.IsBounded (Ruled.ereBand X F G) := by
    rw [hset]
    exact hbdd
  have hfin := Ruled.finite_endpoints_of_bounded_ereBand
    (X := X) (f := F) (g := G) (fun _ _ => hlu) hband
    (fun i => i.elim0) (Set.mem_univ _)
  exact ⟨hfin.2.1, hfin.2.2.1⟩

/-- A bounded EReal interval cell is a bounded Lipschitz interval cell. -/
lemma isBoundedLipschitzCell_eivl {l u : EReal} (hlu : l < u)
    (hbdd : Bornology.IsBounded (eivl l u)) :
    IsBoundedLipschitzCell 1 (eivl l u) 1 := by
  have hfin : l ≠ ⊤ ∧ l ≠ ⊥ ∧ u ≠ ⊤ ∧ u ≠ ⊥ := by
    refine ⟨?_, (finite_endpoints_of_bounded_eivl hlu hbdd).1,
      (finite_endpoints_of_bounded_eivl hlu hbdd).2, ?_⟩
    · exact ne_top_of_lt hlu
    · exact ne_bot_of_gt hlu
  have hfc : ((l.toReal : ℝ) : EReal) = l := EReal.coe_toReal hfin.1 hfin.2.1
  have hgc : ((u.toReal : ℝ) : EReal) = u := EReal.coe_toReal hfin.2.2.1 hfin.2.2.2
  have hreal : l.toReal < u.toReal := by
    have h := hlu
    rw [← hfc, ← hgc, EReal.coe_lt_coe_iff] at h
    exact h
  have hset : {x : Space 1 | l.toReal < x 0 ∧ x 0 < u.toReal} = eivl l u := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← hfc, EReal.coe_lt_coe_iff]; exact h1,
        by rw [← hgc, EReal.coe_lt_coe_iff]; exact h2⟩
    · rintro ⟨h1, h2⟩
      have h1' := h1
      have h2' := h2
      rw [← hfc, EReal.coe_lt_coe_iff] at h1'
      rw [← hgc, EReal.coe_lt_coe_iff] at h2'
      exact ⟨h1', h2'⟩
  rw [← hset]
  exact IsBoundedLipschitzCell.interval l.toReal u.toReal hreal

/-- Every bounded cell of `Space 1` is a standard bounded Lipschitz point or
interval, hence one permuted piece of index at most one. -/
theorem isPermutedBoundedLipschitzCellPiece_of_isCell_one
    (S : OMinStructure) {C : Set (Space 1)} {e : ℕ} (hC : IsCell S 1 C e)
    (hbdd : Bornology.IsBounded C) : IsPermutedBoundedLipschitzCellPiece C 1 := by
  rcases isCell_one_cases hC with ⟨r, rfl⟩ | ⟨l, u, hlu, rfl⟩
  · refine ⟨0, singl r, IsometryEquiv.refl _, Nat.zero_le _, .point r, ?_⟩
    change singl r = id '' singl r
    exact (Set.image_id _).symm
  · refine ⟨1, eivl l u, IsometryEquiv.refl _, le_rfl,
      isBoundedLipschitzCell_eivl hlu hbdd, ?_⟩
    change eivl l u = id '' eivl l u
    exact (Set.image_id _).symm

/-- **Base case of the finite M-cell decomposition.** Every bounded definable
subset of `Space 1` has a finite exact cover by bounded Lipschitz point and
interval cells (with the identity coordinate change on each piece). -/
theorem finitePermutedBoundedLipschitzCellCover_of_definable_one
    (S : OMinStructure) {A : Set (Space 1)} (hA : S.IsDefinable 1 A)
    (hbdd : Bornology.IsBounded A) : FinitePermutedBoundedLipschitzCellCover A 1 := by
  classical
  obtain ⟨D, hD⟩ := cellDecomposition_pos_unconditional (S := S) 1 (by omega) A hA
  let T : Set (Set (Space 1)) := {C | C ∈ D ∧ C ⊆ A}
  have hTf : T.Finite := D.finite_toSet.subset (fun C hC => hC.1)
  have hAT : A = ⋃₀ T := by
    ext x
    constructor
    · intro hxA
      obtain ⟨C, hCD, hxC⟩ := hD.2.2.1 x
      rcases hD.2.2.2 C hCD with hCA | hdisj
      · exact Set.mem_sUnion.mpr ⟨C, ⟨hCD, hCA⟩, hxC⟩
      · exact (Set.disjoint_left.mp hdisj hxC hxA).elim
    · intro hx
      obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
      exact hC.2 hxC
  refine ⟨T, hTf, hAT, fun C hC => ?_⟩
  obtain ⟨e, hCe⟩ := hD.1 C hC.1
  exact isPermutedBoundedLipschitzCellPiece_of_isCell_one S hCe (hbdd.subset hC.2)

end

end CountingOMinimal

#print axioms CountingOMinimal.IsJRectifiable.raise_one
#print axioms CountingOMinimal.IsJRectifiable.raise
#print axioms CountingOMinimal.IsPermutedBoundedLipschitzCellPiece.isJRectifiable
#print axioms CountingOMinimal.isHJRctifiable_of_finite_permutedBoundedLipschitzCellCover
#print axioms CountingOMinimal.finiteBoundedLipschitzParametrization_of_finite_exact_cover
#print axioms CountingOMinimal.finiteBoundedLipschitzParametrization_of_finite_permutedCover
#print axioms CountingOMinimal.finiteLipschitzCellChartsFromTwo_of_permuted
#print axioms CountingOMinimal.proposition_5_6_of_finitePermutedLipschitzCellChartsFromTwo
#print axioms CountingOMinimal.IsBoundedLipschitzCell.finiteCover
#print axioms CountingOMinimal.FiniteBoundedLipschitzCellCover.toPermuted
#print axioms CountingOMinimal.FiniteBoundedLipschitzCellCover.graph
#print axioms CountingOMinimal.FiniteBoundedLipschitzCellCover.band
#print axioms CountingOMinimal.FiniteBoundedLipschitzCellCover.band_of_isBounded
#print axioms CountingOMinimal.FiniteBoundedLipschitzCellCover.ereBand
#print axioms CountingOMinimal.finite_endpoints_of_bounded_eivl
#print axioms CountingOMinimal.isBoundedLipschitzCell_eivl
#print axioms CountingOMinimal.isPermutedBoundedLipschitzCellPiece_of_isCell_one
#print axioms CountingOMinimal.finitePermutedBoundedLipschitzCellCover_of_definable_one
#print axioms CountingOMinimal.snocRealIsometry_apply
#print axioms CountingOMinimal.snocRealIsometry_image_mCellGraph
#print axioms CountingOMinimal.snocRealIsometry_image_mCellRealBand
#print axioms CountingOMinimal.FinitePermutedBoundedLipschitzCellCover.graph
#print axioms CountingOMinimal.FinitePermutedBoundedLipschitzCellCover.band
#print axioms CountingOMinimal.FinitePermutedBoundedLipschitzCellCover.band_of_isBounded
#print axioms CountingOMinimal.FinitePermutedBoundedLipschitzCellCover.ereBand
