/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: a band over a curve has a finite exact cover by Lipschitz graph pieces

Paper context: §5, Proposition 5.6.  `Section5/GraphCharts.lean` converts a finite exact cover of a
bounded cell by bounded Lipschitz graph pieces into Proposition 5.6; `Extras/Supplements/Section5/TwoDim.lean` and
`Extras/Supplements/Section5/GraphOverBand.lean` settle the band and graph-over-band shapes as *rectifiability* and
*finiteness*.  This file settles the band shape in the **strongest** form, in any ambient dimension
and with no regularity on the endpoints:

* `MCellBand.finiteGraphCover_ereBand_cell_base_one` — for a cell `X ⊆ Space n` of index 1 and any
  `f < g` with bounded `EReal` band `Ruled.ereBand X f g`, the band has a finite exact cover by
  `IsBoundedLipschitzGraphPiece (d := 2)` pieces;
* `MCellBand.finiteGraphCover_cell_of_index_one`, `finiteGraphCover_curve_of_definable`,
  `finiteGraphCover_curve_of_regular` — finite index-1 graph-piece covers of one-cells (via the
  monotonicity breakpoints and the signed-speed charts);
* the lift lemmas `FiniteBoundedLipschitzGraphCover.realBand`, `.ruledRealBand`, `.ereBand` and
  `IsBoundedLipschitzGraphPiece.realBand`.

Why the band shape is *easy* in this form: parameterising the band by `(x, t) ∈ B × ℝ`, the band's
height coordinate becomes a **base** coordinate and the graph function is `q ∘ init`, Lipschitz on the
parameter set.  The wildness of the endpoints only makes that parameter set an arbitrary bounded set,
which a graph piece allows.  Boundedness turns the `EReal` endpoints into real ones
(`Ruled.finite_endpoints_of_bounded_ereBand`).

Provenance: swarm `smxfd0g23`, member m2; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.GraphCharts
import Extras.Supplements.Section5.TwoDim
import CountingOMinimal.Section5.LipschitzCells
import CountingOMinimal.Section5.RuledSurfaces
import CountingOMinimal.Section5.MCellDecomposition
import Extras.Supplements.Section5.MCellCoordinateChoice

namespace CountingOMinimal
namespace MCellBand

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

@[simp] theorem prodIsometry_apply {α β γ δ : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    [PseudoEMetricSpace γ] [PseudoEMetricSpace δ]
    (e : α ≃ᵢ γ) (e' : β ≃ᵢ δ) (p : α × β) :
    MonotoneGraph.prodIsometry e e' p = (e p.1, e' p.2) := rfl

/-- Reassociate a product while moving the middle real factor to the end. -/
def prodMiddleRealIsometry (α β : Type*) [PseudoMetricSpace α] [PseudoMetricSpace β] :
    ((α × ℝ) × β) ≃ᵢ ((α × β) × ℝ) where
  toEquiv :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  isometry_toFun := by
    intro p q
    simp only [Prod.edist_eq]
    ac_rfl

@[simp] theorem prodMiddleRealIsometry_apply {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p : (α × ℝ) × β) :
    prodMiddleRealIsometry α β p = ((p.1.1, p.2), p.1.2) := rfl

/-- Move the last parameter of a graph behind its graph coordinates, apply `e`
to the old graph, and put the parameter back as the last coordinate. -/
def graphBandIsometry {d n k : ℕ} (e : Space (d + k) ≃ᵢ Space n) :
    Space ((d + 1) + k) ≃ᵢ Space (n + 1) :=
  (Fin.appendIsometry (d + 1) k).symm |>.trans
    ((MonotoneGraph.prodIsometry (MonotoneGraph.prodRealIsometry d).symm
      (IsometryEquiv.refl (Space k))).trans
      ((prodMiddleRealIsometry (Space d) (Space k)).trans
        ((MonotoneGraph.prodIsometry (Fin.appendIsometry d k)
          (IsometryEquiv.refl ℝ)).trans
          ((MonotoneGraph.prodIsometry e (IsometryEquiv.refl ℝ)).trans
            (MonotoneGraph.prodRealIsometry n)))))

@[simp] theorem graphBandIsometry_apply {d n k : ℕ} (e : Space (d + k) ≃ᵢ Space n)
    (u : Space (d + 1)) (z : Space k) :
    graphBandIsometry e (pair u z) =
      snocPt (e (pair (init u) z)) (lastCoord u) := by
  have hu : (MonotoneGraph.prodRealIsometry d).symm u = (init u, lastCoord u) := by
    apply (MonotoneGraph.prodRealIsometry d).injective
    change (MonotoneGraph.prodRealIsometry d)
      ((MonotoneGraph.prodRealIsometry d).symm u) =
        (MonotoneGraph.prodRealIsometry d) (init u, lastCoord u)
    rw [IsometryEquiv.apply_symm_apply, MonotoneGraph.prodRealIsometry_apply,
      snocPt_init_lastCoord]
  have huv : (Fin.appendIsometry (d + 1) k).symm (pair u z) = (u, z) := by
    rw [Fin.appendIsometry_symm_apply]
    simp [pair]
  simp [graphBandIsometry, huv, hu, MonotoneGraph.prodRealIsometry_apply, pair]
  change snocPt (e (pair (init u) z)) (lastCoord u) = _
  rfl

/-- Reassociate `(x, (q, t))` as `((x, q), t)`. -/
def prodAssocRealIsometry (α β : Type*) [PseudoMetricSpace α] [PseudoMetricSpace β] :
    (α × (β × ℝ)) ≃ᵢ ((α × β) × ℝ) where
  toEquiv :=
    { toFun := fun p => ((p.1, p.2.1), p.2.2)
      invFun := fun p => (p.1.1, (p.1.2, p.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  isometry_toFun := by
    intro p q
    simp only [Prod.edist_eq]
    ac_rfl

@[simp] theorem prodAssocRealIsometry_apply {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] (p : α × (β × ℝ)) :
    prodAssocRealIsometry α β p = ((p.1, p.2.1), p.2.2) := rfl

/-- Extend a graph isometry by a new last coordinate, without assuming that
its source and target have syntactically equal dimensions. -/
def graphSnocIsometry {d n k : ℕ} (e : Space (d + k) ≃ᵢ Space n) :
    Space (d + (k + 1)) ≃ᵢ Space (n + 1) :=
  (Fin.appendIsometry d (k + 1)).symm |>.trans
    ((MonotoneGraph.prodIsometry (IsometryEquiv.refl (Space d))
      (MonotoneGraph.prodRealIsometry k).symm).trans
      ((prodAssocRealIsometry (Space d) (Space k)).trans
        ((MonotoneGraph.prodIsometry (Fin.appendIsometry d k)
          (IsometryEquiv.refl ℝ)).trans
          ((MonotoneGraph.prodIsometry e (IsometryEquiv.refl ℝ)).trans
            (MonotoneGraph.prodRealIsometry n)))))

@[simp] theorem graphSnocIsometry_apply_pair {d n k : ℕ}
    (e : Space (d + k) ≃ᵢ Space n) (x : Space d) (z : Space (k + 1)) :
    graphSnocIsometry e (pair x z) = snocPt (e (pair x (init z))) (lastCoord z) := by
  have hz : (MonotoneGraph.prodRealIsometry k).symm z = (init z, lastCoord z) := by
    apply (MonotoneGraph.prodRealIsometry k).injective
    change (MonotoneGraph.prodRealIsometry k)
      ((MonotoneGraph.prodRealIsometry k).symm z) =
        (MonotoneGraph.prodRealIsometry k) (init z, lastCoord z)
    rw [IsometryEquiv.apply_symm_apply, MonotoneGraph.prodRealIsometry_apply,
      snocPt_init_lastCoord]
  simp [graphSnocIsometry, hz, MonotoneGraph.prodRealIsometry_apply, pair]
  change snocPt (e (pair x (init z))) (lastCoord z) = _
  rfl

@[simp] theorem graphSnocIsometry_apply_snoc {d n k : ℕ}
    (e : Space (d + k) ≃ᵢ Space n) (w : Space (d + k)) (t : ℝ) :
    graphSnocIsometry e (snocPt w t) = snocPt (e w) t := by
  rw [← pair_fst_snd w, ← pair_snocPt]
  simp

lemma graphSnocIsometry_image_mCellGraph {d n k : ℕ}
    (e : Space (d + k) ≃ᵢ Space n) (C : Set (Space (d + k))) (f : Space n → ℝ) :
    graphSnocIsometry e '' mCellGraph C (fun x => f (e x)) =
      mCellGraph (e '' C) f := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [← snocPt_init_lastCoord q, graphSnocIsometry_apply_snoc]
    simp only [mCellGraph, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
    exact ⟨⟨init q, hq.1, rfl⟩, hq.2⟩
  · intro hp
    change init p ∈ e '' C ∧ lastCoord p = f (init p) at hp
    obtain ⟨x, hxC, hxe⟩ := hp.1
    refine ⟨snocPt x (lastCoord p), ?_, ?_⟩
    · change init (snocPt x (lastCoord p)) ∈ C ∧
        lastCoord (snocPt x (lastCoord p)) = f (e (init (snocPt x (lastCoord p))))
      rw [init_snocPt, lastCoord_snocPt]
      exact ⟨hxC, by rw [hxe]; exact hp.2⟩
    · rw [graphSnocIsometry_apply_snoc, hxe, snocPt_init_lastCoord]

/-- A bounded graph piece lifts through an arbitrary bounded real band.  The two
new parameters are the old graph parameters and the vertical coordinate itself;
in particular, the endpoint functions are not required to be Lipschitz. -/
theorem IsBoundedLipschitzGraphPiece.realBand {d n : ℕ} {X : Set (Space n)}
    (hX : IsBoundedLipschitzGraphPiece (d := d) X) {f g : Space n → ℝ}
    (hbdd : Bornology.IsBounded (TwoDim.realBand X f g)) :
    IsBoundedLipschitzGraphPiece (d := d + 1) (TwoDim.realBand X f g) := by
  obtain ⟨k, e, B, K, q, hB, hq, himage⟩ := hX
  let Φ : Space d → Space n := fun x => e (pair x (q x))
  let D : Set (Space (d + 1)) := {u | init u ∈ B ∧
    f (Φ (init u)) < lastCoord u ∧ lastCoord u < g (Φ (init u))}
  let Q : Space (d + 1) → Space k := fun u => q (init u)
  have hΦmem : ∀ x ∈ B, Φ x ∈ X := by
    intro x hx
    rw [← himage]
    exact ⟨pair x (q x), ⟨by simp [graphOf], by simpa using hx⟩, rfl⟩
  have hY : Bornology.IsBounded (lastCoord '' TwoDim.realBand X f g) :=
    lipschitzWith_lastCoord.isBounded_image hbdd
  have hD : Bornology.IsBounded D := by
    apply Bornology.forall_isBounded_image_eval_iff.1
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · apply hY.subset
      rintro r ⟨u, hu, rfl⟩
      refine ⟨snocPt (Φ (init u)) (lastCoord u), ?_, lastCoord_snocPt _ _⟩
      simp only [TwoDim.realBand, mem_setOf_eq, init_snocPt, lastCoord_snocPt]
      exact ⟨hΦmem _ hu.1, hu.2.1, hu.2.2⟩
    · apply (hB.image_eval j).subset
      rintro r ⟨u, hu, rfl⟩
      exact ⟨init u, hu.1, rfl⟩
  have hQ : LipschitzOnWith K Q D := by
    have hmaps : MapsTo (@init d) D B := fun _ hu => hu.1
    simpa only [Q, Function.comp_def, mul_one] using
      hq.comp lipschitzWith_init.lipschitzOnWith hmaps
  refine ⟨k, graphBandIsometry e, D, K, Q, hD, hQ, ?_⟩
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzgraph : Q (fst z) = snd z := hz.1
    have hzD : fst z ∈ D := hz.2
    rw [← pair_fst_snd z, graphBandIsometry_apply]
    simp only [TwoDim.realBand, mem_setOf_eq, init_snocPt, lastCoord_snocPt]
    have hzQ : q (init (fst z)) = snd z := hzgraph
    rw [← hzQ]
    exact ⟨hΦmem _ hzD.1, hzD.2.1, hzD.2.2⟩
  · intro hp
    have hpX : init p ∈ X := hp.1
    rw [← himage] at hpX
    obtain ⟨w, hw, hew⟩ := hpX
    let x : Space d := fst w
    have hxB : x ∈ B := hw.2
    have hwgraph : q x = snd w := hw.1
    let u : Space (d + 1) := snocPt x (lastCoord p)
    let z : Space ((d + 1) + k) := pair u (q x)
    have hpair : pair x (q x) = w := by
      rw [hwgraph]
      exact pair_fst_snd w
    have hΦx : Φ x = init p := by
      change e (pair x (q x)) = init p
      rw [hpair, hew]
    have huD : u ∈ D := by
      refine ⟨by simpa [u] using hxB, ?_, ?_⟩
      · simpa [u, hΦx] using hp.2.1
      · simpa [u, hΦx] using hp.2.2
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · simp [graphOf, z, Q, u]
    · simpa [z] using huD
    · change graphBandIsometry e (pair u (q x)) = p
      rw [graphBandIsometry_apply]
      simp only [u, init_snocPt, lastCoord_snocPt]
      rw [hpair, hew, snocPt_init_lastCoord]

/-- Finite exact covers by bounded Lipschitz graph pieces of one fixed index. -/
def FiniteBoundedLipschitzGraphCover {n : ℕ} (A : Set (Space n)) (d : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Finite ∧ A = ⋃₀ T ∧
    ∀ B ∈ T, IsBoundedLipschitzGraphPiece (d := d) B

/-- Lift a finite graph-piece cover through an arbitrary bounded real band. -/
theorem FiniteBoundedLipschitzGraphCover.realBand {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → ℝ} (hX : FiniteBoundedLipschitzGraphCover X d)
    (hbdd : Bornology.IsBounded (TwoDim.realBand X f g)) :
    FiniteBoundedLipschitzGraphCover (TwoDim.realBand X f g) (d + 1) := by
  obtain ⟨T, hTf, hXT, hT⟩ := hX
  have hsub : ∀ B ∈ T, B ⊆ X := by
    intro B hBT x hx
    rw [hXT]
    exact Set.mem_sUnion.mpr ⟨B, hBT, hx⟩
  refine ⟨(fun B => TwoDim.realBand B f g) '' T, hTf.image _, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      have hip : init p ∈ ⋃₀ T := by rw [← hXT]; exact hp.1
      obtain ⟨B, hBT, hipB⟩ := Set.mem_sUnion.mp hip
      exact Set.mem_sUnion.mpr
        ⟨TwoDim.realBand B f g, ⟨B, hBT, rfl⟩, hipB, hp.2⟩
    · intro hp
      obtain ⟨Z, ⟨B, hBT, rfl⟩, hpZ⟩ := Set.mem_sUnion.mp hp
      exact ⟨hsub B hBT hpZ.1, hpZ.2⟩
  · rintro Z ⟨B, hBT, rfl⟩
    apply IsBoundedLipschitzGraphPiece.realBand (hT B hBT)
    apply hbdd.subset
    rintro p ⟨hpB, hp⟩
    exact ⟨hsub B hBT hpB, hp⟩

/-- The same lift, in the independent `Ruled` namespace's definitionally equal
real-band notation. -/
theorem FiniteBoundedLipschitzGraphCover.ruledRealBand {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → ℝ} (hX : FiniteBoundedLipschitzGraphCover X d)
    (hbdd : Bornology.IsBounded (Ruled.realBand X f g)) :
    FiniteBoundedLipschitzGraphCover (Ruled.realBand X f g) (d + 1) := by
  change Bornology.IsBounded (TwoDim.realBand X f g) at hbdd
  change FiniteBoundedLipschitzGraphCover (TwoDim.realBand X f g) (d + 1)
  exact hX.realBand hbdd

/-- Actual `EReal`-endpoint interval-cell wrapper.  Boundedness and the strict
endpoint order make both endpoints finite; after realification, no endpoint
regularity is needed. -/
theorem FiniteBoundedLipschitzGraphCover.ereBand {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → EReal} (hX : FiniteBoundedLipschitzGraphCover X d)
    (hfg : ∀ x ∈ X, f x < g x) (hbdd : Bornology.IsBounded (Ruled.ereBand X f g)) :
    FiniteBoundedLipschitzGraphCover (Ruled.ereBand X f g) (d + 1) := by
  have hfin : ∀ x ∈ X, f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ g x ≠ ⊤ ∧ g x ≠ ⊥ :=
    fun x hx => Ruled.finite_endpoints_of_bounded_ereBand hfg hbdd x hx
  have hset : Ruled.realBand X (fun x => (f x).toReal) (fun x => (g x).toReal) =
      Ruled.ereBand X f g := Ruled.realBand_toReal_eq_ereBand hfin
  have hbdd' : Bornology.IsBounded
      (Ruled.realBand X (fun x => (f x).toReal) (fun x => (g x).toReal)) := by
    rwa [hset]
  rw [← hset]
  exact hX.ruledRealBand hbdd'

end

end MCellBand
end CountingOMinimal

#print axioms CountingOMinimal.MCellBand.IsBoundedLipschitzGraphPiece.realBand
#print axioms CountingOMinimal.MCellBand.FiniteBoundedLipschitzGraphCover.realBand
#print axioms CountingOMinimal.MCellBand.FiniteBoundedLipschitzGraphCover.ruledRealBand
#print axioms CountingOMinimal.MCellBand.FiniteBoundedLipschitzGraphCover.ereBand

namespace CountingOMinimal
namespace MCellBand

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Every recursively bounded Lipschitz cell is a bounded Lipschitz graph piece
at the same index.  In the band case the vertical coordinate is used directly
as the new graph parameter, so no additional endpoint regularity is needed. -/
theorem IsBoundedLipschitzCell.toGraphPiece {n d : ℕ} {C : Set (Space n)}
    (hC : CountingOMinimal.IsBoundedLipschitzCell n C d) :
    IsBoundedLipschitzGraphPiece (d := d) C := by
  induction hC with
  | point r =>
      let q : Space 0 → Space 1 := fun _ _ => r
      have hq : LipschitzOnWith 0 q Set.univ := by
        apply LipschitzOnWith.of_dist_le_mul
        intro x _ y _
        simp [q]
      refine ⟨1, IsometryEquiv.refl _, Set.univ, 0, q,
        Bornology.IsBounded.all _, hq, ?_⟩
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change y 0 = r
        have h := hy.1
        change q (fst y) = snd y at h
        have h0 := congrFun h 0
        exact h0.symm
      · intro hx
        refine ⟨x, ⟨?_, Set.mem_univ _⟩, rfl⟩
        change q (fst (m := 0) (n := 1) x) = snd (m := 0) (n := 1) x
        funext i
        rw [Subsingleton.elim i 0]
        exact hx.symm
  | interval a b hab =>
      let B : Set (Space 1) := {x | a < x 0 ∧ x 0 < b}
      let q : Space 1 → Space 0 := fun _ i => i.elim0
      have hq : LipschitzOnWith 0 q B := by
        apply LipschitzOnWith.of_dist_le_mul
        intro x _ y _
        simp [q]
      refine ⟨0, IsometryEquiv.refl _, B, 0, q, ?_, hq, ?_⟩
      · exact isBounded_spaceOne_realIoo a b
      · ext x
        constructor
        · rintro ⟨y, ⟨-, hy⟩, rfl⟩
          exact hy
        · intro hx
          refine ⟨x, ⟨?_, hx⟩, rfl⟩
          funext i
          exact i.elim0
  | @graph n d X f K hX hf ih =>
      obtain ⟨k, e, B, L, q, hB, hq, himage⟩ := ih
      let Φ : Space d → Space n := fun x => e (pair x (q x))
      let Q : Space d → Space (k + 1) := fun x => snocPt (q x) (f (Φ x))
      have hΦmem : ∀ x ∈ B, Φ x ∈ X := by
        intro x hx
        rw [← himage]
        exact ⟨pair x (q x), ⟨by simp [graphOf], by simpa using hx⟩, rfl⟩
      have hpair : LipschitzOnWith (max 1 L) (fun x : Space d => pair x (q x)) B := by
        have h0 := LipschitzWith.id.lipschitzOnWith.prodMk hq
        have h1 := (Fin.appendIsometry d k).isometry.lipschitzWith.comp_lipschitzOnWith h0
        change LipschitzOnWith (1 * max 1 L) (fun x => pair x (q x)) B at h1
        simpa using h1
      have hΦ : LipschitzOnWith (max 1 L) Φ B := by
        have h := e.isometry.lipschitzWith.comp_lipschitzOnWith hpair
        change LipschitzOnWith (1 * max 1 L) Φ B at h
        simpa using h
      have hfΦ : LipschitzOnWith (K * max 1 L) (fun x => f (Φ x)) B := by
        simpa only [Function.comp_def] using hf.comp hΦ hΦmem
      have hQ : LipschitzOnWith (max L (K * max 1 L)) Q B := by
        have h := (MonotoneGraph.prodRealIsometry k).isometry.lipschitzWith.comp_lipschitzOnWith
          (hq.prodMk hfΦ)
        simp only [Function.comp_def, MonotoneGraph.prodRealIsometry_apply] at h
        change LipschitzOnWith (1 * max L (K * max 1 L)) Q B at h
        simpa using h
      refine ⟨k + 1, graphSnocIsometry e, B, max L (K * max 1 L), Q, hB, hQ, ?_⟩
      have hsource : graphOf Q ∩ {p | fst p ∈ B} =
          mCellGraph (graphOf q ∩ {p | fst p ∈ B}) (fun w => f (e w)) := by
        ext z
        have hfst : fst z = fst (init z) := rfl
        have hsnd : snd (init z) = init (snd z) := rfl
        have hzsl : lastCoord (snd z) = lastCoord z := by
          apply congrArg z
          apply Fin.ext
          simp
        constructor
        · intro hz
          have hzQ : Q (fst z) = snd z := hz.1
          change snocPt (q (fst z)) (f (Φ (fst z))) = snd z at hzQ
          have hzq0 : q (fst z) = init (snd z) := by
            simpa only [init_snocPt] using congrArg init hzQ
          have hzq : q (fst (init z)) = snd (init z) := by
            rw [← hfst, hsnd]
            exact hzq0
          have hzinit : pair (fst z) (q (fst z)) = init z := by
            rw [hfst, hzq]
            exact pair_fst_snd (init z)
          have hzlast : f (Φ (fst z)) = lastCoord z := by
            have h := congrArg lastCoord hzQ
            simp only [lastCoord_snocPt] at h
            rwa [hzsl] at h
          refine ⟨⟨hzq, ?_⟩, ?_⟩
          · change fst (init z) ∈ B
            rw [← hfst]
            exact hz.2
          · change lastCoord z = f (e (init z))
            calc
              lastCoord z = f (Φ (fst z)) := hzlast.symm
              _ = f (e (init z)) := by
                change f (e (pair (fst z) (q (fst z)))) = f (e (init z))
                rw [hzinit]
        · intro hz
          have hzq : q (fst (init z)) = snd (init z) := hz.1.1
          have hzq0 : q (fst z) = init (snd z) := by
            rw [hfst, ← hsnd]
            exact hzq
          have hzinit : pair (fst z) (q (fst z)) = init z := by
            rw [hfst, hzq]
            exact pair_fst_snd (init z)
          have hzlast : f (Φ (fst z)) = lastCoord z := by
            change f (e (pair (fst z) (q (fst z)))) = lastCoord z
            rw [hzinit]
            exact hz.2.symm
          refine ⟨?_, ?_⟩
          · change snocPt (q (fst z)) (f (Φ (fst z))) = snd z
            rw [← snocPt_init_lastCoord (snd z), hzq0, hzlast, hzsl]
          · change fst z ∈ B
            rw [hfst]
            exact hz.1.2
      rw [hsource]
      exact (graphSnocIsometry_image_mCellGraph e (graphOf q ∩ {p | fst p ∈ B}) f).trans
        (congrArg (fun Y => mCellGraph Y f) himage)
  | @band n d X f g Kf Kg R hX hf hg hfb hgb hfg ih =>
      change IsBoundedLipschitzGraphPiece (d := d + 1) (TwoDim.realBand X f g)
      apply IsBoundedLipschitzGraphPiece.realBand ih
      exact (CountingOMinimal.IsBoundedLipschitzCell.band hX hf hg hfb hgb hfg).isBounded

end

end MCellBand
end CountingOMinimal

namespace CountingOMinimal
namespace MCellBand

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- A graph piece transports through an ambient isometry. -/
theorem IsBoundedLipschitzGraphPiece.imageIsometry {m n d : ℕ} {A : Set (Space m)}
    (hA : IsBoundedLipschitzGraphPiece (d := d) A) (τ : Space m ≃ᵢ Space n) :
    IsBoundedLipschitzGraphPiece (d := d) (τ '' A) := by
  obtain ⟨k, e, B, K, q, hB, hq, himage⟩ := hA
  refine ⟨k, e.trans τ, B, K, q, hB, hq, ?_⟩
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨e z, ?_, rfl⟩
    rw [← himage]
    exact ⟨z, hz, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← himage] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, hz, rfl⟩

/-- An index-zero recursively bounded Lipschitz cell is a singleton. -/
theorem IsBoundedLipschitzCell.eq_singleton_of_index_zero_aux {n d : ℕ} {C : Set (Space n)}
    (hC : CountingOMinimal.IsBoundedLipschitzCell n C d) (hd : d = 0) : ∃ p, C = {p} := by
  induction hC with
  | point r =>
      refine ⟨fun _ => r, ?_⟩
      ext x
      constructor
      · intro hx
        apply Set.mem_singleton_iff.mpr
        funext i
        rw [Subsingleton.elim i 0]
        exact hx
      · intro hx
        have hx' : x = (fun _ => r) := Set.mem_singleton_iff.mp hx
        exact congrFun hx' 0
  | interval a b hab => omega
  | @graph n d X f K hX hf ih =>
      obtain ⟨x, hx⟩ := ih hd
      subst X
      refine ⟨snocPt x (f x), ?_⟩
      ext p
      constructor
      · intro hp
        apply Set.mem_singleton_iff.mpr
        have hi : init p = x := Set.mem_singleton_iff.mp hp.1
        have hp2 := hp.2
        rw [hi] at hp2
        rw [← snocPt_init_lastCoord p, hi, hp2]
      · intro hp
        have hp' : p = snocPt x (f x) := Set.mem_singleton_iff.mp hp
        subst p
        change init (snocPt x (f x)) ∈ {x} ∧
          lastCoord (snocPt x (f x)) = f (init (snocPt x (f x)))
        rw [init_snocPt, lastCoord_snocPt]
        exact ⟨Set.mem_singleton x, rfl⟩
  | band hX hf hg hfb hgb hfg ih => omega

theorem IsBoundedLipschitzCell.eq_singleton_of_index_zero {n : ℕ} {C : Set (Space n)}
    (hC : CountingOMinimal.IsBoundedLipschitzCell n C 0) : ∃ p, C = {p} :=
  IsBoundedLipschitzCell.eq_singleton_of_index_zero_aux hC rfl

/-- A singleton in positive ambient dimension is a bounded Lipschitz graph piece
at formal index one (its parameter base is allowed to be a singleton). -/
theorem isBoundedLipschitzGraphPiece_singleton {n : ℕ} (p : Space n) (hn : 1 ≤ n) :
    IsBoundedLipschitzGraphPiece (d := 1) ({p} : Set (Space n)) := by
  let k := n - 1
  have hnk : 1 + k = n := by dsimp [k]; omega
  let E : Space (1 + k) ≃ᵢ Space n := (Fin.appendIsometry 1 k).symm.trans
    (Fin.appendIsometryOfEq (X := ℝ) hnk)
  let a : Space (1 + k) := E.symm p
  let q : Space 1 → Space k := fun _ => snd a
  have hq : LipschitzOnWith 0 q {fst a} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _ y _
    simp [q]
  refine ⟨k, E, {fst a}, 0, q, Bornology.isBounded_singleton, hq, ?_⟩
  ext z
  constructor
  · rintro ⟨w, ⟨hwg, hwb⟩, rfl⟩
    have hfw : fst w = fst a := Set.mem_singleton_iff.mp hwb
    have hsw : snd w = snd a := by
      change q (fst w) = snd w at hwg
      exact hwg.symm
    have hwa : w = a := by
      rw [← pair_fst_snd w, ← pair_fst_snd a, hfw, hsw]
    apply Set.mem_singleton_iff.mpr
    rw [hwa]
    exact E.apply_symm_apply p
  · intro hz
    have hzp : z = p := Set.mem_singleton_iff.mp hz
    subst z
    refine ⟨a, ⟨?_, Set.mem_singleton (fst a)⟩, E.apply_symm_apply p⟩
    exact rfl

/-- A permuted bounded Lipschitz cell piece of index at most one is a bounded
Lipschitz graph piece at exact index one. -/
theorem IsPermutedBoundedLipschitzCellPiece.toGraphPiece_one {n : ℕ}
    {A : Set (Space n)} (hn : 1 ≤ n)
    (hA : IsPermutedBoundedLipschitzCellPiece A 1) :
    IsBoundedLipschitzGraphPiece (d := 1) A := by
  obtain ⟨e, C, σ, he, hC, rfl⟩ := hA
  have he' : e = 0 ∨ e = 1 := by omega
  rcases he' with rfl | rfl
  · obtain ⟨p, rfl⟩ := IsBoundedLipschitzCell.eq_singleton_of_index_zero hC
    rw [Set.image_singleton]
    exact isBoundedLipschitzGraphPiece_singleton (σ p) hn
  · exact IsBoundedLipschitzGraphPiece.imageIsometry
      (IsBoundedLipschitzCell.toGraphPiece hC) σ

/-- Convert a finite permuted curve-cell cover into a finite exact graph-piece
cover at exact index one. -/
theorem FinitePermutedBoundedLipschitzCellCover.toGraphCover_one {n : ℕ}
    {X : Set (Space n)} (hn : 1 ≤ n)
    (hX : FinitePermutedBoundedLipschitzCellCover X 1) :
    FiniteBoundedLipschitzGraphCover X 1 := by
  obtain ⟨T, hTf, hXT, hT⟩ := hX
  exact ⟨T, hTf, hXT, fun B hB =>
    IsPermutedBoundedLipschitzCellPiece.toGraphPiece_one hn (hT B hB)⟩

/-- Boundedness of an `EReal` band implies boundedness of its base. -/
theorem isBounded_base_of_bounded_ereBand {n : ℕ} {X : Set (Space n)}
    {f g : Space n → EReal} (hfg : ∀ x ∈ X, f x < g x)
    (hbdd : Bornology.IsBounded (Ruled.ereBand X f g)) :
    Bornology.IsBounded X := by
  have hb := lipschitzWith_init.isBounded_image hbdd
  have himage : init '' Ruled.ereBand X f g = X := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq.1
    · intro hx
      obtain ⟨t, htf, htg⟩ := EReal.exists_between_coe_real (hfg x hx)
      refine ⟨snocPt x t, ?_, init_snocPt _ _⟩
      simp only [Ruled.ereBand, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
      exact ⟨hx, htf, htg⟩
  rwa [himage] at hb

/-- General band step at index one, reducing only to a permuted curve-cell
cover.  No endpoint regularity or definability is used. -/
theorem finiteGraphCover_ereBand_of_base_permutedCover {n : ℕ} {X : Set (Space n)}
    (hn : 1 ≤ n) (hX : FinitePermutedBoundedLipschitzCellCover X 1)
    {f g : Space n → EReal} (hfg : ∀ x ∈ X, f x < g x)
    (hbdd : Bornology.IsBounded (Ruled.ereBand X f g)) :
    FiniteBoundedLipschitzGraphCover (Ruled.ereBand X f g) 2 := by
  exact FiniteBoundedLipschitzGraphCover.ereBand
    (FinitePermutedBoundedLipschitzCellCover.toGraphCover_one hn hX) hfg hbdd

/-- **Planar base-curve capstone.** Every bounded index-two interval cell whose
base is a one-cell in `Space 2` has a finite exact cover by bounded Lipschitz
graph pieces at index two. -/
theorem finiteGraphCover_ereBand_planar_base_one
    (S : OMinStructure) {X : Set (Space 2)} (hX : IsCell S 2 X 1)
    {f g : Space 2 → EReal} (hfg : ∀ x ∈ X, f x < g x)
    (hbdd : Bornology.IsBounded (Ruled.ereBand X f g)) :
    FiniteBoundedLipschitzGraphCover (Ruled.ereBand X f g) 2 := by
  have hXbdd : Bornology.IsBounded X := isBounded_base_of_bounded_ereBand hfg hbdd
  have hcover : FinitePermutedBoundedLipschitzCellCover X 1 :=
    MCellCoordinateChoice.finitePermutedBoundedLipschitzCellCover_cell_two_of_index_le_one
      S hX le_rfl hXbdd
  exact finiteGraphCover_ereBand_of_base_permutedCover (by omega) hcover hfg hbdd

end

end MCellBand
end CountingOMinimal

#print axioms CountingOMinimal.MCellBand.IsBoundedLipschitzCell.eq_singleton_of_index_zero
#print axioms CountingOMinimal.MCellBand.IsPermutedBoundedLipschitzCellPiece.toGraphPiece_one
#print axioms CountingOMinimal.MCellBand.FinitePermutedBoundedLipschitzCellCover.toGraphCover_one
#print axioms CountingOMinimal.MCellBand.isBounded_base_of_bounded_ereBand
#print axioms CountingOMinimal.MCellBand.finiteGraphCover_ereBand_of_base_permutedCover
#print axioms CountingOMinimal.MCellBand.finiteGraphCover_ereBand_planar_base_one

namespace CountingOMinimal
namespace MCellBand

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- If a normalized coordinate strictly increases, the corresponding original
coordinate is injective on the interval. -/
lemma injOn_coord_of_strictMonoOn_scaled {m : ℕ} {γ : ℝ → Space (m + 1)}
    (j : Fin (m + 1)) (s : ℝ) {I : Set ℝ}
    (h : StrictMonoOn (fun t => s * γ t j) I) : InjOn (fun t => γ t j) I := by
  intro x hx y hy hxy
  apply h.injOn hx hy
  change s * γ x j = s * γ y j
  exact congrArg (fun r => s * r) hxy

/-- Signed scalar multiplication by `1` or `-1` preserves distance. -/
lemma dist_scaled_of_sign {s : ℝ} (hs : s = 1 ∨ s = -1) (x y : ℝ) :
    dist (s * x) (s * y) = dist x y := by
  rcases hs with rfl | rfl <;> simp [Real.dist_eq, abs_sub_comm]

/-- A maximal normalized coordinate controls distances of all other original
coordinates, in either order. -/
lemma dist_coord_le_of_increment_max {m : ℕ} {γ : ℝ → Space (m + 1)}
    {σ : Fin (m + 1) → ℝ} {I : Set ℝ} (j : Fin (m + 1))
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) I)
    (hmax : ∀ i, ∀ s ∈ I, ∀ t ∈ I, s < t →
      σ i * γ t i - σ i * γ s i ≤ σ j * γ t j - σ j * γ s j)
    (i : Fin (m + 1)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    dist (γ s i) (γ t i) ≤ dist (γ s j) (γ t j) := by
  have hordered : ∀ u ∈ I, ∀ v ∈ I, u < v →
      dist (γ u i) (γ v i) ≤ dist (γ u j) (γ v j) := by
    intro u hu v hv huv
    have hqi : 0 ≤ σ i * γ v i - σ i * γ u i :=
      sub_nonneg.mpr (hmono i hu hv huv.le)
    have hqj : 0 ≤ σ j * γ v j - σ j * γ u j :=
      sub_nonneg.mpr (hmono j hu hv huv.le)
    have hd : dist (σ i * γ u i) (σ i * γ v i) ≤
        dist (σ j * γ u j) (σ j * γ v j) := by
      rw [Real.dist_eq, Real.dist_eq,
        abs_sub_comm (σ i * γ u i) (σ i * γ v i),
        abs_sub_comm (σ j * γ u j) (σ j * γ v j),
        abs_of_nonneg hqi, abs_of_nonneg hqj]
      exact hmax i u hu v hv huv
    calc
      dist (γ u i) (γ v i) = dist (σ i * γ u i) (σ i * γ v i) :=
        (dist_scaled_of_sign (hσ i) _ _).symm
      _ ≤ dist (σ j * γ u j) (σ j * γ v j) := hd
      _ = dist (γ u j) (γ v j) := dist_scaled_of_sign (hσ j) _ _
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hordered s hs t ht hst
  · simp
  · rw [dist_comm, dist_comm (γ s j) (γ t j)]
    exact hordered t ht s hs hts

/-- Parameter permutation sending coordinate zero to `j` and the successor
coordinates to the complementary coordinates above `j`. -/
def pivotPerm {m : ℕ} (j : Fin (m + 1)) : Fin (1 + m) ≃ Fin (m + 1) :=
  (finCongr (by omega : 1 + m = m + 1)).trans
    ((finSuccEquiv m).trans (finSuccEquiv' j).symm)

@[simp] theorem pivotPerm_zero {m : ℕ} (j : Fin (m + 1)) : pivotPerm j 0 = j := by
  simp [pivotPerm]

@[simp] theorem pivotPerm_succ {m : ℕ} (j : Fin (m + 1)) (k : Fin m) :
    pivotPerm j (finCongr (by omega : m + 1 = 1 + m) k.succ) = j.succAbove k := by
  simp [pivotPerm]

@[simp] theorem pivotPerm_symm_j {m : ℕ} (j : Fin (m + 1)) :
    (pivotPerm j).symm j = 0 := by
  apply (pivotPerm j).injective
  simp

@[simp] theorem pivotPerm_symm_succAbove {m : ℕ} (j : Fin (m + 1)) (k : Fin m) :
    (pivotPerm j).symm (j.succAbove k) =
      finCongr (by omega : m + 1 = 1 + m) k.succ := by
  apply (pivotPerm j).injective
  simpa using (pivotPerm_succ j k).symm

/-- On a nontrivial interval, a strictly/constant trichotomy and increment
maximality give a finite one-dimensional Lipschitz graph-piece cover of the
curve.  No derivative or continuity hypothesis appears. -/
theorem finiteGraphCover_curve_of_selected {m : ℕ} {γ : ℝ → Space (m + 1)}
    {a b : ℝ} (hab : a < b) (j : Fin (m + 1)) (σ : Fin (m + 1) → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Ioo a b))
    (hcs : ∀ i, (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, σ i * γ s i = σ i * γ t i) ∨
      StrictMonoOn (fun t => σ i * γ t i) (Ioo a b))
    (hmax : ∀ i, ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s < t →
      σ i * γ t i - σ i * γ s i ≤ σ j * γ t j - σ j * γ s j)
    (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    FiniteBoundedLipschitzGraphCover (γ '' Ioo a b) 1 := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  let mid : ℝ := (a + b) / 2
  have hleft : (a + mid) / 2 ∈ Ioo a b := by
    dsimp [mid]
    exact ⟨by linarith, by linarith [hmid.1]⟩
  have hright : (mid + b) / 2 ∈ Ioo a b := by
    dsimp [mid]
    exact ⟨by linarith [hmid.2], by linarith⟩
  rcases hcs j with hconst | hstrict
  · have hconstAll : ∀ i, ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, γ s i = γ t i := by
      intro i s hs t ht
      have hqi : σ i * γ s i = σ i * γ t i := by
        rcases hcs i with hci | hmi
        · exact hci s hs t ht
        · exfalso
          have hpos : σ i * γ ((a + mid) / 2) i < σ i * γ mid i := by
            apply hmi hleft hmid
            dsimp [mid]
            linarith
          have hle := hmax i ((a + mid) / 2) hleft mid hmid (by
            dsimp [mid]
            linarith)
          have hjeq := hconst ((a + mid) / 2) hleft mid hmid
          linarith
      have hsame := hqi
      rcases hσ i with hi | hi <;> rw [hi] at hsame <;> linarith
    have himage : γ '' Ioo a b = {γ mid} := by
      apply Set.Subset.antisymm
      · rintro p ⟨s, hs, rfl⟩
        apply Set.mem_singleton_iff.mpr
        funext i
        exact hconstAll i s hs mid hmid
      · intro p hp
        have hp' : p = γ mid := Set.mem_singleton_iff.mp hp
        subst p
        exact ⟨mid, hmid, rfl⟩
    rw [himage]
    refine ⟨{{γ mid}}, Set.finite_singleton _, by simp, ?_⟩
    intro B hB
    rw [Set.mem_singleton_iff] at hB
    subst B
    exact isBoundedLipschitzGraphPiece_singleton (γ mid) (by omega)
  · have hjinj : InjOn (fun t => γ t j) (Ioo a b) :=
      injOn_coord_of_strictMonoOn_scaled j (σ j) hstrict
    let Breal : Set ℝ := (fun t => γ t j) '' Ioo a b
    let B : Set (Space 1) := {u | u 0 ∈ Breal}
    let q : Space 1 → Space m := fun u k =>
      γ (invFunOn (fun t => γ t j) (Ioo a b) (u 0)) (j.succAbove k)
    have heval : LipschitzWith 1 (fun p : Space (m + 1) => p j) := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simpa using dist_le_pi_dist u v j
    have hBreal : Bornology.IsBounded Breal := by
      have hb := heval.isBounded_image hbdd
      have himage : (fun p : Space (m + 1) => p j) '' (γ '' Ioo a b) = Breal := by
        rw [Set.image_image]
      rwa [himage] at hb
    have hB : Bornology.IsBounded B := by
      apply Bornology.forall_isBounded_image_eval_iff.1
      intro i
      fin_cases i
      change Bornology.IsBounded ((fun u : Space 1 => u 0) '' B)
      have himage : (fun u : Space 1 => u 0) '' B = Breal := by
        ext r
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro hr
          let u : Space 1 := fun _ => r
          exact ⟨u, hr, rfl⟩
      rwa [himage]
    have hmem : ∀ u ∈ B, invFunOn (fun t => γ t j) (Ioo a b) (u 0) ∈ Ioo a b :=
      fun u hu => invFunOn_mem hu
    have heq : ∀ u ∈ B, γ (invFunOn (fun t => γ t j) (Ioo a b) (u 0)) j = u 0 :=
      fun u hu => invFunOn_eq hu
    have hq : LipschitzOnWith 1 q B := by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1 * dist u v)).2
      intro k
      have hd := dist_coord_le_of_increment_max j hσ hmono hmax (j.succAbove k)
        (hmem u hu) (hmem v hv)
      rw [heq u hu, heq v hv] at hd
      have huv : dist (u 0) (v 0) ≤ dist u v := dist_le_pi_dist u v 0
      have hdk : dist (q u k) (q v k) ≤ dist (u 0) (v 0) := by
        simpa only [q, Real.dist_eq, abs_sub_comm] using hd
      exact hdk.trans (by simpa using huv)
    let E : Space (1 + m) ≃ᵢ Space (m + 1) :=
      IsometryEquiv.piCongrLeft (Y := fun _ : Fin (m + 1) => ℝ) (pivotPerm j)
    have hEval : ∀ u ∈ B, E (pair u (q u)) =
        γ (invFunOn (fun t => γ t j) (Ioo a b) (u 0)) := by
      intro u hu
      dsimp only [E]
      funext i
      refine Fin.succAboveCases j ?_ (fun k => ?_) i
      · simp only [IsometryEquiv.piCongrLeft_apply, eq_rec_constant, pivotPerm_symm_j]
        change u 0 = γ (invFunOn (fun t => γ t j) (Ioo a b) (u 0)) j
        exact (heq u hu).symm
      · simp only [IsometryEquiv.piCongrLeft_apply, eq_rec_constant,
          pivotPerm_symm_succAbove]
        rw [show finCongr (by omega : m + 1 = 1 + m) k.succ = Fin.natAdd 1 k from by
          apply Fin.ext
          simp [Fin.natAdd, Fin.succ, Nat.add_comm]]
        simp [pair, q]
    have hset : E '' (graphOf q ∩ {p | fst p ∈ B}) = γ '' Ioo a b := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzq : q (fst z) = snd z := hz.1
        have hzz : z = pair (fst z) (q (fst z)) := by rw [hzq, pair_fst_snd]
        rw [hzz, hEval _ hz.2]
        exact ⟨invFunOn (fun t => γ t j) (Ioo a b) ((fst z) 0), hmem _ hz.2, rfl⟩
      · intro hp
        obtain ⟨t, ht, htp⟩ := hp
        subst p
        let u : Space 1 := fun _ => γ t j
        have hu : u ∈ B := ⟨t, ht, by simp [u, Breal, B]⟩
        refine ⟨pair u (q u), ⟨?_, hu⟩, ?_⟩
        · change q (fst (pair u (q u))) = snd (pair u (q u))
          simp
        · rw [hEval u hu]
          congr 1
          exact (hjinj ht (hmem u hu) (heq u hu).symm).symm
    refine ⟨{E '' (graphOf q ∩ {p | fst p ∈ B})}, Set.finite_singleton _, ?_, ?_⟩
    · simpa only [sUnion_singleton] using hset.symm
    · intro A hA
      rw [Set.mem_singleton_iff] at hA
      subst A
      exact ⟨m, E, B, 1, q, hB, hq, rfl⟩

end

end MCellBand
end CountingOMinimal

#print axioms CountingOMinimal.MCellBand.finiteGraphCover_curve_of_selected

namespace CountingOMinimal
namespace MCellBand

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Change a strict/constant trichotomy to a sign-normalized monotone
strict/constant trichotomy. -/
lemma exists_sign_normalized {f : ℝ → ℝ} {I : Set ℝ}
    (h : (∀ s ∈ I, ∀ t ∈ I, f s = f t) ∨ StrictMonoOn f I ∨ StrictAntiOn f I) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      MonotoneOn (fun t => s * f t) I ∧
      ((∀ u ∈ I, ∀ v ∈ I, s * f u = s * f v) ∨
        StrictMonoOn (fun t => s * f t) I) := by
  rcases h with hc | hm | ha
  · refine ⟨1, Or.inl rfl, ?_, Or.inl (by simpa only [one_mul] using hc)⟩
    intro u hu v hv huv
    simp only [one_mul]
    rw [hc u hu v hv]
  · refine ⟨1, Or.inl rfl, by simpa only [one_mul] using hm.monotoneOn,
      Or.inr (by simpa only [one_mul] using hm)⟩
  · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · intro u hu v hv huv
      have hle := ha.antitoneOn hu hv huv
      linarith
    · right
      intro u hu v hv huv
      have hlt := ha hu hv huv
      linarith

/-- Totality of ordered increment domination, from a signed regularity
trichotomy of `A - B`. -/
lemma incrementDomination_total_scaled {A B H : ℝ → ℝ} {s : ℝ} {I : Set ℝ}
    (hs : s = 1 ∨ s = -1) (hscale : ∀ t, A t - B t = s * H t)
    (hreg : (∀ u ∈ I, ∀ v ∈ I, H u = H v) ∨ StrictMonoOn H I ∨ StrictAntiOn H I) :
    (∀ x ∈ I, ∀ y ∈ I, x < y → A y - A x ≤ B y - B x) ∨
      (∀ x ∈ I, ∀ y ∈ I, x < y → B y - B x ≤ A y - A x) := by
  have hdiff : ∀ x ∈ I, ∀ y ∈ I, x < y →
      (A y - B y) - (A x - B x) = s * (H y - H x) := by
    intro x hx y hy hxy
    rw [hscale x, hscale y]
    ring
  rcases hreg with hc | hm | ha
  · left
    intro x hx y hy hxy
    have hd := hdiff x hx y hy hxy
    have heq := hc x hx y hy
    rw [heq] at hd
    simp at hd
    linarith
  · rcases hs with rfl | rfl
    · right
      intro x hx y hy hxy
      have hd := hdiff x hx y hy hxy
      have hp := hm hx hy hxy
      linarith
    · left
      intro x hx y hy hxy
      have hd := hdiff x hx y hy hxy
      have hp := hm hx hy hxy
      linarith
  · rcases hs with rfl | rfl
    · left
      intro x hx y hy hxy
      have hd := hdiff x hx y hy hxy
      have hp := ha hx hy hxy
      linarith
    · right
      intro x hx y hy hxy
      have hd := hdiff x hx y hy hxy
      have hp := ha hx hy hxy
      linarith

/-- A common strict/constant trichotomy for the coordinates and all pairwise
sums and differences supplies the maximal-coordinate input for
`finiteGraphCover_curve_of_selected`. -/
theorem finiteGraphCover_curve_of_regular {m : ℕ} {γ : ℝ → Space (m + 1)}
    {a b : ℝ} (hab : a < b)
    (hcoord : ∀ i : Fin (m + 1),
      (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, γ s i = γ t i) ∨
        StrictMonoOn (fun t => γ t i) (Ioo a b) ∨
        StrictAntiOn (fun t => γ t i) (Ioo a b))
    (hsub : ∀ i j : Fin (m + 1),
      (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, γ s i - γ s j = γ t i - γ t j) ∨
        StrictMonoOn (fun t => γ t i - γ t j) (Ioo a b) ∨
        StrictAntiOn (fun t => γ t i - γ t j) (Ioo a b))
    (hadd : ∀ i j : Fin (m + 1),
      (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, γ s i + γ s j = γ t i + γ t j) ∨
        StrictMonoOn (fun t => γ t i + γ t j) (Ioo a b) ∨
        StrictAntiOn (fun t => γ t i + γ t j) (Ioo a b))
    (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    FiniteBoundedLipschitzGraphCover (γ '' Ioo a b) 1 := by
  classical
  have hnorm : ∀ i, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      MonotoneOn (fun t => s * γ t i) (Ioo a b) ∧
      ((∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, s * γ u i = s * γ v i) ∨
        StrictMonoOn (fun t => s * γ t i) (Ioo a b)) :=
    fun i => exists_sign_normalized (hcoord i)
  choose σ hσ hmono hcs using hnorm
  let D : Fin (m + 1) → Fin (m + 1) → Prop := fun i j =>
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s < t →
      σ i * γ t i - σ i * γ s i ≤ σ j * γ t j - σ j * γ s j
  have htotal : ∀ i j, D i j ∨ D j i := by
    intro i j
    rcases hσ i with hi | hi <;> rcases hσ j with hj | hj
    · have h := incrementDomination_total_scaled (s := (1 : ℝ)) (Or.inl rfl)
        (A := fun t => σ i * γ t i) (B := fun t => σ j * γ t j)
        (H := fun t => γ t i - γ t j) (by
          intro t
          rw [hi, hj]
          ring) (hsub i j)
      exact h
    · have h := incrementDomination_total_scaled (s := (1 : ℝ)) (Or.inl rfl)
        (A := fun t => σ i * γ t i) (B := fun t => σ j * γ t j)
        (H := fun t => γ t i + γ t j) (by
          intro t
          rw [hi, hj]
          ring) (hadd i j)
      exact h
    · have h := incrementDomination_total_scaled (s := (-1 : ℝ)) (Or.inr rfl)
        (A := fun t => σ i * γ t i) (B := fun t => σ j * γ t j)
        (H := fun t => γ t i + γ t j) (by
          intro t
          rw [hi, hj]
          ring) (hadd i j)
      exact h
    · have h := incrementDomination_total_scaled (s := (-1 : ℝ)) (Or.inr rfl)
        (A := fun t => σ i * γ t i) (B := fun t => σ j * γ t j)
        (H := fun t => γ t i - γ t j) (by
          intro t
          rw [hi, hj]
          ring) (hsub i j)
      exact h
  letI : LE (Fin (m + 1)) := ⟨D⟩
  letI : IsTrans (Fin (m + 1)) (· ≤ ·) := ⟨fun i j k hij hjk => by
    intro s hs t ht hst
    exact (hij s hs t ht hst).trans (hjk s hs t ht hst)⟩
  obtain ⟨j, hj⟩ := Set.finite_univ.exists_maximal (Set.univ_nonempty : (Set.univ : Set (Fin (m + 1))).Nonempty)
  have hmax : ∀ i, D i j := by
    intro i
    rcases htotal i j with hij | hji
    · exact hij
    · exact hj.2 (Set.mem_univ i) hji
  exact finiteGraphCover_curve_of_selected hab j σ hσ hmono hcs hmax hbdd

end

end MCellBand
end CountingOMinimal

#print axioms CountingOMinimal.MCellBand.finiteGraphCover_curve_of_regular

namespace CountingOMinimal
namespace MCellBand

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- A single graph piece is a finite exact cover at its own index. -/
theorem IsBoundedLipschitzGraphPiece.finiteCover {n d : ℕ} {A : Set (Space n)}
    (hA : IsBoundedLipschitzGraphPiece (d := d) A) :
    FiniteBoundedLipschitzGraphCover A d :=
  ⟨{A}, Set.finite_singleton _, by simp, by simpa using hA⟩

/-- Union of two finite graph-piece covers. -/
theorem FiniteBoundedLipschitzGraphCover.union {n d : ℕ} {A B : Set (Space n)}
    (hA : FiniteBoundedLipschitzGraphCover A d)
    (hB : FiniteBoundedLipschitzGraphCover B d) :
    FiniteBoundedLipschitzGraphCover (A ∪ B) d := by
  obtain ⟨T, hTf, hAT, hT⟩ := hA
  obtain ⟨U, hUf, hBU, hU⟩ := hB
  refine ⟨T ∪ U, hTf.union hUf, ?_, ?_⟩
  · rw [hAT, hBU, sUnion_union]
  · intro C hC
    rcases hC with hCT | hCU
    · exact hT C hCT
    · exact hU C hCU

/-- A positive-dimensional curve point is a graph-piece cover at index one. -/
theorem finiteGraphCover_curve_singleton {m : ℕ} (p : Space (m + 1)) :
    FiniteBoundedLipschitzGraphCover ({p} : Set (Space (m + 1))) 1 :=
  IsBoundedLipschitzGraphPiece.finiteCover
    (isBoundedLipschitzGraphPiece_singleton p (by omega))

/-- Breakpoint induction for finite graph-piece covers of a curve image. -/
theorem finiteGraphCover_curve_of_breakpoint_pieces {m : ℕ} {γ : ℝ → Space (m + 1)}
    (F : Finset ℝ) {a b : ℝ} (hab : a < b)
    (hF : ∀ z ∈ F, a < z ∧ z < b)
    (hpieces : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
      FiniteBoundedLipschitzGraphCover (γ '' Ioo x y) 1) :
    FiniteBoundedLipschitzGraphCover (γ '' Ioo a b) 1 := by
  classical
  induction F using Finset.strongInduction generalizing a b with
  | H F ih =>
      by_cases h0 : F.Nonempty
      · obtain ⟨z, hzF⟩ := h0
        have hzab := hF z hzF
        let FL := F.filter (fun w => w < z)
        let FR := F.filter (fun w => z < w)
        have hFLss : FL ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp [FL]⟩
        have hFRss : FR ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp [FR]⟩
        have hFL : ∀ w ∈ FL, a < w ∧ w < z := by
          intro w hw
          have hw' := Finset.mem_filter.mp hw
          exact ⟨(hF w hw'.1).1, hw'.2⟩
        have hFR : ∀ w ∈ FR, z < w ∧ w < b := by
          intro w hw
          have hw' := Finset.mem_filter.mp hw
          exact ⟨hw'.2, (hF w hw'.1).2⟩
        have hpL : ∀ x y : ℝ, a ≤ x → x < y → y ≤ z →
            (∀ w ∈ FL, ¬ (x < w ∧ w < y)) →
            FiniteBoundedLipschitzGraphCover (γ '' Ioo x y) 1 := by
          intro x y hax hxy hyz havoid
          apply hpieces x y hax hxy (hyz.trans hzab.2.le)
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hwy.2.trans_le hyz⟩) hwy
        have hpR : ∀ x y : ℝ, z ≤ x → x < y → y ≤ b →
            (∀ w ∈ FR, ¬ (x < w ∧ w < y)) →
            FiniteBoundedLipschitzGraphCover (γ '' Ioo x y) 1 := by
          intro x y hzx hxy hyb havoid
          apply hpieces x y (hzab.1.le.trans hzx) hxy hyb
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hzx.trans_lt hwy.1⟩) hwy
        have hL := ih FL hFLss hzab.1 hFL hpL
        have hR := ih FR hFRss hzab.2 hFR hpR
        have hpoint : FiniteBoundedLipschitzGraphCover (γ '' ({z} : Set ℝ)) 1 := by
          rw [Set.image_singleton]
          exact finiteGraphCover_curve_singleton (γ z)
        have hset : γ '' Ioo a b =
            (γ '' Ioo a z ∪ γ '' ({z} : Set ℝ)) ∪ γ '' Ioo z b := by
          ext q
          constructor
          · rintro ⟨t, ht, rfl⟩
            rcases lt_trichotomy t z with htz | hteq | hzt
            · exact Or.inl (Or.inl ⟨t, ⟨ht.1, htz⟩, rfl⟩)
            · subst t
              exact Or.inl (Or.inr ⟨z, Set.mem_singleton z, rfl⟩)
            · exact Or.inr ⟨t, ⟨hzt, ht.2⟩, rfl⟩
          · rintro ((⟨t, ⟨hat, htz⟩, rfl⟩ | ⟨t, ht, rfl⟩) |
              ⟨t, ⟨hzt, htb⟩, rfl⟩)
            · exact ⟨t, ⟨hat, htz.trans hzab.2⟩, rfl⟩
            · rw [Set.mem_singleton_iff.mp ht]
              exact ⟨z, hzab, rfl⟩
            · exact ⟨t, ⟨hzab.1.trans hzt, htb⟩, rfl⟩
        rw [hset]
        exact (hL.union hpoint).union hR
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hpieces
        exact hpieces a b le_rfl hab le_rfl (by simp)

/-- Graph of a sum of real definable functions is definable. -/
lemma definable_graphF_add (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g)) :
    S.Definable 2 (graphF (fun t => f t + g t)) := by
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
  have hadd := definable_graphOn_add hf1 hg1
  rw [← graphF_realFun_eq_graphOn] at hadd
  exact hadd

/-- Graph of a difference of real definable functions is definable. -/
lemma definable_graphF_sub (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g)) :
    S.Definable 2 (graphF (fun t => f t - g t)) := by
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
  have hneg := definable_graphOn_const_mul (S := S) (-1) hg1
  have hsub := definable_graphOn_add hf1 hneg
  rw [← graphF_realFun_eq_graphOn] at hsub
  have heq : (fun t => f t - g t) =
      realFun (fun x : Space 1 => f (x 0) + -1 * g (x 0)) := by
    funext t
    change f t - g t = f t + -1 * g t
    ring
  rw [heq]
  exact hsub

/-- Definable family used for maximal-coordinate monotonicity comparisons. -/
def curveComparisonFamily {m : ℕ} (γ : ℝ → Space (m + 1)) :
    (Fin (m + 1) ⊕ (Fin (m + 1) × Fin (m + 1) × Bool)) → ℝ → ℝ
  | Sum.inl i => fun t => γ t i
  | Sum.inr (i, j, s) => fun t => if s then γ t i + γ t j else γ t i - γ t j

/-- Every bounded curve with definable coordinates on a bounded open interval
has a finite one-dimensional Lipschitz graph-piece cover. -/
theorem finiteGraphCover_curve_of_definable (S : OMinStructure) {m : ℕ}
    {γ : ℝ → Space (m + 1)}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    FiniteBoundedLipschitzGraphCover (γ '' Ioo a b) 1 := by
  classical
  have hfam : ∀ k, S.Definable 2 (graphF (curveComparisonFamily γ k)) := by
    intro k
    rcases k with i | ⟨i, j, s⟩
    · exact hγdef i
    · rcases s
      · exact definable_graphF_sub S (hγdef i) (hγdef j)
      · exact definable_graphF_add S (hγdef i) (hγdef j)
  obtain ⟨F, hF, hregular⟩ := exists_breakpoints_family S hfam hab
  apply finiteGraphCover_curve_of_breakpoint_pieces (γ := γ) F hab hF
  intro x y hax hxy hyb havoid
  have hbdd' : Bornology.IsBounded (γ '' Ioo x y) := by
    apply hbdd.subset
    rintro p ⟨t, ht, rfl⟩
    exact ⟨t, ⟨hax.trans_lt ht.1, ht.2.trans_le hyb⟩, rfl⟩
  apply finiteGraphCover_curve_of_regular hxy
  · intro i
    exact (hregular (Sum.inl i) x y hax hxy hyb havoid).2
  · intro i j
    exact (hregular (Sum.inr (i, j, false)) x y hax hxy hyb havoid).2
  · intro i j
    exact (hregular (Sum.inr (i, j, true)) x y hax hxy hyb havoid).2
  · exact hbdd'

end

end MCellBand
end CountingOMinimal

#print axioms CountingOMinimal.MCellBand.finiteGraphCover_curve_of_definable

namespace CountingOMinimal
namespace MCellBand

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Every bounded one-cell has a finite exact one-dimensional Lipschitz
graph-piece cover. -/
theorem finiteGraphCover_cell_of_index_one (S : OMinStructure) {n : ℕ}
    {X : Set (Space n)} (hX : IsCell S n X 1) (hbdd : Bornology.IsBounded X) :
    FiniteBoundedLipschitzGraphCover X 1 := by
  classical
  cases n with
  | zero =>
      have hn := IsCell.index_le hX
      omega
  | succ m =>
      obtain ⟨φ, hφ, hmaps, hsurj⟩ := IsCell.exists_dmapOn_chart (S := S) hX
      let D : Set (Space 1) := {v : Space 1 | -1 < v 0 ∧ v 0 < 1}
      let κ : Space 1 → Space 1 := fun v _ => ccKinv (v 0)
      let Φ : Space 1 → Space (m + 1) := fun v => φ (κ v)
      have hκ : DMapOn S D κ := dmapOn_ccKinv
      have hΦ : DMapOn S D Φ := definableMap_comp S hκ hφ (fun v hv => Set.mem_univ _)
      have hD : S.Definable 1 D := definable_of_DMapOn S hκ
      let f : Fin (m + 1) → Space 1 → ℝ := fun i v => Φ v i
      let γ : ℝ → Space (m + 1) := fun t i => OneDim.scalarExtension D (f i) t
      have hf (i : Fin (m + 1)) : DMapOn S D (fun v : Space 1 => (fun _ : Fin 1 => f i v)) := by
        exact definableMap_comp S hΦ (dmapOn_coord S i) (fun v hv => Set.mem_univ _)
      have hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)) := by
        intro i
        change S.Definable 2 (graphF (OneDim.scalarExtension D (f i)))
        rw [OneDim.graphF_scalarExtension]
        exact definable_graphOn_extendReal hD (OneDim.dRealOn_of_dmapOn_spaceOne (hf i))
      have hγ_apply {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : γ t = Φ (OneDim.oneReal t) := by
        funext i
        exact extendReal_of_mem (show OneDim.oneReal t ∈ D from ht)
      have himage : γ '' Ioo (-1 : ℝ) 1 = X := by
        ext p
        constructor
        · rintro ⟨t, ht, rfl⟩
          rw [hγ_apply ht]
          exact hmaps (κ (OneDim.oneReal t))
        · intro hp
          obtain ⟨u, rfl⟩ := hsurj p hp
          let t : ℝ := ccK (u 0)
          have ht : t ∈ Ioo (-1 : ℝ) 1 := by simpa [t] using ccK_mem (u 0)
          refine ⟨t, ht, ?_⟩
          rw [hγ_apply ht]
          change φ (fun _ : Fin 1 => ccKinv (ccK (u 0))) = φ u
          rw [ccKinv_ccK]
          congr 1
          funext i
          rw [Subsingleton.elim i 0]
      have hbddγ : Bornology.IsBounded (γ '' Ioo (-1 : ℝ) 1) := by
        rwa [himage]
      have hcover := finiteGraphCover_curve_of_definable S hγdef
        (by norm_num : (-1 : ℝ) < 1) hbddγ
      rwa [himage] at hcover

/-- **T2, band over an arbitrary one-cell.** Every bounded `EReal` band whose
base is a one-cell has a finite exact index-two cover by bounded Lipschitz
graph pieces.  No regularity of the defining endpoint functions is required. -/
theorem finiteGraphCover_ereBand_cell_base_one (S : OMinStructure) {n : ℕ}
    {X : Set (Space n)} (hX : IsCell S n X 1) {f g : Space n → EReal}
    (hfg : ∀ x ∈ X, f x < g x)
    (hbdd : Bornology.IsBounded (Ruled.ereBand X f g)) :
    FiniteBoundedLipschitzGraphCover (Ruled.ereBand X f g) 2 := by
  have hXbdd : Bornology.IsBounded X := isBounded_base_of_bounded_ereBand hfg hbdd
  exact (finiteGraphCover_cell_of_index_one S hX hXbdd).ereBand hfg hbdd

end

end MCellBand
end CountingOMinimal

#print axioms CountingOMinimal.MCellBand.finiteGraphCover_cell_of_index_one
#print axioms CountingOMinimal.MCellBand.finiteGraphCover_ereBand_cell_base_one
