/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: an independent proof that a graph over a band over a curve has finite H²

Paper context: §5, Proposition 5.6.  The primary proof is `Extras/Supplements/Section5/GraphOverBand.lean`
(`GraphTower.H_graph_over_erealBand_of_base_one_ne_top`, via *definable* planar-cell Lipschitz charts of
the band).  This file proves the same theorem by a different route — slicing along the band's ruling
coordinate and reducing to the landed one-dimensional finiteness — and keeps the layered pieces of
that route:

* `H_graphOver_erealBand_of_base_index_one` and `isHJRctifiable_graphOver_erealBand_of_base_index_one`
  — the theorem, in `H` and in `IsHJRctifiable` form; `H_graphOver_realBand_of_base_index_one` for
  real endpoints;
* the slicing reduction `H_graphOver_curveBand_ne_top_of_planar_pullback` and
  `H_graphOver_curveBand_ne_top_of_dmapOn` — pull the graph back along the band's lifting chart
  (`liftBandChart`, with `lipschitzOnWith_liftBandChart` and its exact image), and use the planar
  theorem on the pullback;
* the curve-level ingredients: `dmapOn_curveParam` and `definable_graphOn_signedSpeed` (the
  signed-speed chart is definable), `definable_curveBand`, `H_graphOver_curveBand_of_signed_monotone`,
  `H_graphOver_curveBand_of_breakpoint_pieces`, `H_graphOver_curveBand_of_definable_coordinates`;
* `H_graphOver_ne_top_of_definable_base`, `definable_base_of_graphOver`.

Two independent proofs of the hard `d = 2` shape now exist, which is the redundancy this theorem
deserves.

Provenance: swarm `smxfd0g23`, member m1; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.PlanarGraphFiniteness
import CountingOMinimal.Section5.LipschitzTransport
import Extras.Supplements.Section5.TwoDim
import Extras.Alternatives.Section5.PlanarGraphFinitenessAlternate
import Extras.Supplements.Section5.SurfaceOperations

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- Planar H²-finiteness does not actually require the base itself to be a cell.
A definable base is enough: the landed C¹ decomposition supplies the cells, and
lower-index graphs are null.  This is the proof of
`planarBoundedGraphCellTwoExactMeasureFinite_of_c1FullCells` with the cell
hypothesis replaced by definability. -/
theorem H_graphOver_ne_top_of_definable_base
    (S : OMinStructure) {B : Set (Space 2)} (hBdef : S.Definable 2 B)
    {f : Space 2 → ℝ} (hf : ContinuousOn f B)
    (hgr : S.Definable 3 (graphOver B f))
    (hbdd : Bornology.IsBounded (graphOver B f)) :
    H 3 2 (graphOver B f) ≠ ⊤ := by
  classical
  have hreal : DRealOn S 2 B f := by
    have hset : {p : Space 3 | init p ∈ B ∧ f (init p) = lastCoord p} = graphOver B f := by
      ext p
      simp only [PlanarGraphAssembly.graphOver, mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
    rw [DRealOn, hset]
    exact hgr
  let f₀ : Space 2 → ℝ := extendReal B f
  have hf₀def : S.Definable 3 (graphOn f₀) := definable_graphOn_extendReal hBdef hreal
  obtain ⟨D, hDcell, -, hDcover, hDc1⟩ :=
    exists_subdecomp_contDiff_of_c1RefinedBase
      (BandStep.c1RefinedBase_pos_all_proved S 2 (by norm_num)) hBdef f₀ hf₀def
  have hcover : graphOver B f ⊆ ⋃ C ∈ (D : Set (Set (Space 2))), graphOver C f := by
    intro q hq
    obtain ⟨C, hCD, hqC⟩ := hDcover (init q) hq.1
    simp only [mem_iUnion]
    exact ⟨C, hCD, hqC, hq.2⟩
  have hfin : H 3 2 (⋃ C ∈ (D : Set (Set (Space 2))), graphOver C f) ≠ ⊤ := by
    apply measure_biUnion_ne_top D.finite_toSet
    intro C hCD
    obtain ⟨e, hC, hCB⟩ := hDcell C hCD
    have hCdef : S.Definable 2 C := IsCell.definable S hC
    have hCgr : S.Definable 3 (graphOver C f) :=
      definable_graphOver_of_subset hCdef hCB hgr
    have hCbdd : Bornology.IsBounded (graphOver C f) := hbdd.subset (by
      intro q hq
      exact ⟨hCB hq.1, hq.2⟩)
    by_cases he2 : e = 2
    · subst e
      have hfC : ContDiffOn ℝ 1 f C := (hDc1 C hCD).congr (fun x hx =>
        (extendReal_of_mem (hCB hx)).symm)
      exact c1FullCellGraphMeasureFinite S hC hfC hCgr hCbdd
    · have he : e ≤ 1 := by
        have hle := hC.index_le
        omega
      rw [graphOver_measure_eq_zero_of_index_le_one hC he (hf.mono hCB) hCgr hCbdd]
      simp
  exact ne_top_of_le_ne_top hfin (measure_mono hcover)

/-- Definability of a restricted graph projects to definability of its base. -/
theorem definable_base_of_graphOver {S : OMinStructure} {n : ℕ}
    {B : Set (Space n)} {f : Space n → ℝ}
    (hgr : S.Definable (n + 1) (graphOver B f)) : S.Definable n B := by
  have hp := definable_projLast (S := S) (m := n) 1 hgr
  have hset : {x : Space n | ∃ z : Space 1, pair x z ∈ graphOver B f} = B := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      change init (pair x z) ∈ B ∧ lastCoord (pair x z) = f (init (pair x z)) at hz
      rw [init_pair_one] at hz
      exact hz.1
    · intro hx
      refine ⟨fun _ => f x, ?_⟩
      exact ⟨by simpa using hx, by simp⟩
  rwa [hset] at hp

/-- The original planar theorem with base definability inferred from the graph. -/
theorem H_graphOver_ne_top_of_continuous_definable
    (S : OMinStructure) {B : Set (Space 2)} {f : Space 2 → ℝ}
    (hf : ContinuousOn f B) (hgr : S.Definable 3 (graphOver B f))
    (hbdd : Bornology.IsBounded (graphOver B f)) :
    H 3 2 (graphOver B f) ≠ ⊤ :=
  H_graphOver_ne_top_of_definable_base S (definable_base_of_graphOver hgr) hf hgr hbdd

/-- Add the outer height coordinate to a band chart. -/
def liftBandChart {m : ℕ} (Γ : Space 1 → Space (m + 2))
    (q : Space 3) : Space (m + 2) :=
  snocPt (TwoDim.bandLift Γ (init q)) (lastCoord q)

/-- The lifted chart sends the pulled-back planar graph exactly to the graph
over the corresponding curve band. -/
theorem liftBandChart_image {m : ℕ} (Γ : Space 1 → Space (m + 2))
    (B : Set (Space 1)) (F : Space (m + 1) → ℝ) :
    liftBandChart Γ ''
        graphOver (TwoDim.bandLiftDomain B) (fun u => F (TwoDim.bandLift Γ u)) =
      graphOver (TwoDim.curveBand (Γ '' B)) F := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hbase : TwoDim.bandLift Γ (init q) ∈ TwoDim.curveBand (Γ '' B) := by
      rw [← TwoDim.bandLift_image]
      exact ⟨init q, hq.1, rfl⟩
    exact ⟨by simpa [liftBandChart] using hbase,
      by simpa [liftBandChart] using hq.2⟩
  · intro hp
    have hpbase : init p ∈ TwoDim.bandLift Γ '' TwoDim.bandLiftDomain B := by
      rw [TwoDim.bandLift_image]
      exact hp.1
    obtain ⟨u, hu, hband⟩ := hpbase
    let q : Space 3 := snocPt u (F (TwoDim.bandLift Γ u))
    have hq : q ∈ graphOver (TwoDim.bandLiftDomain B)
        (fun u => F (TwoDim.bandLift Γ u)) := by
      exact ⟨by simpa [q] using hu, by simp [q]⟩
    refine ⟨q, hq, ?_⟩
    calc
      liftBandChart Γ q = snocPt (init p) (F (init p)) := by
        simp [liftBandChart, q, hband]
      _ = snocPt (init p) (lastCoord p) := by rw [hp.2]
      _ = p := snocPt_init_lastCoord p

/-- The lifted chart is Lipschitz on the pulled-back planar graph. -/
theorem lipschitzOnWith_liftBandChart {m : ℕ} {Γ : Space 1 → Space (m + 2)}
    {B : Set (Space 1)} {K : NNReal} {C : ℝ} {F : Space (m + 1) → ℝ}
    (hΓ : LipschitzOnWith K Γ B) (hC : 0 ≤ C)
    (hbound : ∀ u ∈ TwoDim.bandLiftDomain B, ∀ i,
      |Γ (OneDim.oneReal (u 0)) i| ≤ C) :
    LipschitzOnWith (3 * K + Real.toNNReal (2 * C) + 2) (liftBandChart Γ)
      (graphOver (TwoDim.bandLiftDomain B) (fun u => F (TwoDim.bandLift Γ u))) := by
  let L : NNReal := 3 * K + Real.toNNReal (2 * C) + 1
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have hband : dist (TwoDim.bandLift Γ (init p)) (TwoDim.bandLift Γ (init q)) ≤
      (L : ℝ) * dist (init p) (init q) :=
    (TwoDim.lipschitzOnWith_bandLift hΓ hC hbound).dist_le_mul
      (init p) hp.1 (init q) hq.1
  have hinit : dist (init p) (init q) ≤ dist p q := by
    simpa using Ruled.lipschitzWith_init_eval.dist_le_mul p q
  have hlast : dist (lastCoord p) (lastCoord q) ≤ dist p q := by
    simpa using Ruled.lipschitzWith_lastCoord_eval.dist_le_mul p q
  have hb : dist (TwoDim.bandLift Γ (init p)) (TwoDim.bandLift Γ (init q)) ≤
      (L : ℝ) * dist p q :=
    hband.trans (mul_le_mul_of_nonneg_left hinit L.coe_nonneg)
  apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤
    ((3 * K + Real.toNNReal (2 * C) + 2 : NNReal) : ℝ) * dist p q)).2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have he (r : Space 3) : liftBandChart Γ r (Fin.last (m + 1)) = lastCoord r := by
      change lastCoord (snocPt (TwoDim.bandLift Γ (init r)) (lastCoord r)) = lastCoord r
      exact lastCoord_snocPt _ _
    rw [he, he]
    apply hlast.trans
    have hδ := dist_nonneg (x := p) (y := q)
    have hL := L.coe_nonneg
    simp only [NNReal.coe_add, NNReal.coe_ofNat] at *
    dsimp [L] at hL ⊢
    nlinarith
  · have he (r : Space 3) :
        liftBandChart Γ r (Fin.castSucc j) = TwoDim.bandLift Γ (init r) j := by
      simp [liftBandChart, snocPt, Fin.val_castSucc, j.isLt]
    rw [he, he]
    apply (dist_le_pi_dist _ _ j).trans
    apply hb.trans
    have hδ := dist_nonneg (x := p) (y := q)
    have hL := L.coe_nonneg
    simp only [NNReal.coe_add, NNReal.coe_ofNat] at *
    dsimp [L] at hL ⊢
    nlinarith

end
end CurvedSlicing
end CountingOMinimal

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- Curved-band finiteness reduced to the pulled-back planar graph.  The
original target graph supplies the height bound; the curve-chart domain is
only required to be bounded. -/
theorem H_graphOver_curveBand_ne_top_of_planar_pullback
    (S : OMinStructure) {m : ℕ} {Γ : Space 1 → Space (m + 2)}
    {B : Set (Space 1)} (hB : Bornology.IsBounded B)
    {K : NNReal} {C : ℝ} (hΓ : LipschitzOnWith K Γ B) (hC : 0 ≤ C)
    (hbound : ∀ u ∈ TwoDim.bandLiftDomain B, ∀ i,
      |Γ (OneDim.oneReal (u 0)) i| ≤ C)
    {F : Space (m + 1) → ℝ}
    (hcont : ContinuousOn (fun u => F (TwoDim.bandLift Γ u))
      (TwoDim.bandLiftDomain B))
    (hdef : S.Definable 3
      (graphOver (TwoDim.bandLiftDomain B) (fun u => F (TwoDim.bandLift Γ u))))
    (hbdd : Bornology.IsBounded (graphOver (TwoDim.curveBand (Γ '' B)) F)) :
    H (m + 2) 2 (graphOver (TwoDim.curveBand (Γ '' B)) F) ≠ ⊤ := by
  have hFbdd : Bornology.IsBounded (F '' TwoDim.curveBand (Γ '' B)) :=
    isBounded_image_of_isBounded_graphOver hbdd
  have hpullImage : (fun u => F (TwoDim.bandLift Γ u)) '' TwoDim.bandLiftDomain B =
      F '' TwoDim.curveBand (Γ '' B) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨TwoDim.bandLift Γ u, ?_, rfl⟩
      rw [← TwoDim.bandLift_image]
      exact ⟨u, hu, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← TwoDim.bandLift_image] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨u, hu, rfl⟩
  have hpullbdd : Bornology.IsBounded
      (graphOver (TwoDim.bandLiftDomain B) (fun u => F (TwoDim.bandLift Γ u))) := by
    rw [graphOver_eq_graphOn_inter]
    apply FinitenessTwo.isBounded_graphOn_inter_cyl_of_surface
      (TwoDim.isBounded_bandLiftDomain hB)
    rw [hpullImage]
    exact hFbdd
  have hplanar : H 3 2
      (graphOver (TwoDim.bandLiftDomain B) (fun u => F (TwoDim.bandLift Γ u))) ≠ ⊤ :=
    H_graphOver_ne_top_of_continuous_definable S hcont hdef hpullbdd
  rw [← liftBandChart_image]
  exact H_image_ne_top_of_lipschitzOnWith_general
    (lipschitzOnWith_liftBandChart hΓ hC hbound) hplanar

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.H_graphOver_ne_top_of_definable_base
#print axioms CountingOMinimal.CurvedSlicing.definable_base_of_graphOver
#print axioms CountingOMinimal.CurvedSlicing.liftBandChart_image
#print axioms CountingOMinimal.CurvedSlicing.lipschitzOnWith_liftBandChart
#print axioms CountingOMinimal.CurvedSlicing.H_graphOver_curveBand_ne_top_of_planar_pullback

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- `init` is definable as a map on the whole space. -/
theorem dmapOn_init_global (S : OMinStructure) (n : ℕ) :
    DMapOn S univ (fun q : Space (n + 1) => init q) := by
  have hid : DMapOn S univ (id : Space n → Space n) :=
    dmapOn_univ_of_graphOf (definable_graphOf_id S n)
  simpa only [id_eq] using (dmapOn_init_comp_gen (S := S) hid)

/-- A restricted definable `Space 1`-valued map gives a restricted scalar graph. -/
theorem definable_graphOver_of_dmapOn_spaceOne {S : OMinStructure}
    {d : ℕ} {D : Set (Space d)} {ψ : Space d → Space 1}
    (hψ : DMapOn S D ψ) :
    S.Definable (d + 1) (graphOver D (fun u => ψ u 0)) := by
  change S.Definable (d + 1) {q : Space (d + 1) |
    init q ∈ D ∧ lastCoord q = ψ (init q) 0}
  have hset : {q : Space (d + 1) | fst q ∈ D ∧ snd q = ψ (fst q)} =
      {q : Space (d + 1) | init q ∈ D ∧ lastCoord q = ψ (init q) 0} := by
    ext q
    constructor
    · rintro ⟨hD, hval⟩
      refine ⟨hD, ?_⟩
      rw [show lastCoord q = (snd q : Space 1) 0 from rfl,
        show init q = fst q from rfl, hval]
    · rintro ⟨hD, hval⟩
      refine ⟨hD, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      rw [show (snd q : Space 1) 0 = lastCoord q from rfl,
        show fst q = init q from rfl]
      exact hval
  rw [← hset]
  exact hψ

/-- The interpolated point, with the augmented curve and interpolation
parameter packaged as one vector. -/
def bandPointChart {m : ℕ} (q : Space (m + 3)) : Space (m + 1) :=
  TwoDim.bandPoint (init q) (lastCoord q)

/-- The packaged interpolation chart is globally definable. -/
theorem dmapOn_bandPointChart (S : OMinStructure) (m : ℕ) :
    DMapOn S univ (bandPointChart (m := m)) := by
  have hi1 : DMapOn S univ (fun q : Space (m + 3) => init q) :=
    dmapOn_init_global S (m + 2)
  have hi2 : DMapOn S univ (fun q : Space (m + 3) => init (init q)) :=
    definableMap_comp S hi1 (dmapOn_init_global S (m + 1)) (fun _ _ => mem_univ _)
  have hi3 : DMapOn S univ (fun q : Space (m + 3) => init (init (init q))) :=
    definableMap_comp S hi2 (dmapOn_init_global S m) (fun _ _ => mem_univ _)
  have hf : S.Definable (m + 4)
      (graphOn (fun q : Space (m + 3) => lastCoord (init (init q)))) := by
    exact definable_graphOn_comp S hi2 (definable_graphOn_lastCoord (S := S) m)
  have hg : S.Definable (m + 4)
      (graphOn (fun q : Space (m + 3) => lastCoord (init q))) := by
    exact definable_graphOn_comp S hi1 (definable_graphOn_lastCoord (S := S) (m + 1))
  have ht : S.Definable (m + 4)
      (graphOn (fun q : Space (m + 3) => lastCoord q)) :=
    definable_graphOn_lastCoord (S := S) (m + 2)
  have hsub : S.Definable (m + 4)
      (graphOn (fun q : Space (m + 3) => lastCoord (init q) - lastCoord (init (init q)))) := by
    have h := definable_graphOn_add hg (definable_graphOn_const_mul (S := S) (-1) hf)
    convert h using 1
    ext q
    simp only [graphOn, mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, neg_one_mul]
    ring
  have hmul := SurfaceOp.definable_graphOn_mul ht hsub
  have hs : S.Definable (m + 4) (graphOn (fun q : Space (m + 3) =>
      (1 - lastCoord q) * lastCoord (init (init q)) + lastCoord q * lastCoord (init q))) := by
    have h := definable_graphOn_add hf hmul
    convert h using 1
    ext q
    simp only [graphOn, mem_ofPred_eq, Pi.add_apply]
    ring
  have h := definable_snocPtPair (S := S) hi3 hs
  exact h

/-- Definability of the explicit band chart over its natural domain. -/
theorem dmapOn_bandLift {S : OMinStructure} {m : ℕ}
    {Γ : Space 1 → Space (m + 2)} {B : Set (Space 1)}
    (hBdef : S.Definable 1 B) (hΓdef : DMapOn S B Γ) :
    DMapOn S (TwoDim.bandLiftDomain B) (TwoDim.bandLift Γ) := by
  let ρ : Space 2 → Space 1 := fun u => OneDim.oneReal (u 0)
  have hρ : DMapOn S univ ρ := by
    exact dmapOn_coord S (0 : Fin 2)
  have hpre : S.Definable 2 {u : Space 2 | ρ u ∈ B} := by
    have h := definableMap_preimage S hρ hBdef
    simpa only [mem_univ, true_and] using h
  have hpos : S.Definable 2 {u : Space 2 | 0 < u 1} :=
    definable_lt_coord_const (S := S) 0 (1 : Fin 2)
  have hlt : S.Definable 2 {u : Space 2 | u 1 < 1} :=
    definable_lt_const_coord (S := S) 1 (1 : Fin 2)
  have hside : S.Definable 2 {u : Space 2 | 0 < u 1 ∧ u 1 < 1} :=
    lemma_3_1_i_proof S hpos hlt
  have hD : S.Definable 2 (TwoDim.bandLiftDomain B) := by
    have h := lemma_3_1_i_proof S hpre hside
    convert h using 1
    ext u
    simp only [TwoDim.bandLiftDomain, mem_ofPred_eq, mem_inter_iff, mem_setOf_eq, mem_Ioo, ρ]
  have hρD : DMapOn S (TwoDim.bandLiftDomain B) ρ :=
    definableMap_restrict S hD hρ (subset_univ _)
  have hγ : DMapOn S (TwoDim.bandLiftDomain B) (fun u => Γ (ρ u)) :=
    definableMap_comp S hρD hΓdef (fun u hu => hu.1)
  have ht : S.Definable 3 (graphOn (fun u : Space 2 => u 1)) := by
    rw [← graphOf_fin1_eq_graphOn]
    exact graphOf_of_dmapOn_univ (dmapOn_coord S (1 : Fin 2))
  have hv : DMapOn S (TwoDim.bandLiftDomain B)
      (fun u => snocPt (Γ (ρ u)) (u 1)) :=
    definable_snocPtPair (S := S) hγ ht
  have hcomp := definableMap_comp S hv (dmapOn_bandPointChart S m)
    (fun _ _ => mem_univ _)
  have heq : (fun u : Space 2 => bandPointChart (snocPt (Γ (ρ u)) (u 1))) =
      TwoDim.bandLift Γ := by
    funext u
    simp [bandPointChart, ρ, TwoDim.bandLift]
  rw [heq] at hcomp
  exact hcomp

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.dmapOn_init_global
#print axioms CountingOMinimal.CurvedSlicing.definable_graphOver_of_dmapOn_spaceOne
#print axioms CountingOMinimal.CurvedSlicing.dmapOn_bandPointChart
#print axioms CountingOMinimal.CurvedSlicing.dmapOn_bandLift

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- The band chart is continuous whenever its augmented curve is Lipschitz. -/
theorem continuousOn_bandLift {m : ℕ} {Γ : Space 1 → Space (m + 2)}
    {B : Set (Space 1)} {K : NNReal} {C : ℝ}
    (hΓ : LipschitzOnWith K Γ B) (hC : 0 ≤ C)
    (hbound : ∀ u ∈ TwoDim.bandLiftDomain B, ∀ i,
      |Γ (OneDim.oneReal (u 0)) i| ≤ C) :
    ContinuousOn (TwoDim.bandLift Γ) (TwoDim.bandLiftDomain B) :=
  (TwoDim.lipschitzOnWith_bandLift hΓ hC hbound).continuousOn

/-- Continuity pulls back along the explicit band chart. -/
theorem continuousOn_pullback_bandLift {m : ℕ} {Γ : Space 1 → Space (m + 2)}
    {B : Set (Space 1)} {K : NNReal} {C : ℝ} {F : Space (m + 1) → ℝ}
    (hΓ : LipschitzOnWith K Γ B) (hC : 0 ≤ C)
    (hbound : ∀ u ∈ TwoDim.bandLiftDomain B, ∀ i,
      |Γ (OneDim.oneReal (u 0)) i| ≤ C)
    (hF : ContinuousOn F (TwoDim.curveBand (Γ '' B))) :
    ContinuousOn (fun u => F (TwoDim.bandLift Γ u)) (TwoDim.bandLiftDomain B) := by
  apply hF.comp (continuousOn_bandLift hΓ hC hbound)
  intro u hu
  rw [← TwoDim.bandLift_image]
  exact ⟨u, hu, rfl⟩

/-- Definability pulls back along a definable band chart. -/
theorem definable_pullback_graphOver_bandLift {S : OMinStructure} {m : ℕ}
    {Γ : Space 1 → Space (m + 2)} {B : Set (Space 1)} {F : Space (m + 1) → ℝ}
    (hBdef : S.Definable 1 B) (hΓdef : DMapOn S B Γ)
    (hFdef : S.Definable (m + 2) (graphOver (TwoDim.curveBand (Γ '' B)) F)) :
    S.Definable 3
      (graphOver (TwoDim.bandLiftDomain B) (fun u => F (TwoDim.bandLift Γ u))) := by
  let T : Set (Space (m + 1)) := TwoDim.curveBand (Γ '' B)
  have hTdef : S.Definable (m + 1) T := definable_base_of_graphOver hFdef
  have hreal : DRealOn S (m + 1) T F := (dRealOn_iff (S := S)).mpr hFdef
  let F₀ : Space (m + 1) → ℝ := extendReal T F
  have hF₀ : S.Definable (m + 2) (graphOn F₀) :=
    definable_graphOn_extendReal hTdef hreal
  have hFmap : DMapOn S univ (fun x : Space (m + 1) => (fun _ : Fin 1 => F₀ x)) :=
    dmapOn_univ_of_graphOf (isDefinableMap_fin1_of_graphOn (S := S) hF₀)
  have hcomp := definableMap_comp S (dmapOn_bandLift hBdef hΓdef) hFmap
    (fun _ _ => mem_univ _)
  have hpull := definable_graphOver_of_dmapOn_spaceOne hcomp
  have heq : graphOver (TwoDim.bandLiftDomain B) (fun u => F₀ (TwoDim.bandLift Γ u)) =
      graphOver (TwoDim.bandLiftDomain B) (fun u => F (TwoDim.bandLift Γ u)) := by
    ext q
    by_cases hq : init q ∈ TwoDim.bandLiftDomain B
    · have hm : TwoDim.bandLift Γ (init q) ∈ T := by
        change TwoDim.bandLift Γ (init q) ∈ TwoDim.curveBand (Γ '' B)
        rw [← TwoDim.bandLift_image]
        exact ⟨init q, hq, rfl⟩
      simp only [PlanarGraphAssembly.graphOver, mem_ofPred_eq, hq, true_and]
      simp only [F₀, extendReal_of_mem hm]
    · simp only [PlanarGraphAssembly.graphOver, mem_ofPred_eq, hq, false_and]
  rw [← heq]
  exact hpull

/-- Finite H² for the graph over one definable Lipschitz curve-band chart.
All continuity, definability and boundedness are stated for the original
curved graph; the pulled-back planar versions are proved here. -/
theorem H_graphOver_curveBand_ne_top_of_dmapOn
    (S : OMinStructure) {m : ℕ} {Γ : Space 1 → Space (m + 2)}
    {B : Set (Space 1)} (hBdef : S.Definable 1 B) (hB : Bornology.IsBounded B)
    {K : NNReal} {C : ℝ} (hΓ : LipschitzOnWith K Γ B) (hΓdef : DMapOn S B Γ)
    (hC : 0 ≤ C)
    (hbound : ∀ u ∈ TwoDim.bandLiftDomain B, ∀ i,
      |Γ (OneDim.oneReal (u 0)) i| ≤ C)
    {F : Space (m + 1) → ℝ}
    (hFcont : ContinuousOn F (TwoDim.curveBand (Γ '' B)))
    (hFdef : S.Definable (m + 2) (graphOver (TwoDim.curveBand (Γ '' B)) F))
    (hbdd : Bornology.IsBounded (graphOver (TwoDim.curveBand (Γ '' B)) F)) :
    H (m + 2) 2 (graphOver (TwoDim.curveBand (Γ '' B)) F) ≠ ⊤ :=
  H_graphOver_curveBand_ne_top_of_planar_pullback S hB hΓ hC hbound
    (continuousOn_pullback_bandLift hΓ hC hbound hFcont)
    (definable_pullback_graphOver_bandLift hBdef hΓdef hFdef) hbdd

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.continuousOn_pullback_bandLift
#print axioms CountingOMinimal.CurvedSlicing.definable_pullback_graphOver_bandLift
#print axioms CountingOMinimal.CurvedSlicing.H_graphOver_curveBand_ne_top_of_dmapOn

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

/-- Index map selecting the input coordinate and one output coordinate. -/
def vectorGraphIdx {n : ℕ} (i : Fin n) : Fin 2 → Fin (1 + n) :=
  ![Fin.castAdd n (0 : Fin 1), Fin.natAdd 1 i]

/-- A curve on `Space 1` is definable when all its real coordinate graphs are. -/
theorem dmapOn_spaceOne_of_graphF_coordinates {S : OMinStructure}
    {n : ℕ} {γ : ℝ → Space n}
    (hγ : ∀ i, S.Definable 2 (graphF (fun t => γ t i))) :
    DMapOn S univ (fun x : Space 1 => γ (x 0)) := by
  apply dmapOn_univ_of_graphOf
  have h := definable_setOf_forall S
    (fun i : Fin n => {p : Space (1 + n) |
      coordMap (vectorGraphIdx i) p ∈ graphF (fun t => γ t i)})
    (fun i => definable_coordMap_preimage S (vectorGraphIdx i) (hγ i))
  convert h using 1
  ext p
  simp only [mem_ofPred_eq, graphOf, Set.mem_iInter, graphF]
  change (fun i => γ (fst p 0) i) = snd p ↔ _
  constructor
  · intro hp i
    have hi := congrFun hp i
    simpa [vectorGraphIdx, coordMap, fst, snd] using hi.symm
  · intro hp
    funext i
    have hi := hp i
    simpa [vectorGraphIdx, coordMap, fst, snd] using hi.symm

/-- Definable maps may be changed by values that agree on their domain. -/
theorem DMapOn_congr_on {S : OMinStructure} {d n : ℕ} {D : Set (Space d)}
    {f g : Space d → Space n} (hf : DMapOn S D f)
    (hfg : ∀ x ∈ D, f x = g x) : DMapOn S D g := by
  change S.Definable (d + n) {q : Space (d + n) | fst q ∈ D ∧ snd q = g (fst q)}
  change S.Definable (d + n) {q : Space (d + n) | fst q ∈ D ∧ snd q = f (fst q)} at hf
  convert hf using 1
  ext q
  by_cases hq : fst q ∈ D
  · simp only [mem_ofPred_eq, hq, true_and]
    rw [hfg _ hq]
  · simp only [mem_ofPred_eq, hq, false_and]

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.dmapOn_spaceOne_of_graphF_coordinates
#print axioms CountingOMinimal.CurvedSlicing.DMapOn_congr_on

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

/-- The signed-speed map as a self-map of `Space 1`. -/
def speedOne {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (x : Space 1) : Space 1 :=
  OneDim.oneReal (OneDim.signedSpeed σ γ (x 0))

/-- A real interval, viewed in `Space 1`. -/
def intervalOne (I : Set ℝ) : Set (Space 1) := {x | x 0 ∈ I}

/-- Domain of the signed-speed curve chart. -/
def speedDomain {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (I : Set ℝ) : Set (Space 1) :=
  speedOne σ γ '' intervalOne I

theorem speedDomain_eq {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (I : Set ℝ) :
    speedDomain σ γ I = OneDim.oneReal '' (OneDim.signedSpeed σ γ '' I) := by
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨OneDim.signedSpeed σ γ (x 0), ⟨x 0, hx, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨OneDim.oneReal t, ht, rfl⟩

/-- Definability of the signed-speed scalar graph in `Space 1`. -/
theorem definable_graphOn_signedSpeed {S : OMinStructure} {n : ℕ}
    {σ : Fin n → ℝ} {γ : ℝ → Space n}
    (hγ : ∀ i, S.Definable 2 (graphF (fun t => γ t i))) :
    S.Definable 2 (graphOn (fun x : Space 1 => OneDim.signedSpeed σ γ (x 0))) := by
  have hidF : S.Definable 2 (graphF (fun t : ℝ => t)) := by
    have h := S.semialgebraic 2 (IsSemialgebraic.zero
      (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))
    convert h using 2
    ext p
    simp only [graphF, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    constructor <;> intro hp <;> linarith
  have hid : S.Definable 2 (graphOn (fun x : Space 1 => x 0)) := by
    rw [← graphF_realFun_eq_graphOn]
    exact hidF
  have hi (i : Fin n) : S.Definable 2 (graphOn (fun x : Space 1 => γ (x 0) i)) := by
    rw [← graphF_realFun_eq_graphOn]
    exact hγ i
  have hsum := definable_graphOn_finset_sum Finset.univ
    (fun i => fun x : Space 1 => σ i * γ (x 0) i)
    (fun i _ => definable_graphOn_const_mul (S := S) (σ i) (hi i))
  have hadd := definable_graphOn_add hid hsum
  simpa only [OneDim.signedSpeed, Finset.sum_const_zero] using hadd

/-- The canonical signed-speed curve chart is definable on its image domain. -/
theorem dmapOn_curveParam {S : OMinStructure} {n : ℕ}
    {σ : Fin n → ℝ} {γ : ℝ → Space n} {I : Set ℝ}
    (hγ : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    (hI : S.Definable 1 (intervalOne I))
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) I) :
    DMapOn S (speedDomain σ γ I) (OneDim.curveParam σ γ I) := by
  let A : Set (Space 1) := intervalOne I
  let f : Space 1 → Space 1 := speedOne σ γ
  let B : Set (Space 1) := f '' A
  have hstrict : StrictMonoOn (OneDim.signedSpeed σ γ) I := by
    intro s hs t ht hst
    rw [← sub_pos, OneDim.signedSpeed_sub]
    have hsum : 0 ≤ ∑ i, (σ i * γ t i - σ i * γ s i) := by
      apply Finset.sum_nonneg
      intro i hi
      exact sub_nonneg.mpr (hmono i hs ht hst.le)
    linarith
  have hfuniv : DMapOn S univ f := by
    apply dmapOn_univ_of_graphOf
    apply isDefinableMap_fin1_of_graphOn
    exact definable_graphOn_signedSpeed hγ
  have hf : DMapOn S A f := definableMap_restrict S hI hfuniv (subset_univ _)
  have hbij : BijOn f A B := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact ⟨x, hx, rfl⟩
    · intro x hx y hy heq
      have hs : OneDim.signedSpeed σ γ (x 0) = OneDim.signedSpeed σ γ (y 0) :=
        congrFun heq 0
      have hxy : x 0 = y 0 := hstrict.injOn hx hy hs
      funext i
      rw [Subsingleton.elim i 0]
      exact hxy
    · intro y hy
      exact hy
  have hBdef : S.Definable 1 B := definable_of_bijOn S hf hbij
  have hinv : DMapOn S B (fun y => Function.invFunOn f A y) :=
    lemma_3_8_iii_invFunOn S hf hbij
  have hcomp := definableMap_comp S hinv
    (dmapOn_spaceOne_of_graphF_coordinates hγ) (fun _ _ => mem_univ _)
  apply DMapOn_congr_on hcomp
  intro u hu
  change γ ((Function.invFunOn f A u) 0) =
    γ (Function.invFunOn (OneDim.signedSpeed σ γ) I (u 0))
  congr 1
  have hleftmem : (Function.invFunOn f A u) 0 ∈ I := by
    have h := Function.invFunOn_mem hu
    exact h
  have hleftvalOne := Function.invFunOn_eq hu
  have hleftval : OneDim.signedSpeed σ γ ((Function.invFunOn f A u) 0) = u 0 :=
    congrFun hleftvalOne 0
  have hspeedmem : u 0 ∈ OneDim.signedSpeed σ γ '' I := by
    rcases hu with ⟨v, hv, rfl⟩
    exact ⟨v 0, hv, rfl⟩
  have hrightmem : Function.invFunOn (OneDim.signedSpeed σ γ) I (u 0) ∈ I :=
    Function.invFunOn_mem hspeedmem
  have hrightval : OneDim.signedSpeed σ γ
      (Function.invFunOn (OneDim.signedSpeed σ γ) I (u 0)) = u 0 :=
    Function.invFunOn_eq hspeedmem
  exact hstrict.injOn hleftmem hrightmem (hleftval.trans hrightval.symm)

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.speedDomain_eq
#print axioms CountingOMinimal.CurvedSlicing.definable_graphOn_signedSpeed
#print axioms CountingOMinimal.CurvedSlicing.dmapOn_curveParam

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- Bounded open real intervals are definable in `Space 1`. -/
theorem definable_intervalOne_Ioo (S : OMinStructure) (a b : ℝ) :
    S.Definable 1 (intervalOne (Ioo a b)) := by
  have h := lemma_3_1_i_proof S
    (definable_lt_coord_const (S := S) a (0 : Fin 1))
    (definable_lt_const_coord (S := S) b (0 : Fin 1))
  convert h using 1
  ext x
  rfl

/-- Finite H² for a graph over the band on one signed-monotone curve interval. -/
theorem H_graphOver_curveBand_of_signed_monotone
    (S : OMinStructure) {m : ℕ} {σ : Fin (m + 2) → ℝ} {γ : ℝ → Space (m + 2)}
    {a b C : ℝ} (hC : 0 ≤ C)
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Ioo a b))
    (hγC : ∀ t ∈ Ioo a b, ∀ i, |γ t i| ≤ C)
    {F : Space (m + 1) → ℝ}
    (hFcont : ContinuousOn F (TwoDim.curveBand (γ '' Ioo a b)))
    (hFdef : S.Definable (m + 2) (graphOver (TwoDim.curveBand (γ '' Ioo a b)) F))
    (hbdd : Bornology.IsBounded (graphOver (TwoDim.curveBand (γ '' Ioo a b)) F)) :
    H (m + 2) 2 (graphOver (TwoDim.curveBand (γ '' Ioo a b)) F) ≠ ⊤ := by
  let B := speedDomain σ γ (Ioo a b)
  let Γ := OneDim.curveParam σ γ (Ioo a b)
  have hΓdef : DMapOn S B Γ := dmapOn_curveParam hγdef
    (definable_intervalOne_Ioo S a b) hmono
  have hBdef : S.Definable 1 B := definable_of_DMapOn S hΓdef
  have hB : Bornology.IsBounded B := by
    change Bornology.IsBounded (speedDomain σ γ (Ioo a b))
    rw [speedDomain_eq]
    exact OneDim.isBounded_signedSpeed_domain hC hσ hγC
  have hΓ : LipschitzOnWith 1 Γ B := by
    change LipschitzOnWith 1 Γ (speedDomain σ γ (Ioo a b))
    rw [speedDomain_eq]
    exact OneDim.lipschitzOnWith_curveParam hσ hmono
  have himage : Γ '' B = γ '' Ioo a b := by
    change Γ '' speedDomain σ γ (Ioo a b) = γ '' Ioo a b
    rw [speedDomain_eq]
    exact OneDim.curveParam_image hmono
  have hbound : ∀ u ∈ TwoDim.bandLiftDomain B, ∀ i,
      |Γ (OneDim.oneReal (u 0)) i| ≤ C := by
    intro u hu i
    have hv : OneDim.oneReal (u 0) ∈ B := hu.1
    have hmem : Γ (OneDim.oneReal (u 0)) ∈ γ '' Ioo a b := by
      rw [← himage]
      exact ⟨OneDim.oneReal (u 0), hv, rfl⟩
    obtain ⟨t, ht, heq⟩ := hmem
    rw [← heq]
    exact hγC t ht i
  have hFcont' : ContinuousOn F (TwoDim.curveBand (Γ '' B)) := by
    rwa [himage]
  have hFdef' : S.Definable (m + 2) (graphOver (TwoDim.curveBand (Γ '' B)) F) := by
    rwa [himage]
  have hbdd' : Bornology.IsBounded (graphOver (TwoDim.curveBand (Γ '' B)) F) := by
    rwa [himage]
  have h := H_graphOver_curveBand_ne_top_of_dmapOn S hBdef hB hΓ hΓdef hC hbound
    hFcont' hFdef' hbdd'
  rwa [himage] at h

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.definable_intervalOne_Ioo
#print axioms CountingOMinimal.CurvedSlicing.H_graphOver_curveBand_of_signed_monotone

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- Curve bands are monotone in their augmented curve. -/
theorem curveBand_mono {m : ℕ} {A A' : Set (Space (m + 2))} (h : A ⊆ A') :
    TwoDim.curveBand A ⊆ TwoDim.curveBand A' := by
  rintro p ⟨q, hq, s, hs, rfl⟩
  exact ⟨q, h hq, s, hs, rfl⟩

/-- Definability of a curve image on a definable real parameter set. -/
theorem definable_curve_image {S : OMinStructure} {n : ℕ}
    {γ : ℝ → Space n} {I : Set ℝ}
    (hγ : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    (hI : S.Definable 1 (intervalOne I)) : S.Definable n (γ '' I) := by
  have h := definableMap_image S hI (dmapOn_spaceOne_of_graphF_coordinates hγ)
  have heq : (fun x : Space 1 => γ (x 0)) '' (intervalOne I ∩ univ) = γ '' I := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      exact ⟨x 0, hx, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨OneDim.oneReal t, ⟨ht, mem_univ _⟩, rfl⟩
  rw [heq] at h
  exact h

/-- Curve bands are definable whenever the augmented curve is definable. -/
theorem definable_curveBand {S : OMinStructure} {m : ℕ} {A : Set (Space (m + 2))}
    (hA : S.Definable (m + 2) A) : S.Definable (m + 1) (TwoDim.curveBand A) := by
  let D : Set (Space (m + 3)) := {q | init q ∈ A ∧ lastCoord q ∈ Ioo (0 : ℝ) 1}
  have hinit : DMapOn S univ (fun q : Space (m + 3) => init q) :=
    dmapOn_init_global S (m + 2)
  have hpre : S.Definable (m + 3) {q : Space (m + 3) | init q ∈ A} := by
    have h := definableMap_preimage S hinit hA
    simpa only [mem_univ, true_and] using h
  have hside : S.Definable (m + 3) {q : Space (m + 3) |
      0 < lastCoord q ∧ lastCoord q < 1} := by
    have h := lemma_3_1_i_proof S
      (definable_lt_coord_const (S := S) 0 (Fin.last (m + 2)))
      (definable_lt_const_coord (S := S) 1 (Fin.last (m + 2)))
    convert h using 1
    ext q
    rfl
  have hD : S.Definable (m + 3) D := lemma_3_1_i_proof S hpre hside
  have h := definableMap_image S hD (dmapOn_bandPointChart S m)
  have heq : bandPointChart '' (D ∩ univ) = TwoDim.curveBand A := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      exact ⟨init q, hq.1, lastCoord q, hq.2, rfl⟩
    · rintro ⟨a, ha, s, hs, rfl⟩
      refine ⟨snocPt a s, ⟨⟨by simpa using ha, by simpa using hs⟩, mem_univ _⟩, ?_⟩
      simp [bandPointChart]
  rw [heq] at h
  exact h

/-- Restrict a definable graph to a definable curve band contained in the
original curve band. -/
theorem definable_graphOver_curveBand_of_subset {S : OMinStructure} {m : ℕ}
    {A A' : Set (Space (m + 2))} {F : Space (m + 1) → ℝ}
    (hA : S.Definable (m + 2) A) (hsub : A ⊆ A')
    (hF : S.Definable (m + 2) (graphOver (TwoDim.curveBand A') F)) :
    S.Definable (m + 2) (graphOver (TwoDim.curveBand A) F) :=
  definable_graphOver_of_subset (definable_curveBand hA) (curveBand_mono hsub) hF

/-- Finite H² for the graph over a constant augmented-curve band. -/
theorem H_graphOver_curveBand_const (S : OMinStructure) {m : ℕ}
    {q : Space (m + 2)} {C : ℝ} (hC : 0 ≤ C) (hq : ∀ i, |q i| ≤ C)
    {F : Space (m + 1) → ℝ}
    (hFcont : ContinuousOn F (TwoDim.curveBand ({q} : Set (Space (m + 2)))))
    (hFdef : S.Definable (m + 2)
      (graphOver (TwoDim.curveBand ({q} : Set (Space (m + 2)))) F))
    (hbdd : Bornology.IsBounded
      (graphOver (TwoDim.curveBand ({q} : Set (Space (m + 2)))) F)) :
    H (m + 2) 2 (graphOver (TwoDim.curveBand ({q} : Set (Space (m + 2)))) F) ≠ ⊤ := by
  let B : Set (Space 1) := {OneDim.oneReal 0}
  let Γ : Space 1 → Space (m + 2) := fun _ => q
  have hBdef : S.Definable 1 B := by
    have h := S.definable_point 0
    convert h using 1
    ext x
    constructor
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      rfl
    · intro hx
      rw [Set.mem_singleton_iff]
      funext i
      rw [Subsingleton.elim i 0]
      exact hx
  have hB : Bornology.IsBounded B := Bornology.isBounded_singleton
  have hΓ : LipschitzOnWith 0 Γ B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simp [Γ]
  have hΓdef : DMapOn S B Γ := dmapOn_const S hBdef q
  have hbound : ∀ u ∈ TwoDim.bandLiftDomain B, ∀ i,
      |Γ (OneDim.oneReal (u 0)) i| ≤ C := by
    intro u hu i
    exact hq i
  have himage : Γ '' B = ({q} : Set (Space (m + 2))) := by
    change Γ '' {OneDim.oneReal 0} = {q}
    rw [Set.image_singleton]
  have hFcont' : ContinuousOn F (TwoDim.curveBand (Γ '' B)) := by rwa [himage]
  have hFdef' : S.Definable (m + 2) (graphOver (TwoDim.curveBand (Γ '' B)) F) := by
    rwa [himage]
  have hbdd' : Bornology.IsBounded (graphOver (TwoDim.curveBand (Γ '' B)) F) := by
    rwa [himage]
  have h := H_graphOver_curveBand_ne_top_of_dmapOn S hBdef hB hΓ hΓdef hC hbound
    hFcont' hFdef' hbdd'
  rwa [himage] at h

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.definable_curve_image
#print axioms CountingOMinimal.CurvedSlicing.definable_curveBand
#print axioms CountingOMinimal.CurvedSlicing.H_graphOver_curveBand_const

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- Finite-measure assembly of the graph over a curve band from the open
intervals determined by breakpoints and the bands above the breakpoints. -/
theorem H_graphOver_curveBand_of_breakpoint_pieces
    (G : Finset ℝ) {m : ℕ} {γ : ℝ → Space (m + 2)} {F : Space (m + 1) → ℝ}
    {a b : ℝ} (hab : a < b)
    (hG : ∀ z ∈ G, a < z ∧ z < b)
    (hpieces : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ G, ¬ (x < z ∧ z < y)) →
      H (m + 2) 2 (graphOver (TwoDim.curveBand (γ '' Ioo x y)) F) ≠ ⊤)
    (hpoints : ∀ z ∈ G,
      H (m + 2) 2 (graphOver (TwoDim.curveBand (γ '' ({z} : Set ℝ))) F) ≠ ⊤) :
    H (m + 2) 2 (graphOver (TwoDim.curveBand (γ '' Ioo a b)) F) ≠ ⊤ := by
  classical
  induction G using Finset.strongInduction generalizing a b with
  | H G ih =>
      by_cases h0 : G.Nonempty
      · obtain ⟨z, hzG⟩ := h0
        have hzab := hG z hzG
        let FL := G.filter (fun w => w < z)
        let FR := G.filter (fun w => z < w)
        have hFLss : FL ⊂ G := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzG, by simp [FL]⟩
        have hFRss : FR ⊂ G := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzG, by simp [FR]⟩
        have hFL : ∀ w ∈ FL, a < w ∧ w < z := by
          intro w hw
          have hw' := Finset.mem_filter.mp hw
          exact ⟨(hG w hw'.1).1, hw'.2⟩
        have hFR : ∀ w ∈ FR, z < w ∧ w < b := by
          intro w hw
          have hw' := Finset.mem_filter.mp hw
          exact ⟨hw'.2, (hG w hw'.1).2⟩
        have hpL : ∀ x y : ℝ, a ≤ x → x < y → y ≤ z →
            (∀ w ∈ FL, ¬ (x < w ∧ w < y)) →
            H (m + 2) 2 (graphOver (TwoDim.curveBand (γ '' Ioo x y)) F) ≠ ⊤ := by
          intro x y hax hxy hyz havoid
          apply hpieces x y hax hxy (hyz.trans hzab.2.le)
          intro w hwG hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwG, hwy.2.trans_le hyz⟩) hwy
        have hpR : ∀ x y : ℝ, z ≤ x → x < y → y ≤ b →
            (∀ w ∈ FR, ¬ (x < w ∧ w < y)) →
            H (m + 2) 2 (graphOver (TwoDim.curveBand (γ '' Ioo x y)) F) ≠ ⊤ := by
          intro x y hzx hxy hyb havoid
          apply hpieces x y (hzab.1.le.trans hzx) hxy hyb
          intro w hwG hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwG, hzx.trans_lt hwy.1⟩) hwy
        have hptL : ∀ w ∈ FL,
            H (m + 2) 2 (graphOver (TwoDim.curveBand (γ '' ({w} : Set ℝ))) F) ≠ ⊤ := by
          intro w hw
          exact hpoints w (Finset.mem_filter.mp hw).1
        have hptR : ∀ w ∈ FR,
            H (m + 2) 2 (graphOver (TwoDim.curveBand (γ '' ({w} : Set ℝ))) F) ≠ ⊤ := by
          intro w hw
          exact hpoints w (Finset.mem_filter.mp hw).1
        have hL := ih FL hFLss hzab.1 hFL hpL hptL
        have hR := ih FR hFRss hzab.2 hFR hpR hptR
        have hpoint := hpoints z hzG
        have hsub : graphOver (TwoDim.curveBand (γ '' Ioo a b)) F ⊆
            (graphOver (TwoDim.curveBand (γ '' Ioo a z)) F ∪
              graphOver (TwoDim.curveBand (γ '' ({z} : Set ℝ))) F) ∪
            graphOver (TwoDim.curveBand (γ '' Ioo z b)) F := by
          intro p hp
          obtain ⟨q, ⟨t, ht, rfl⟩, s, hs, hband⟩ := hp.1
          rcases lt_trichotomy t z with htz | heq | hzt
          · exact Or.inl (Or.inl ⟨⟨γ t, ⟨t, ⟨ht.1, htz⟩, rfl⟩, s, hs, hband⟩, hp.2⟩)
          · subst t
            exact Or.inl (Or.inr ⟨⟨γ z, ⟨z, Set.mem_singleton z, rfl⟩, s, hs, hband⟩, hp.2⟩)
          · exact Or.inr ⟨⟨γ t, ⟨t, ⟨hzt, ht.2⟩, rfl⟩, s, hs, hband⟩, hp.2⟩
        exact ne_top_of_le_ne_top
          (measure_union_ne_top (measure_union_ne_top hL hpoint) hR) (measure_mono hsub)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hpieces
        exact hpieces a b le_rfl hab le_rfl (by simp)

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.H_graphOver_curveBand_of_breakpoint_pieces

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- Graphs over curve bands are monotone in the augmented curve. -/
theorem graphOver_curveBand_subset {m : ℕ} {A A' : Set (Space (m + 2))}
    {F : Space (m + 1) → ℝ} (hsub : A ⊆ A') :
    graphOver (TwoDim.curveBand A) F ⊆ graphOver (TwoDim.curveBand A') F := by
  intro p hp
  exact ⟨curveBand_mono hsub hp.1, hp.2⟩

/-- Singleton real parameter sets are definable in `Space 1`. -/
theorem definable_intervalOne_singleton (S : OMinStructure) (z : ℝ) :
    S.Definable 1 (intervalOne ({z} : Set ℝ)) := by
  have h := S.definable_point z
  convert h using 1
  ext x
  simp [intervalOne]

/-- Finite H² for a graph over the band of any bounded definable augmented curve. -/
theorem H_graphOver_curveBand_of_definable_coordinates
    (S : OMinStructure) {m : ℕ} {γ : ℝ → Space (m + 2)}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hγC : ∀ t ∈ Ioo a b, ∀ i, |γ t i| ≤ C)
    {F : Space (m + 1) → ℝ}
    (hFcont : ContinuousOn F (TwoDim.curveBand (γ '' Ioo a b)))
    (hFdef : S.Definable (m + 2) (graphOver (TwoDim.curveBand (γ '' Ioo a b)) F))
    (hbdd : Bornology.IsBounded (graphOver (TwoDim.curveBand (γ '' Ioo a b)) F)) :
    H (m + 2) 2 (graphOver (TwoDim.curveBand (γ '' Ioo a b)) F) ≠ ⊤ := by
  classical
  choose G hG hregular using fun i => exists_breakpoints S (hγdef i) hab
  let H : Finset ℝ := Finset.univ.biUnion G
  have hH : ∀ z ∈ H, a < z ∧ z < b := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
    exact hG i z hzi
  apply H_graphOver_curveBand_of_breakpoint_pieces H hab hH
  · intro x y hax hxy hyb havoid
    have hsub : γ '' Ioo x y ⊆ γ '' Ioo a b := by
      apply Set.image_mono
      intro t ht
      exact ⟨hax.trans_lt ht.1, ht.2.trans_le hyb⟩
    have hFcont' : ContinuousOn F (TwoDim.curveBand (γ '' Ioo x y)) :=
      hFcont.mono (curveBand_mono hsub)
    have hFdef' : S.Definable (m + 2)
        (graphOver (TwoDim.curveBand (γ '' Ioo x y)) F) :=
      definable_graphOver_curveBand_of_subset
        (definable_curve_image hγdef (definable_intervalOne_Ioo S x y)) hsub hFdef
    have hbdd' : Bornology.IsBounded (graphOver (TwoDim.curveBand (γ '' Ioo x y)) F) :=
      hbdd.subset (graphOver_curveBand_subset hsub)
    have hbound : ∀ t ∈ Ioo x y, ∀ i, |γ t i| ≤ C := by
      intro t ht i
      exact hγC t ⟨hax.trans_lt ht.1, ht.2.trans_le hyb⟩ i
    have hreg (i : Fin (m + 2)) := (hregular i x y hax hxy hyb (fun z hz => by
      exact havoid z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩))).2
    have hex (i : Fin (m + 2)) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        MonotoneOn (fun t => σ * γ t i) (Ioo x y) := by
      rcases hreg i with hconst | hmono | hanti
      · refine ⟨1, Or.inl rfl, ?_⟩
        intro u hu v hv huv
        simp only [one_mul]
        exact le_of_eq (hconst u hu v hv)
      · exact ⟨1, Or.inl rfl, by simpa using hmono.monotoneOn⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        intro u hu v hv huv
        simp only [neg_mul, one_mul]
        exact neg_le_neg (hanti.antitoneOn hu hv huv)
    choose σ hσ hmono using hex
    exact H_graphOver_curveBand_of_signed_monotone S hC hγdef hσ hmono hbound
      hFcont' hFdef' hbdd'
  · intro z hz
    have hzab := hH z hz
    have hsub : γ '' ({z} : Set ℝ) ⊆ γ '' Ioo a b := by
      intro q hq
      obtain ⟨t, ht, rfl⟩ := hq
      rw [Set.mem_singleton_iff] at ht
      subst t
      exact ⟨z, hzab, rfl⟩
    have hFcont' : ContinuousOn F (TwoDim.curveBand (γ '' ({z} : Set ℝ))) :=
      hFcont.mono (curveBand_mono hsub)
    have hFdef' : S.Definable (m + 2)
        (graphOver (TwoDim.curveBand (γ '' ({z} : Set ℝ))) F) :=
      definable_graphOver_curveBand_of_subset
        (definable_curve_image hγdef (definable_intervalOne_singleton S z)) hsub hFdef
    have hbdd' : Bornology.IsBounded
        (graphOver (TwoDim.curveBand (γ '' ({z} : Set ℝ))) F) :=
      hbdd.subset (graphOver_curveBand_subset hsub)
    rw [Set.image_singleton] at hFcont' hFdef' hbdd' ⊢
    exact H_graphOver_curveBand_const S hC (fun i => hγC z hzab i)
      hFcont' hFdef' hbdd'

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.definable_intervalOne_singleton
#print axioms CountingOMinimal.CurvedSlicing.H_graphOver_curveBand_of_definable_coordinates

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- H²-finiteness for a graph over a real-endpoint band on a one-cell. -/
theorem H_graphOver_realBand_of_base_index_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {f g : Space m → ℝ}
    (hfd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = f (init p)})
    (hgd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = g (init p)})
    (hfg : ∀ x ∈ X, f x < g x)
    {F : Space (m + 1) → ℝ}
    (hFcont : ContinuousOn F (TwoDim.realBand X f g))
    (hFdef : S.Definable (m + 2) (graphOver (TwoDim.realBand X f g) F))
    (hbdd : Bornology.IsBounded (graphOver (TwoDim.realBand X f g) F)) :
    H (m + 2) 2 (graphOver (TwoDim.realBand X f g) F) ≠ ⊤ := by
  have hbddBand : Bornology.IsBounded (TwoDim.realBand X f g) :=
    isBounded_base_of_isBounded_graphOver hbdd
  obtain ⟨γ, hγ, hγdef⟩ := TwoDim.exists_augmentedCurve_of_base_index_one S hX hfd hgd
  have hbγ : Bornology.IsBounded (γ '' Ioo (-1 : ℝ) 1) :=
    TwoDim.isBounded_augmentedCurve_of_realBand hγ hfg hbddBand
  obtain ⟨C, hC, hγC⟩ := OneDim.exists_abs_bound_of_curve_isBounded hbγ
  have hset : TwoDim.curveBand (γ '' Ioo (-1 : ℝ) 1) = TwoDim.realBand X f g :=
    TwoDim.curveBand_eq_realBand hγ hfg
  have hFcont' : ContinuousOn F (TwoDim.curveBand (γ '' Ioo (-1 : ℝ) 1)) := by
    rwa [hset]
  have hFdef' : S.Definable (m + 2)
      (graphOver (TwoDim.curveBand (γ '' Ioo (-1 : ℝ) 1)) F) := by
    rwa [hset]
  have hbdd' : Bornology.IsBounded
      (graphOver (TwoDim.curveBand (γ '' Ioo (-1 : ℝ) 1)) F) := by
    rwa [hset]
  have h := H_graphOver_curveBand_of_definable_coordinates S hγdef
    (by norm_num : (-1 : ℝ) < 1) hC hγC hFcont' hFdef' hbdd'
  rwa [hset] at h

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.H_graphOver_realBand_of_base_index_one

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- H²-finiteness for a graph over an `EReal`-endpoint band on a one-cell. -/
theorem H_graphOver_erealBand_of_base_index_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {f g : Space m → EReal}
    (hfd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ g (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, f x < g x)
    {F : Space (m + 1) → ℝ}
    (hFcont : ContinuousOn F (TwoDim.erealBand X f g))
    (hFdef : S.Definable (m + 2) (graphOver (TwoDim.erealBand X f g) F))
    (hbdd : Bornology.IsBounded (graphOver (TwoDim.erealBand X f g) F)) :
    H (m + 2) 2 (graphOver (TwoDim.erealBand X f g) F) ≠ ⊤ := by
  let l : Space m → ℝ := fun x => (f x).toReal
  let u : Space m → ℝ := fun x => (g x).toReal
  have hbddBand : Bornology.IsBounded (TwoDim.erealBand X f g) :=
    isBounded_base_of_isBounded_graphOver hbdd
  have hfinite := TwoDim.finite_endpoints_of_bounded_erealBand hfg hbddBand
  have hset : TwoDim.erealBand X f g = TwoDim.realBand X l u := by
    ext p
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite (init p) hx
      have hfl : (l (init p) : EReal) = f (init p) := EReal.coe_toReal hFt hFb
      have hgu : (u (init p) : EReal) = g (init p) := EReal.coe_toReal hGt hGb
      rw [← hfl] at hlo
      rw [← hgu] at hhi
      exact ⟨hx, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · rintro ⟨hx, hlo, hhi⟩
      obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite (init p) hx
      have hfl : (l (init p) : EReal) = f (init p) := EReal.coe_toReal hFt hFb
      have hgu : (u (init p) : EReal) = g (init p) := EReal.coe_toReal hGt hGb
      refine ⟨hx, ?_, ?_⟩
      · rw [← hfl]
        exact_mod_cast hlo
      · rw [← hgu]
        exact_mod_cast hhi
  have hld : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = l (init p)} := by
    have hsetl : {p : Space (m + 1) | init p ∈ X ∧ lastCoord p = l (init p)} =
        {p : Space (m + 1) | init p ∈ X ∧ f (init p) = (lastCoord p : EReal)} := by
      ext p
      constructor
      · rintro ⟨hx, hval⟩
        obtain ⟨hFt, hFb, -⟩ := hfinite (init p) hx
        have hc := congrArg (fun r : ℝ => (r : EReal)) hval
        rw [show (l (init p) : EReal) = f (init p) from EReal.coe_toReal hFt hFb] at hc
        exact ⟨hx, hc.symm⟩
      · rintro ⟨hx, hval⟩
        obtain ⟨hFt, hFb, -⟩ := hfinite (init p) hx
        refine ⟨hx, ?_⟩
        have hc : (lastCoord p : EReal) = (l (init p) : EReal) := by
          rw [EReal.coe_toReal hFt hFb, hval]
        exact_mod_cast hc
    rw [hsetl]
    exact hfd
  have hud : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = u (init p)} := by
    have hsetu : {p : Space (m + 1) | init p ∈ X ∧ lastCoord p = u (init p)} =
        {p : Space (m + 1) | init p ∈ X ∧ g (init p) = (lastCoord p : EReal)} := by
      ext p
      constructor
      · rintro ⟨hx, hval⟩
        obtain ⟨-, -, hGt, hGb⟩ := hfinite (init p) hx
        have hc := congrArg (fun r : ℝ => (r : EReal)) hval
        rw [show (u (init p) : EReal) = g (init p) from EReal.coe_toReal hGt hGb] at hc
        exact ⟨hx, hc.symm⟩
      · rintro ⟨hx, hval⟩
        obtain ⟨-, -, hGt, hGb⟩ := hfinite (init p) hx
        refine ⟨hx, ?_⟩
        have hc : (lastCoord p : EReal) = (u (init p) : EReal) := by
          rw [EReal.coe_toReal hGt hGb, hval]
        exact_mod_cast hc
    rw [hsetu]
    exact hgd
  have hlu : ∀ x ∈ X, l x < u x := by
    intro x hx
    obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite x hx
    have hfl : (l x : EReal) = f x := EReal.coe_toReal hFt hFb
    have hgu : (u x : EReal) = g x := EReal.coe_toReal hGt hGb
    have hlt := hfg x hx
    rw [← hfl, ← hgu] at hlt
    exact_mod_cast hlt
  rw [hset] at hFcont hFdef hbdd ⊢
  exact H_graphOver_realBand_of_base_index_one S hX hld hud hlu hFcont hFdef hbdd

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.H_graphOver_erealBand_of_base_index_one

namespace CountingOMinimal
namespace CurvedSlicing

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly
local notation "graphOver" => PlanarGraphAssembly.graphOver

/-- Full Definition-5.5 rectifiability of a scalar graph over an
`EReal`-endpoint band on a one-cell. -/
theorem isHJRctifiable_graphOver_erealBand_of_base_index_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {f g : Space m → EReal}
    (hfc : ContinuousOn f X) (hgc : ContinuousOn g X)
    (hfd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ g (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, f x < g x)
    {F : Space (m + 1) → ℝ}
    (hFcont : ContinuousOn F (TwoDim.erealBand X f g))
    (hFdef : S.Definable (m + 2) (graphOver (TwoDim.erealBand X f g) F))
    (hbdd : Bornology.IsBounded (graphOver (TwoDim.erealBand X f g) F)) :
    IsHJRctifiable (graphOver (TwoDim.erealBand X f g) F) 2 := by
  have hbase : IsCell S (m + 1) (TwoDim.erealBand X f g) 2 := by
    exact IsCell.ivl hX hfc hgc hfd hgd hfg
  have hcell : IsCell S (m + 2) (graphOver (TwoDim.erealBand X f g) F) 2 :=
    IsCell.graph hbase hFcont hFdef
  exact (isJRectifiableModuloNull_cell_two S hcell).isHJRctifiable
    (H_graphOver_erealBand_of_base_index_one S hX hfd hgd hfg hFcont hFdef hbdd)

end
end CurvedSlicing
end CountingOMinimal

#print axioms CountingOMinimal.CurvedSlicing.isHJRctifiable_graphOver_erealBand_of_base_index_one
