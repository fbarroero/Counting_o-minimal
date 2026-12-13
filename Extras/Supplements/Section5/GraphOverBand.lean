/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: a graph over a band over a curve has finite H² — the hard shape at d = 2, done

Paper context: §5, Proposition 5.6.  Peeling the cell structure of a 2-cell, the shape that was left
at `d = 2` is a definable continuous graph over a **band over a curve** (the pure band case is
`Extras/Supplements/Section5/TwoDim.lean`).  This file proves its `H²`-finiteness, in **every** ambient dimension, with no
regularity hypothesis on the outer function:

* `GraphTower.H_graph_over_erealBand_of_base_one_ne_top` — for a 1-cell `X ⊆ Space m`, continuous
  definable `EReal` endpoints `F < G`, and any `Hout` that is continuous on the band
  `erealBand X F G`, with definable bounded graph:
  `H (m+2) 2 (graph) ≠ ⊤`;
* `GraphTower.isHJRctifiable_graph_over_erealBand_of_base_one` — the same in
  `IsHJRctifiable _ 2` form;
* `GraphTower.finiteDefinableCellLipschitzParametrizationTwo_erealBand_of_base_one` — the chart
  construction behind it: every bounded `erealBand` over a 1-cell has a finite cover by **definable**
  planar-cell Lipschitz charts (signed-speed inverse charts, affine band charts, finite breakpoint
  decomposition, all definable by Lemma 3.8(iii));
* `GraphTower.boundedGraphCellTwoExactMeasureFinite_of_definableCellLipschitzCharts` — the general
  reduction: `BoundedGraphCellTwoExactMeasureFinite S` follows from
  `FiniteDefinableCellLipschitzChartsTwo S` (every bounded 2-cell covered by finitely many definable
  Lipschitz charts from planar cells of index `≤ 2`).  Note the input is *definable* charts: ordinary
  `IsJRectifiable` charts erase definability and are not enough.

So `d = 2` is left with graph *towers* over a band (a band with graphs stacked on it), and three
single-input reductions are on record for them: this one, `Section5/CurvedBaseReduction.lean` and
`Section5/CroftonFiniteness.lean`.

Provenance: swarm `smxfd0g23`, member m6; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.PlanarGraphFiniteness
import Extras.Supplements.Section5.LowerIndexGraphNull
import CountingOMinimal.Section5.LipschitzTransport
import CountingOMinimal.Section5.LipschitzCells
import Extras.Supplements.Section5.TwoDim
import Extras.Supplements.Section5.SurfaceOperations
import CountingOMinimal.Section3.CR.GraphCase
import Extras.Alternatives.Section5.PlanarGraphFinitenessAlternate
import CountingOMinimal.Section3.CR.Main

namespace CountingOMinimal
namespace GraphTower

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section


/-- A finite exact parametrization of a set in `Space n` by definable maps
on planar cells of index at most two, Lipschitz on their cell domains. -/
def FiniteDefinableCellLipschitzParametrizationTwo
    (S : OMinStructure) {n : ℕ} (C : Set (Space n)) : Prop :=
  ∃ (k : ℕ) (B : Fin k → Set (Space 2)) (e : Fin k → ℕ) (L : Fin k → NNReal)
      (f : Fin k → Space 2 → Space n),
    (∀ i, IsCell S 2 (B i) (e i)) ∧ (∀ i, e i ≤ 2) ∧
    (∀ i, Bornology.IsBounded (B i)) ∧
    (∀ i, LipschitzOnWith (L i) (f i) (B i)) ∧
    (∀ i, S.Definable (2 + n) (graphOf (f i))) ∧
    C = ⋃ i, f i '' B i

/-- The named input used by the flattening reduction: every bounded two-cell
has finite definable planar-cell Lipschitz charts. -/
def FiniteDefinableCellLipschitzChartsTwo (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)}, IsCell S n C 2 → Bornology.IsBounded C →
    FiniteDefinableCellLipschitzParametrizationTwo S C

/-- Lift a planar scalar graph by a curved base chart. -/
def graphLift {n : ℕ} (f : Space 2 → Space n) (q : Space 3) : Space (n + 1) :=
  snocPt (f (init q)) (lastCoord q)

lemma graphLift_image {n : ℕ} {X : Set (Space n)} {B : Set (Space 2)}
    {F : Space n → ℝ} {f : Space 2 → Space n} (hmaps : MapsTo f B X) :
    graphLift f '' PlanarGraphAssembly.graphOver B (fun u => F (f u)) =
      PlanarGraphAssembly.graphOver (f '' B) F := by
  ext p
  constructor
  · rintro ⟨q, ⟨hqB, hqval⟩, rfl⟩
    refine ⟨⟨init q, hqB, by simp [graphLift]⟩, ?_⟩
    simpa [graphLift] using hqval
  · rintro ⟨⟨u, huB, hfu⟩, hpval⟩
    refine ⟨snocPt u (F (f u)), ⟨by simpa using huB, by simp⟩, ?_⟩
    simp only [graphLift, init_snocPt, lastCoord_snocPt]
    rw [hfu, ← hpval]
    exact snocPt_init_lastCoord p

lemma lipschitzOnWith_graphLift {n : ℕ} {B : Set (Space 2)}
    {f : Space 2 → Space n} {h : Space 2 → ℝ} {L : NNReal}
    (hf : LipschitzOnWith L f B) :
    LipschitzOnWith (max L 1) (graphLift f)
      (PlanarGraphAssembly.graphOver B h) := by
  have hmaps : MapsTo (@init 2) (PlanarGraphAssembly.graphOver B h) B :=
    fun _ hq => hq.1
  have hfi : LipschitzOnWith L (fun q : Space 3 => f (init q))
      (PlanarGraphAssembly.graphOver B h) := by
    simpa only [Function.comp_def, mul_one] using
      hf.comp lipschitzWith_init.lipschitzOnWith hmaps
  have hlast : LipschitzOnWith 1 (@lastCoord 2)
      (PlanarGraphAssembly.graphOver B h) := lipschitzWith_lastCoord.lipschitzOnWith
  change LipschitzOnWith (max L 1)
    (fun q : Space 3 => snocPt (f (init q)) (lastCoord q))
    (PlanarGraphAssembly.graphOver B h)
  simpa only [one_mul, Function.comp_def,
    MonotoneGraph.prodRealIsometry_apply] using
    (MonotoneGraph.prodRealIsometry n).isometry.lipschitzWith.comp_lipschitzOnWith
      (hfi.prodMk hlast)

lemma isBounded_graphOver_of_bounded {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}
    (hB : Bornology.IsBounded B) (hf : Bornology.IsBounded (f '' B)) :
    Bornology.IsBounded (PlanarGraphAssembly.graphOver B f) := by
  let e := MonotoneGraph.prodRealIsometry n
  apply (e.isometry.lipschitzWith.isBounded_image (hB.prod hf)).subset
  rintro p ⟨hpB, hpval⟩
  refine ⟨(init p, lastCoord p), ⟨hpB, ?_⟩, ?_⟩
  · exact ⟨init p, hpB, hpval.symm⟩
  rw [show ((init p, lastCoord p) : Space n × ℝ) = (init p, lastCoord p) from rfl,
    MonotoneGraph.prodRealIsometry_apply]
  exact snocPt_init_lastCoord p

/-- Pulling a restricted definable scalar graph back through a total definable
chart preserves definability on the chart domain. -/
lemma definable_graphOver_comp {S : OMinStructure} {n : ℕ}
    {X : Set (Space n)} {B : Set (Space 2)} {F : Space n → ℝ} {f : Space 2 → Space n}
    (hXdef : S.Definable n X)
    (hFdef : S.Definable (n + 1)
      {q | init q ∈ X ∧ lastCoord q = F (init q)})
    (hfdef : S.Definable (2 + n) (graphOf f)) (hmaps : MapsTo f B X)
    (hBdef : S.Definable 2 B) :
    S.Definable 3 (PlanarGraphAssembly.graphOver B (fun u => F (f u))) := by
  have hreal : DRealOn S n X F := (dRealOn_iff (S := S)).mpr hFdef
  let F₀ : Space n → ℝ := extendReal X F
  have hF₀def : S.Definable (n + 1) (graphOn F₀) :=
    definable_graphOn_extendReal hXdef hreal
  have hcomp : S.Definable 3 (graphOn (fun u : Space 2 => F₀ (f u))) :=
    definable_graphOn_comp S (dmapOn_univ_of_graphOf hfdef) hF₀def
  have huniv : S.Definable 3
      (PlanarGraphAssembly.graphOver Set.univ (fun u => F₀ (f u))) := by
    have hset : PlanarGraphAssembly.graphOver Set.univ (fun u : Space 2 => F₀ (f u)) =
        graphOn (fun u : Space 2 => F₀ (f u)) := by
      ext q
      simp [PlanarGraphAssembly.graphOver, graphOn, eq_comm]
    rw [hset]
    exact hcomp
  have hgr₀ : S.Definable 3 (PlanarGraphAssembly.graphOver B (fun u => F₀ (f u))) :=
    PlanarGraphAssembly.definable_graphOver_of_subset hBdef (Set.subset_univ B) huniv
  convert hgr₀ using 1
  ext q
  simp only [PlanarGraphAssembly.graphOver, mem_ofPred_eq]
  by_cases hqB : init q ∈ B
  · simp only [F₀, extendReal_of_mem (hmaps hqB)]
  · simp [hqB]

/-- Finiteness on one definable Lipschitz chart of the base. -/
lemma H_graphLift_graphOver_ne_top (S : OMinStructure) {n e : ℕ}
    {X : Set (Space n)} {B : Set (Space 2)} {F : Space n → ℝ} {f : Space 2 → Space n}
    {L : NNReal} (hXdef : S.Definable n X) (hFc : ContinuousOn F X)
    (hFdef : S.Definable (n + 1)
      {q | init q ∈ X ∧ lastCoord q = F (init q)})
    (hbdd : Bornology.IsBounded
      {q | init q ∈ X ∧ lastCoord q = F (init q)})
    (hB : IsCell S 2 B e) (he : e ≤ 2) (hBbdd : Bornology.IsBounded B)
    (hf : LipschitzOnWith L f B) (hfdef : S.Definable (2 + n) (graphOf f))
    (hmaps : MapsTo f B X) :
    H (n + 1) 2 (graphLift f ''
      PlanarGraphAssembly.graphOver B (fun u => F (f u))) ≠ ⊤ := by
  have hcont : ContinuousOn (fun u => F (f u)) B :=
    hFc.comp hf.continuousOn hmaps
  have hgr : S.Definable 3 (PlanarGraphAssembly.graphOver B (fun u => F (f u))) :=
    definable_graphOver_comp hXdef hFdef hfdef hmaps (IsCell.definable S hB)
  have hFX : Bornology.IsBounded (F '' X) := by
    change Bornology.IsBounded (PlanarGraphAssembly.graphOver X F) at hbdd
    exact PlanarGraphAssembly.isBounded_image_of_isBounded_graphOver hbdd
  have hheights : Bornology.IsBounded ((fun u => F (f u)) '' B) := by
    apply hFX.subset
    rintro y ⟨u, huB, rfl⟩
    exact ⟨f u, hmaps huB, rfl⟩
  have hgbdd : Bornology.IsBounded
      (PlanarGraphAssembly.graphOver B (fun u => F (f u))) :=
    isBounded_graphOver_of_bounded hBbdd hheights
  have hsource : H 3 2 (PlanarGraphAssembly.graphOver B (fun u => F (f u))) ≠ ⊤ := by
    by_cases he2 : e = 2
    · subst e
      exact PlanarGraphAssembly.H_graph_cell_two_ne_top S hB hcont hgr hgbdd
    · have he1 : e ≤ 1 := by omega
      exact measure_ne_top_graph_cell_of_index_le_one S hB he1 hcont hgr hgbdd
  exact H_image_ne_top_of_lipschitzOnWith_general
    (lipschitzOnWith_graphLift (h := fun u => F (f u)) hf) hsource

/-- Finite definable Lipschitz charts for one bounded 2-cell give H²-finiteness
for every bounded continuous definable scalar graph over that cell. -/
theorem H_graph_cell_two_ne_top_of_finiteDefinableCellLipschitzParametrization
    (S : OMinStructure) {n : ℕ} {X : Set (Space n)} {F : Space n → ℝ}
    (hX : IsCell S n X 2) (hFc : ContinuousOn F X)
    (hFdef : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = F (init q)})
    (hbdd : Bornology.IsBounded {q | init q ∈ X ∧ lastCoord q = F (init q)})
    (hparam : FiniteDefinableCellLipschitzParametrizationTwo S X) :
    H (n + 1) 2 {q | init q ∈ X ∧ lastCoord q = F (init q)} ≠ ⊤ := by
  classical
  have hXdef : S.Definable n X := IsCell.definable S hX
  obtain ⟨k, B, e, L, f, hB, he, hBbdd, hf, hfdef, hcover⟩ := hparam
  have hmaps (i : Fin k) : MapsTo (f i) (B i) X := by
    intro u hu
    have hu' : f i u ∈ ⋃ j, f j '' B j := by
      apply mem_iUnion.mpr
      exact ⟨i, u, hu, rfl⟩
    rwa [← hcover] at hu'
  have hi (i : Fin k) : H (n + 1) 2 (graphLift (f i) ''
      PlanarGraphAssembly.graphOver (B i) (fun u => F (f i u))) ≠ ⊤ :=
    H_graphLift_graphOver_ne_top S hXdef hFc hFdef hbdd (hB i) (he i)
      (hBbdd i) (hf i) (hfdef i) (hmaps i)
  have hi' (i : Fin k) : H (n + 1) 2
      (PlanarGraphAssembly.graphOver (f i '' B i) F) ≠ ⊤ := by
    rw [← graphLift_image (hmaps := hmaps i)]
    exact hi i
  have htotal' : H (n + 1) 2
      (⋃ i ∈ (Set.univ : Set (Fin k)),
        PlanarGraphAssembly.graphOver (f i '' B i) F) ≠ ⊤ := by
    apply measure_biUnion_ne_top (Set.finite_univ (α := Fin k))
    intro i _
    exact hi' i
  have htotal : H (n + 1) 2
      (⋃ i, PlanarGraphAssembly.graphOver (f i '' B i) F) ≠ ⊤ := by
    simpa only [Set.mem_univ, iUnion_true] using htotal'
  apply ne_top_of_le_ne_top htotal
  apply measure_mono
  intro q hq
  have hbase : init q ∈ ⋃ i, f i '' B i := by
    rw [← hcover]
    exact hq.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp hbase
  apply mem_iUnion.mpr
  exact ⟨i, hi, hq.2⟩

/-- **Flattening reduction.** Finite definable Lipschitz charts for all bounded
2-cells imply the general graph-only H²-finiteness input, in every ambient
dimension. -/
theorem boundedGraphCellTwoExactMeasureFinite_of_definableCellLipschitzCharts
    (S : OMinStructure) (hcharts : FiniteDefinableCellLipschitzChartsTwo S) :
    BoundedGraphCellTwoExactMeasureFinite S := by
  intro n X F hX hFc hFdef hbdd
  apply H_graph_cell_two_ne_top_of_finiteDefinableCellLipschitzParametrization
    S hX hFc hFdef hbdd
  apply hcharts hX
  exact PlanarGraphAssembly.isBounded_base_of_isBounded_graphOver
    (B := X) (f := F) hbdd

#print axioms CountingOMinimal.GraphTower.H_graph_cell_two_ne_top_of_finiteDefinableCellLipschitzParametrization
#print axioms CountingOMinimal.GraphTower.boundedGraphCellTwoExactMeasureFinite_of_definableCellLipschitzCharts


/-- The one-coordinate version of a curve with definable coordinate graphs is
definable in `DMapOn` form on the corresponding parameter cell. -/
lemma dmapOn_curve_of_graphF (S : OMinStructure) {n : ℕ}
    {γ : ℝ → Space n} {a b : ℝ}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i))) :
    DMapOn S {u : Space 1 | u 0 ∈ Ioo a b} (fun u => γ (u 0)) := by
  let A : Set (Space 1) := {u | u 0 ∈ Ioo a b}
  have hi (i : Fin n) : S.Definable (1 + n)
      {q : Space (1 + n) | q (Fin.natAdd 1 i) = γ (q 0) i} := by
    let e : Fin 2 → Fin (1 + n) := ![0, Fin.natAdd 1 i]
    have hpre := definable_coordMap_preimage S e (hγdef i)
    convert hpre using 1
    ext q
    simp only [coordMap, graphF, mem_ofPred_eq]
    have he0 : q (e 0) = q 0 := rfl
    have he1 : q (e 1) = q (Fin.natAdd 1 i) := rfl
    rw [he0, he1]
  have hall := definable_setOf_forall S
    (fun i : Fin n => {q : Space (1 + n) |
      q (Fin.natAdd 1 i) = γ (q 0) i}) hi
  have hdom : S.Definable (1 + n) {q : Space (1 + n) | q 0 ∈ Ioo a b} := by
    have h := definable_cylFst S n (definable_Ioo S a b)
    convert h using 1
    ext q
    rfl
  have hboth := lemma_3_1_i_proof S hdom hall
  rw [DMapOn]
  have hset : {q : Space (1 + n) | fst q ∈ A ∧ snd q = γ (fst q 0)} =
      {q : Space (1 + n) | q 0 ∈ Ioo a b} ∩
        ⋂ i, {q : Space (1 + n) | q (Fin.natAdd 1 i) = γ (q 0) i} := by
    ext q
    simp only [A, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hdom, hval⟩
      refine ⟨hdom, fun i => ?_⟩
      exact congrFun hval i
    · rintro ⟨hdom, hrel⟩
      refine ⟨hdom, funext fun i => ?_⟩
      exact hrel i
  rw [hset]
  exact hboth

/-- Definability of the signed-speed map on the whole one-dimensional space. -/
lemma definable_signedSpeed_spaceOne (S : OMinStructure) {n : ℕ}
    {σ : Fin n → ℝ} {γ : ℝ → Space n}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i))) :
    S.Definable 2 (graphOn (fun u : Space 1 =>
      u 0 + ∑ i, σ i * γ (u 0) i)) := by
  have hcoord (i : Fin n) : S.Definable 2 (graphOn (fun u : Space 1 => γ (u 0) i)) := by
    convert hγdef i using 1
    ext q
    simp [graphOn, graphF, init, lastCoord, eq_comm]
  have hmul (i : Fin n) : S.Definable 2
      (graphOn (fun u : Space 1 => σ i * γ (u 0) i)) :=
    definable_graphOn_const_mul (S := S) (σ i) (hcoord i)
  have hsum := definable_graphOn_finset_sum (S := S) Finset.univ
    (fun i (u : Space 1) => σ i * γ (u 0) i) (fun i _ => hmul i)
  have hid : S.Definable 2 (graphOn (fun u : Space 1 => u 0)) := by
    have h := S.definable_eq 2 (Fin.castSucc (0 : Fin 1)) (Fin.last 1)
    convert h using 1
    ext q
    simp [graphOn, init, lastCoord, eq_comm]
  exact definable_graphOn_add hid hsum

/-- Lemma 3.8(iii) applied to signed speed: the curve reparametrization is
definable on its exact signed-speed range. -/
lemma dmapOn_curveParam_signedSpeed (S : OMinStructure) {n : ℕ}
    {σ : Fin n → ℝ} {γ : ℝ → Space n} {a b : ℝ}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Ioo a b)) :
    let A : Set (Space 1) := {u | u 0 ∈ Ioo a b}
    let sg : Space 1 → ℝ := fun u => u 0 + ∑ i, σ i * γ (u 0) i
    let v : Space 1 → Space 1 := fun u _ => sg u
    DMapOn S (v '' A) (OneDim.curveParam σ γ (Ioo a b)) := by
  let A : Set (Space 1) := {u | u 0 ∈ Ioo a b}
  let sg : Space 1 → ℝ := fun u => u 0 + ∑ i, σ i * γ (u 0) i
  let v : Space 1 → Space 1 := fun u _ => sg u
  have hsg : S.Definable 2 (graphOn sg) := definable_signedSpeed_spaceOne S hγdef
  have hv : DMapOn S univ v := by
    apply dmapOn_of_graphOn
    simpa only [v, graphOf_spaceOne_eq] using hsg
  have hA : S.Definable 1 A := definable_Ioo S a b
  have hvA : S.IsDefinableOn A v := definableMap_restrict S hA hv (Set.subset_univ A)
  have hspeed (t : ℝ) : sg (OneDim.oneReal t) = OneDim.signedSpeed σ γ t := by
    rfl
  have hsginj : InjOn sg A := by
    intro x hx y hy hxy
    have hxR : x = OneDim.oneReal (x 0) := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    have hyR : y = OneDim.oneReal (y 0) := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    have hs : OneDim.signedSpeed σ γ (x 0) = OneDim.signedSpeed σ γ (y 0) := by
      calc
        OneDim.signedSpeed σ γ (x 0) = sg (OneDim.oneReal (x 0)) := (hspeed _).symm
        _ = sg x := congrArg sg hxR.symm
        _ = sg y := hxy
        _ = sg (OneDim.oneReal (y 0)) := congrArg sg hyR
        _ = OneDim.signedSpeed σ γ (y 0) := hspeed _
    have heq : x 0 = y 0 :=
      (OneDim.strictMonoOn_signedSpeed (n := n) (γ := γ) hmono).injOn hx hy hs
    funext i
    rw [Subsingleton.elim i 0]
    exact heq
  have hinj : InjOn v A := by
    intro x hx y hy hxy
    apply hsginj hx hy
    exact congrFun hxy 0
  have hbij : BijOn v A (v '' A) := by
    refine ⟨?_, hinj, ?_⟩
    · intro x hx
      exact ⟨x, hx, rfl⟩
    · intro y hy
      exact hy
  have hinv := lemma_3_8_iii_invFunOn S hvA hbij
  have hinv' : DMapOn S (v '' A) (Function.invFunOn v A) := by
    exact hinv
  have hγA : DMapOn S A (fun u => γ (u 0)) := dmapOn_curve_of_graphF S hγdef
  have hmaps : MapsTo (Function.invFunOn v A) (v '' A) A := by
    intro u hu
    exact Function.invFunOn_mem hu
  have hcomp := definableMap_comp S hinv' hγA hmaps
  have heq : EqOn (fun u => γ ((Function.invFunOn v A u) 0))
      (OneDim.curveParam σ γ (Ioo a b)) (v '' A) := by
    intro u hu
    have huS : u 0 ∈ OneDim.signedSpeed σ γ '' Ioo a b := by
      obtain ⟨x, hxA, hxv⟩ := hu
      refine ⟨x 0, hxA, ?_⟩
      rw [← hspeed]
      exact congrFun hxv 0
    simp only [OneDim.curveParam]
    congr 1
    have hv_mem : Function.invFunOn v A u ∈ A := Function.invFunOn_mem hu
    have hs_mem : OneDim.oneReal
          (Function.invFunOn (OneDim.signedSpeed σ γ) (Ioo a b) (u 0)) ∈ A :=
      Function.invFunOn_mem huS
    have hvec : Function.invFunOn v A u = OneDim.oneReal
        (Function.invFunOn (OneDim.signedSpeed σ γ) (Ioo a b) (u 0)) :=
      hsginj hv_mem hs_mem (by
        calc
          sg (Function.invFunOn v A u) = (v (Function.invFunOn v A u)) 0 := rfl
          _ = u 0 := congrFun (Function.invFunOn_eq hu) 0
          _ = OneDim.signedSpeed σ γ
              (Function.invFunOn (OneDim.signedSpeed σ γ) (Ioo a b) (u 0)) :=
            (Function.invFunOn_eq huS).symm
          _ = sg (OneDim.oneReal
              (Function.invFunOn (OneDim.signedSpeed σ γ) (Ioo a b) (u 0))) :=
            (hspeed _).symm)
    exact congrFun hvec 0
  rw [DMapOn] at hcomp ⊢
  convert hcomp using 1
  ext q
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hqB, hqval⟩
    exact ⟨hqB, hqval.trans (heq hqB).symm⟩
  · rintro ⟨hqB, hqval⟩
    exact ⟨hqB, hqval.trans (heq hqB)⟩

/-- Definability of dropping the last coordinate. -/
lemma dmapOn_init_total (S : OMinStructure) {n : ℕ} :
    DMapOn S univ (@init n) := by
  have hi (i : Fin n) : S.Definable ((n + 1) + n)
      {q : Space ((n + 1) + n) |
        q (Fin.natAdd (n + 1) i) = q (Fin.castAdd n (Fin.castSucc i))} :=
    S.definable_eq _ _ _
  have hall := definable_setOf_forall S
    (fun i : Fin n => {q : Space ((n + 1) + n) |
      q (Fin.natAdd (n + 1) i) = q (Fin.castAdd n (Fin.castSucc i))}) hi
  rw [DMapOn]
  have hset : {q : Space ((n + 1) + n) |
      fst q ∈ (univ : Set (Space (n + 1))) ∧ snd q = init (fst q)} =
      ⋂ i, {q : Space ((n + 1) + n) |
        q (Fin.natAdd (n + 1) i) = q (Fin.castAdd n (Fin.castSucc i))} := by
    ext q
    simp only [mem_iInter, mem_ofPred_eq, mem_univ, true_and]
    constructor
    · intro h i
      exact congrFun h i
    · intro h
      funext i
      exact h i
  rw [hset]
  exact hall

lemma definable_graphOn_eval (S : OMinStructure) {n : ℕ} (i : Fin n) :
    S.Definable (n + 1) (graphOn (fun x : Space n => x i)) := by
  have h := S.definable_eq (n + 1) (Fin.castSucc i) (Fin.last n)
  convert h using 1
  ext q
  simp [graphOn, init, lastCoord, eq_comm]

/-- Total definability of the affine band lift of a total definable curve chart. -/
lemma definable_graphOf_bandLift (S : OMinStructure) {m : ℕ}
    {Γ : Space 1 → Space (m + 2)}
    (hΓ : S.Definable (1 + (m + 2)) (graphOf Γ)) :
    S.Definable (2 + (m + 1)) (graphOf (TwoDim.bandLift Γ)) := by
  let ξ : Space 2 → Space 1 := fun u => OneDim.oneReal (u 0)
  let Γ' : Space 2 → Space (m + 2) := fun u => Γ (ξ u)
  have hξ : DMapOn S univ ξ := dmapOn_coord S (0 : Fin 2)
  have hΓ' : DMapOn S univ Γ' :=
    definableMap_comp S hξ (dmapOn_univ_of_graphOf hΓ) (fun u _ => Set.mem_univ (ξ u))
  have hbase₁ : DMapOn S univ (fun u => init (Γ' u)) :=
    definableMap_comp S hΓ' (dmapOn_init_total S) (fun u _ => Set.mem_univ (Γ' u))
  have hbase : DMapOn S univ (fun u => init (init (Γ' u))) :=
    definableMap_comp S hbase₁ (dmapOn_init_total S) (fun u _ => Set.mem_univ (init (Γ' u)))
  have hlow : S.Definable 3 (graphOn (fun u : Space 2 =>
      Γ' u (Fin.castSucc (Fin.last m)))) :=
    definable_graphOn_comp S hΓ' (definable_graphOn_eval S (Fin.castSucc (Fin.last m)))
  have hhigh : S.Definable 3 (graphOn (fun u : Space 2 => Γ' u (Fin.last (m + 1)))) :=
    definable_graphOn_comp S hΓ' (definable_graphOn_eval S (Fin.last (m + 1)))
  have ht : S.Definable 3 (graphOn (fun u : Space 2 => u 1)) :=
    definable_graphOn_eval S (1 : Fin 2)
  have hone : S.Definable 3 (graphOn (fun _ : Space 2 => (1 : ℝ))) :=
    definable_graphOn_const (S := S) (m := 2) 1
  have hneg : S.Definable 3 (graphOn (fun u : Space 2 => (-1 : ℝ) * u 1)) :=
    definable_graphOn_const_mul (S := S) (-1) ht
  have h1t : S.Definable 3 (graphOn (fun u : Space 2 => 1 + (-1 : ℝ) * u 1)) :=
    definable_graphOn_add hone hneg
  have hprod₁ := SurfaceOp.definable_graphOn_mul h1t hlow
  have hprod₂ := SurfaceOp.definable_graphOn_mul ht hhigh
  have hheight₀ := definable_graphOn_add hprod₁ hprod₂
  have hheight : S.Definable 3 (graphOn (fun u : Space 2 =>
      (1 - u 1) * Γ' u (Fin.castSucc (Fin.last m)) +
        u 1 * Γ' u (Fin.last (m + 1)))) := by
    simpa only [sub_eq_add_neg, neg_one_mul] using hheight₀
  have hmap := definable_snocPtPair (S := S) hbase hheight
  have heq : (fun u : Space 2 => snocPt (init (init (Γ' u)))
      ((1 - u 1) * Γ' u (Fin.castSucc (Fin.last m)) +
        u 1 * Γ' u (Fin.last (m + 1)))) = TwoDim.bandLift Γ := by
    funext u
    rfl
  rw [heq] at hmap
  exact graphOf_of_dmapOn_univ hmap


/-- Definability of the graph of a constant scalar function over a cell. -/
lemma definable_const_graph_over {S : OMinStructure} {C : Set (Space 1)}
    (hC : S.Definable 1 C) (c : ℝ) :
    S.Definable 2 {p : Space 2 | init p ∈ C ∧ lastCoord p = c} := by
  apply definable_graphOn_subset (X := (Set.univ : Set (Space 1)))
    (f := fun _ : Space 1 => c) (Set.subset_univ C) ?_ hC
  have h := definable_graphOn_const (S := S) (m := 1) c
  convert h using 1
  ext p
  simp [graphOn, eq_comm]

lemma isCell_bandLiftDomain {S : OMinStructure} {C : Set (Space 1)} {e : ℕ}
    (hC : IsCell S 1 C e) :
    IsCell S 2 (TwoDim.bandLiftDomain C) (e + 1) := by
  have hCd : S.Definable 1 C := IsCell.definable S hC
  have hb := FinitenessTwo.IsCell.realBand hC
    (l := fun _ => (0 : ℝ)) (u := fun _ => (1 : ℝ))
    continuousOn_const continuousOn_const
    (definable_const_graph_over hCd 0) (definable_const_graph_over hCd 1)
    (fun _ _ => by norm_num)
  convert hb using 1
  ext u
  have hi : init u = OneDim.oneReal (u 0) := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  change (OneDim.oneReal (u 0) ∈ C ∧ u 1 ∈ Ioo (0 : ℝ) 1) ↔
    (init u ∈ C ∧ 0 < lastCoord u ∧ lastCoord u < 1)
  rw [← hi]
  rfl

/-- Finite definable planar-cell Lipschitz parametrizations are closed under
binary unions. -/
theorem FiniteDefinableCellLipschitzParametrizationTwo.union
    {S : OMinStructure} {n : ℕ} {A B : Set (Space n)}
    (hA : FiniteDefinableCellLipschitzParametrizationTwo S A)
    (hB : FiniteDefinableCellLipschitzParametrizationTwo S B) :
    FiniteDefinableCellLipschitzParametrizationTwo S (A ∪ B) := by
  classical
  obtain ⟨k, BA, eA, LA, fA, hBA, heA, hBbA, hfA, hfdA, hcovA⟩ := hA
  obtain ⟨l, BB, eB, LB, fB, hBB, heB, hBbB, hfB, hfdB, hcovB⟩ := hB
  refine ⟨k + l, Fin.append BA BB, Fin.append eA eB, Fin.append LA LB,
    Fin.append fA fB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (m := k) (n := l) (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact hBA j
    · exact hBB j
  · intro i
    refine Fin.addCases (m := k) (n := l) (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact heA j
    · exact heB j
  · intro i
    refine Fin.addCases (m := k) (n := l) (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact hBbA j
    · exact hBbB j
  · intro i
    refine Fin.addCases (m := k) (n := l) (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact hfA j
    · exact hfB j
  · intro i
    refine Fin.addCases (m := k) (n := l) (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact hfdA j
    · exact hfdB j
  rw [hcovA, hcovB]
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := hx
      exact ⟨Fin.castAdd l i, by simpa using hi⟩
    · obtain ⟨i, hi⟩ := hx
      exact ⟨Fin.natAdd k i, by simpa using hi⟩
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.addCases (m := k) (n := l) (fun j => ?_) (fun j => ?_) i
    · intro h
      exact Or.inl ⟨j, by simpa using h⟩
    · intro h
      exact Or.inr ⟨j, by simpa using h⟩

/-- Lift one definable Lipschitz curve chart to finite definable planar-cell
charts of its vertical band. -/
theorem finiteDefinableCellLipschitzParametrizationTwo_curveBand_of_chart
    (S : OMinStructure) {m : ℕ} {B : Set (Space 1)} {K : NNReal} {C : ℝ}
    {Γ : Space 1 → Space (m + 2)} {Q : Set (Space (m + 2))}
    (hΓ : DMapOn S B Γ) (hBbdd : Bornology.IsBounded B)
    (hΓlip : LipschitzOnWith K Γ B) (hΓimage : Γ '' B = Q)
    (hC : 0 ≤ C) (hbound : ∀ q ∈ Q, ∀ i, |q i| ≤ C) :
    FiniteDefinableCellLipschitzParametrizationTwo S (TwoDim.curveBand Q) := by
  classical
  have hBdef : S.Definable 1 B := definable_of_DMapOn S hΓ
  let Γe : Space 1 → Space (m + 2) := piecewiseMap B Γ 0
  have hΓe : S.Definable (1 + (m + 2)) (graphOf Γe) := by
    apply graphOf_of_dmapOn_univ
    apply definableMap_piecewise S hΓ
    exact dmapOn_const S (S.definable_compl _ hBdef) 0
  have hΓe_eq : EqOn Γe Γ B := fun _ hx => piecewiseMap_of_mem hx
  have hΓelip : LipschitzOnWith K Γe B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hΓe_eq hx, hΓe_eq hy]
    exact hΓlip.dist_le_mul x hx y hy
  have hΓeimage : Γe '' B = Q := by
    rw [← hΓimage]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hΓe_eq hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hΓe_eq hx⟩
  have hbDef : S.Definable (2 + (m + 1)) (graphOf (TwoDim.bandLift Γe)) :=
    definable_graphOf_bandLift S hΓe
  obtain ⟨D, hDcell, -, hDcover, hDadapted⟩ :=
    cellDecomposition_pos_unconditional (S := S) 1 (by omega) B hBdef
  let E : Finset (Set (Space 1)) := D.filter (fun X => X ⊆ B)
  have hBE : B = ⋃₀ (E : Set (Set (Space 1))) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨X, hXD, hxX⟩ := hDcover x
      have hXB : X ⊆ B := by
        rcases hDadapted X hXD with hXB | hdisj
        · exact hXB
        · exact False.elim (Set.disjoint_left.1 hdisj hxX hx)
      exact ⟨X, by simp [E, hXD, hXB], hxX⟩
    · intro x hx
      obtain ⟨X, hXE, hxX⟩ := hx
      exact ((Finset.mem_filter.1 hXE).2) hxX
  let ι := Fin E.card
  let X : ι → Set (Space 1) := fun i => (E.equivFin.symm i : Set (Space 1))
  have hXE (i : ι) : X i ∈ E := (E.equivFin.symm i).property
  have hXB (i : ι) : X i ⊆ B := (Finset.mem_filter.1 (hXE i)).2
  choose e he using fun i => hDcell (X i) ((Finset.mem_filter.1 (hXE i)).1)
  choose L hL using fun i : ι => (show ∃ K : NNReal, K = K from ⟨0, rfl⟩)
  let chart : ι → Space 2 → Space (m + 1) := fun _ => TwoDim.bandLift Γe
  let domain : ι → Set (Space 2) := fun i => TwoDim.bandLiftDomain (X i)
  let index : ι → ℕ := fun i => e i + 1
  let lip : ι → NNReal := fun _ => 3 * K + Real.toNNReal (2 * C) + 1
  have hcell (i : ι) : IsCell S 2 (domain i) (index i) :=
    isCell_bandLiftDomain (he i)
  have hindex (i : ι) : index i ≤ 2 := by
    have hle := (he i).index_le
    dsimp only [index]
    omega
  have hdomainBdd (i : ι) : Bornology.IsBounded (domain i) := by
    apply TwoDim.isBounded_bandLiftDomain
    exact hBbdd.subset (hXB i)
  have hdomainSub (i : ι) : domain i ⊆ TwoDim.bandLiftDomain B := by
    intro u hu
    exact ⟨hXB i hu.1, hu.2⟩
  have hlipCurve : LipschitzOnWith K Γe B := hΓelip
  have hbandLip (i : ι) : LipschitzOnWith (lip i) (chart i) (domain i) := by
    apply (TwoDim.lipschitzOnWith_bandLift hlipCurve hC (C := C) (B := B) ?_).mono
      (hdomainSub i)
    intro u hu j
    apply hbound
    rw [← hΓeimage]
    exact ⟨OneDim.oneReal (u 0), hu.1, rfl⟩
  refine ⟨E.card, domain, index, lip, chart, hcell, hindex, hdomainBdd,
    hbandLip, fun _ => hbDef, ?_⟩
  have hmain : TwoDim.curveBand Q =
      TwoDim.bandLift Γe '' TwoDim.bandLiftDomain B := by
    rw [TwoDim.bandLift_image, hΓeimage]
  rw [hmain]
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hub : OneDim.oneReal (u 0) ∈ ⋃₀ (E : Set (Set (Space 1))) := by
      rw [← hBE]
      exact hu.1
    obtain ⟨Y, hYE, huY⟩ := hub
    let j : ι := E.equivFin ⟨Y, hYE⟩
    apply mem_iUnion.mpr
    refine ⟨j, u, ?_, rfl⟩
    change OneDim.oneReal (u 0) ∈ X j ∧ u 1 ∈ Ioo (0 : ℝ) 1
    refine ⟨?_, hu.2⟩
    change OneDim.oneReal (u 0) ∈ (E.equivFin.symm j : Set (Space 1))
    simpa only [j, Equiv.symm_apply_apply] using huY
  · intro hp
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp hp
    exact ⟨u, hdomainSub i hu, rfl⟩

/-- Finite breakpoint induction for definable planar-cell charts of vertical bands. -/
theorem finiteDefinableCellLipschitzParametrizationTwo_curveBand_of_breakpoints
    (S : OMinStructure) {m : ℕ} {γ : ℝ → Space (m + 2)} {F : Finset ℝ} {a b R : ℝ}
    (hab : a < b) (hR : 0 ≤ R)
    (hγR : ∀ t ∈ Ioo a b, ∀ i, |γ t i| ≤ R)
    (hF : ∀ z ∈ F, a < z ∧ z < b)
    (hpieces : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
      FiniteDefinableCellLipschitzParametrizationTwo S (TwoDim.curveBand (γ '' Ioo x y))) :
    FiniteDefinableCellLipschitzParametrizationTwo S (TwoDim.curveBand (γ '' Ioo a b)) := by
  classical
  induction F using Finset.strongInduction generalizing a b with
  | H F ih =>
      by_cases h0 : F.Nonempty
      · obtain ⟨z, hzF⟩ := h0
        have hzab := hF z hzF
        let FL : Finset ℝ := F.filter (fun w => w < z)
        let FR : Finset ℝ := F.filter (fun w => z < w)
        have hFLss : FL ⊂ F := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨fun w hw => (Finset.mem_filter.1 hw).1, ?_⟩
          intro heq
          have hz : z ∈ FL := heq.symm ▸ hzF
          exact (lt_irrefl z) (Finset.mem_filter.1 hz).2
        have hFRss : FR ⊂ F := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨fun w hw => (Finset.mem_filter.1 hw).1, ?_⟩
          intro heq
          have hz : z ∈ FR := heq.symm ▸ hzF
          exact (lt_irrefl z) (Finset.mem_filter.1 hz).2
        have hFLab : ∀ w ∈ FL, a < w ∧ w < z := by
          intro w hw
          exact ⟨(hF w (Finset.mem_filter.1 hw).1).1, (Finset.mem_filter.1 hw).2⟩
        have hFRab : ∀ w ∈ FR, z < w ∧ w < b := by
          intro w hw
          exact ⟨(Finset.mem_filter.1 hw).2, (hF w (Finset.mem_filter.1 hw).1).2⟩
        have hpL : ∀ x y : ℝ, a ≤ x → x < y → y ≤ z →
            (∀ w ∈ FL, ¬ (x < w ∧ w < y)) →
            FiniteDefinableCellLipschitzParametrizationTwo S
              (TwoDim.curveBand (γ '' Ioo x y)) := by
          intro x y hax hxy hyz havoid
          apply hpieces x y hax hxy (hyz.trans hzab.2.le)
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hwy.2.trans_le hyz⟩) hwy
        have hpR : ∀ x y : ℝ, z ≤ x → x < y → y ≤ b →
            (∀ w ∈ FR, ¬ (x < w ∧ w < y)) →
            FiniteDefinableCellLipschitzParametrizationTwo S
              (TwoDim.curveBand (γ '' Ioo x y)) := by
          intro x y hzx hxy hyb havoid
          apply hpieces x y (hzab.1.le.trans hzx) hxy hyb
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hzx.trans_lt hwy.1⟩) hwy
        have hγL : ∀ t ∈ Ioo a z, ∀ i, |γ t i| ≤ R := by
          intro t ht i
          exact hγR t ⟨ht.1, ht.2.trans hzab.2⟩ i
        have hγR' : ∀ t ∈ Ioo z b, ∀ i, |γ t i| ≤ R := by
          intro t ht i
          exact hγR t ⟨hzab.1.trans ht.1, ht.2⟩ i
        have hL := ih FL hFLss hzab.1 hγL hFLab hpL
        have hR' := ih FR hFRss hzab.2 hγR' hFRab hpR
        have hpoint : FiniteDefinableCellLipschitzParametrizationTwo S
            (TwoDim.curveBand (γ '' ({z} : Set ℝ))) := by
          rw [Set.image_singleton]
          apply finiteDefinableCellLipschitzParametrizationTwo_curveBand_of_chart S
            (B := {OneDim.oneReal z}) (K := 0) (C := R) (Γ := fun _ => γ z)
          · exact dmapOn_const S (definable_singleton S (OneDim.oneReal z)) (γ z)
          · exact Bornology.isBounded_singleton
          · exact (LipschitzWith.const (γ z)).lipschitzOnWith
          · simp
          · exact hR
          · intro q hq i
            rw [Set.mem_singleton_iff] at hq
            subst q
            exact hγR z hzab i
        have hset : TwoDim.curveBand (γ '' Ioo a b) =
            (TwoDim.curveBand (γ '' Ioo a z) ∪ TwoDim.curveBand (γ '' ({z} : Set ℝ))) ∪
              TwoDim.curveBand (γ '' Ioo z b) := by
          rw [show γ '' Ioo a b = (γ '' Ioo a z ∪ γ '' ({z} : Set ℝ)) ∪ γ '' Ioo z b by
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
              · refine ⟨t, ?_, rfl⟩
                rw [Set.mem_singleton_iff.mp ht]
                exact hzab
              · exact ⟨t, ⟨hzab.1.trans hzt, htb⟩, rfl⟩]
          ext p
          constructor
          · rintro ⟨q, (hq | hq) | hq, s, hs, rfl⟩
            · exact Or.inl (Or.inl ⟨q, hq, s, hs, rfl⟩)
            · exact Or.inl (Or.inr ⟨q, hq, s, hs, rfl⟩)
            · exact Or.inr ⟨q, hq, s, hs, rfl⟩
          · rintro ((⟨q, hq, s, hs, rfl⟩ | ⟨q, hq, s, hs, rfl⟩) |
              ⟨q, hq, s, hs, rfl⟩)
            · exact ⟨q, Or.inl (Or.inl hq), s, hs, rfl⟩
            · exact ⟨q, Or.inl (Or.inr hq), s, hs, rfl⟩
            · exact ⟨q, Or.inr hq, s, hs, rfl⟩
        rw [hset]
        exact (hL.union hpoint).union hR'
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hpieces
        exact hpieces a b le_rfl hab le_rfl (by simp)

/-- Definable planar-cell charts for the vertical band of a bounded definable
augmented curve over an interval. -/
theorem finiteDefinableCellLipschitzParametrizationTwo_curveBand_of_definable_coordinates
    (S : OMinStructure) {m : ℕ} {γ : ℝ → Space (m + 2)}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hγC : ∀ t ∈ Ioo a b, ∀ i, |γ t i| ≤ C) :
    FiniteDefinableCellLipschitzParametrizationTwo S
      (TwoDim.curveBand (γ '' Ioo a b)) := by
  classical
  choose F hF hregular using fun i => exists_breakpoints S (hγdef i) hab
  let G : Finset ℝ := Finset.univ.biUnion F
  have hG : ∀ z ∈ G, a < z ∧ z < b := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
    exact hF i z hzi
  apply finiteDefinableCellLipschitzParametrizationTwo_curveBand_of_breakpoints S
    (F := G) (a := a) (b := b) (R := C) hab hC hγC hG
  intro x y hax hxy hyb havoid
  have hbound : ∀ t ∈ Ioo x y, ∀ i, |γ t i| ≤ C := by
    intro t ht i
    exact hγC t ⟨hax.trans_lt ht.1, ht.2.trans_le hyb⟩ i
  have hreg (i : Fin (m + 2)) :=
    (hregular i x y hax hxy hyb (fun z hz => by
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
  have hΓ := dmapOn_curveParam_signedSpeed S hγdef hmono
  have hRange : (fun (u : Space 1) (_ : Fin 1) =>
      u 0 + ∑ i, σ i * γ (u 0) i) '' {u : Space 1 | u 0 ∈ Ioo x y} =
      OneDim.oneReal '' OneDim.signedSpeed σ γ '' Ioo x y := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨OneDim.signedSpeed σ γ (v 0), ⟨v 0, hv, rfl⟩, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨OneDim.oneReal t, ht, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      rfl
  dsimp only at hΓ
  rw [hRange] at hΓ
  apply finiteDefinableCellLipschitzParametrizationTwo_curveBand_of_chart S hΓ
  · exact OneDim.isBounded_signedSpeed_domain hC hσ hbound
  · exact OneDim.lipschitzOnWith_curveParam hσ hmono
  · exact OneDim.curveParam_image hmono
  · exact hC
  · rintro q ⟨t, ht, rfl⟩ i
    exact hbound t ht i

/-- Boundedness supplies the uniform coordinate bound for the augmented curve. -/
theorem finiteDefinableCellLipschitzParametrizationTwo_curveBand_bounded
    (S : OMinStructure) {m : ℕ} {γ : ℝ → Space (m + 2)}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    FiniteDefinableCellLipschitzParametrizationTwo S
      (TwoDim.curveBand (γ '' Ioo a b)) := by
  obtain ⟨C, hC, hγC⟩ := OneDim.exists_abs_bound_of_curve_isBounded hbdd
  exact finiteDefinableCellLipschitzParametrizationTwo_curveBand_of_definable_coordinates
    S hγdef hab hC hγC


/-- Enhanced finite charts for a real-endpoint band over a one-cell. -/
theorem finiteDefinableCellLipschitzParametrizationTwo_realBand_of_base_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {f g : Space m → ℝ}
    (hfd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = f (init p)})
    (hgd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = g (init p)})
    (hfg : ∀ x ∈ X, f x < g x)
    (hbdd : Bornology.IsBounded (TwoDim.realBand X f g)) :
    FiniteDefinableCellLipschitzParametrizationTwo S (TwoDim.realBand X f g) := by
  obtain ⟨γ, hγ, hγdef⟩ := TwoDim.exists_augmentedCurve_of_base_index_one S hX hfd hgd
  have hbγ : Bornology.IsBounded (γ '' Ioo (-1 : ℝ) 1) :=
    TwoDim.isBounded_augmentedCurve_of_realBand hγ hfg hbdd
  rw [← TwoDim.curveBand_eq_realBand hγ hfg]
  exact finiteDefinableCellLipschitzParametrizationTwo_curveBand_bounded S hγdef
    (by norm_num : (-1 : ℝ) < 1) hbγ

/-- Enhanced finite charts for an EReal-endpoint band over a one-cell. -/
theorem finiteDefinableCellLipschitzParametrizationTwo_erealBand_of_base_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {F G : Space m → EReal}
    (hFd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ F (init p) = (lastCoord p : EReal)})
    (hGd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ G (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, F x < G x)
    (hbdd : Bornology.IsBounded (TwoDim.erealBand X F G)) :
    FiniteDefinableCellLipschitzParametrizationTwo S (TwoDim.erealBand X F G) := by
  let f : Space m → ℝ := fun x => (F x).toReal
  let g : Space m → ℝ := fun x => (G x).toReal
  have hfinite := TwoDim.finite_endpoints_of_bounded_erealBand hfg hbdd
  have hset : TwoDim.erealBand X F G = TwoDim.realBand X f g := by
    ext p
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite (init p) hx
      have hf : (f (init p) : EReal) = F (init p) := EReal.coe_toReal hFt hFb
      have hg : (g (init p) : EReal) = G (init p) := EReal.coe_toReal hGt hGb
      rw [← hf] at hlo
      rw [← hg] at hhi
      exact ⟨hx, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · rintro ⟨hx, hlo, hhi⟩
      obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite (init p) hx
      have hf : (f (init p) : EReal) = F (init p) := EReal.coe_toReal hFt hFb
      have hg : (g (init p) : EReal) = G (init p) := EReal.coe_toReal hGt hGb
      refine ⟨hx, ?_, ?_⟩
      · rw [← hf]
        exact_mod_cast hlo
      · rw [← hg]
        exact_mod_cast hhi
  have hfd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = f (init p)} := by
    rw [show {p : Space (m + 1) | init p ∈ X ∧ lastCoord p = f (init p)} =
      {p : Space (m + 1) | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)} by
      ext p
      constructor
      · rintro ⟨hx, hval⟩
        obtain ⟨hFt, hFb, -⟩ := hfinite (init p) hx
        have hc := congrArg (fun r : ℝ => (r : EReal)) hval
        rw [show (f (init p) : EReal) = F (init p) from EReal.coe_toReal hFt hFb] at hc
        exact ⟨hx, hc.symm⟩
      · rintro ⟨hx, hval⟩
        obtain ⟨hFt, hFb, -⟩ := hfinite (init p) hx
        refine ⟨hx, ?_⟩
        have hc : (lastCoord p : EReal) = (f (init p) : EReal) := by
          rw [EReal.coe_toReal hFt hFb, hval]
        exact_mod_cast hc]
    exact hFd
  have hgd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = g (init p)} := by
    rw [show {p : Space (m + 1) | init p ∈ X ∧ lastCoord p = g (init p)} =
      {p : Space (m + 1) | init p ∈ X ∧ G (init p) = (lastCoord p : EReal)} by
      ext p
      constructor
      · rintro ⟨hx, hval⟩
        obtain ⟨-, -, hGt, hGb⟩ := hfinite (init p) hx
        have hc := congrArg (fun r : ℝ => (r : EReal)) hval
        rw [show (g (init p) : EReal) = G (init p) from EReal.coe_toReal hGt hGb] at hc
        exact ⟨hx, hc.symm⟩
      · rintro ⟨hx, hval⟩
        obtain ⟨-, -, hGt, hGb⟩ := hfinite (init p) hx
        refine ⟨hx, ?_⟩
        have hc : (lastCoord p : EReal) = (g (init p) : EReal) := by
          rw [EReal.coe_toReal hGt hGb, hval]
        exact_mod_cast hc]
    exact hGd
  have hfg' : ∀ x ∈ X, f x < g x := by
    intro x hx
    obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite x hx
    have hf : (f x : EReal) = F x := EReal.coe_toReal hFt hFb
    have hg : (g x : EReal) = G x := EReal.coe_toReal hGt hGb
    have hlt := hfg x hx
    rw [← hf, ← hg] at hlt
    exact_mod_cast hlt
  rw [hset] at hbdd ⊢
  exact finiteDefinableCellLipschitzParametrizationTwo_realBand_of_base_one
    S hX hfd hgd hfg' hbdd

variable {S : OMinStructure}

/-- H²-finiteness of an arbitrary bounded continuous definable scalar graph over
an EReal-endpoint band whose base has index one. -/
theorem H_graph_over_erealBand_of_base_one_ne_top
    {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {F G : Space m → EReal}
    (hFc : ContinuousOn F X) (hGc : ContinuousOn G X)
    (hFd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ F (init p) = (lastCoord p : EReal)})
    (hGd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ G (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, F x < G x)
    {Hout : Space (m + 1) → ℝ}
    (houtc : ContinuousOn Hout (TwoDim.erealBand X F G))
    (houtdef : S.Definable (m + 2) {q : Space (m + 2) |
      init q ∈ TwoDim.erealBand X F G ∧ lastCoord q = Hout (init q)})
    (hbdd : Bornology.IsBounded {q : Space (m + 2) |
      init q ∈ TwoDim.erealBand X F G ∧ lastCoord q = Hout (init q)}) :
    H (m + 2) 2 {q : Space (m + 2) |
      init q ∈ TwoDim.erealBand X F G ∧ lastCoord q = Hout (init q)} ≠ ⊤ := by
  have hbandbdd : Bornology.IsBounded (TwoDim.erealBand X F G) := by
    exact PlanarGraphAssembly.isBounded_base_of_isBounded_graphOver
      (B := TwoDim.erealBand X F G) (f := Hout) hbdd
  have hparam := finiteDefinableCellLipschitzParametrizationTwo_erealBand_of_base_one
    S hX hFd hGd hfg hbandbdd
  have hband : IsCell S (m + 1) (TwoDim.erealBand X F G) 2 :=
    IsCell.ivl hX hFc hGc hFd hGd hfg
  exact H_graph_cell_two_ne_top_of_finiteDefinableCellLipschitzParametrization
    S hband houtc houtdef hbdd hparam

/-- Full exact-dimensional rectifiability of the same graph-over-band shape. -/
theorem isHJRctifiable_graph_over_erealBand_of_base_one
    {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {F G : Space m → EReal}
    (hFc : ContinuousOn F X) (hGc : ContinuousOn G X)
    (hFd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ F (init p) = (lastCoord p : EReal)})
    (hGd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ G (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, F x < G x)
    {Hout : Space (m + 1) → ℝ}
    (houtc : ContinuousOn Hout (TwoDim.erealBand X F G))
    (houtdef : S.Definable (m + 2) {q : Space (m + 2) |
      init q ∈ TwoDim.erealBand X F G ∧ lastCoord q = Hout (init q)})
    (hbdd : Bornology.IsBounded {q : Space (m + 2) |
      init q ∈ TwoDim.erealBand X F G ∧ lastCoord q = Hout (init q)}) :
    IsHJRctifiable {q : Space (m + 2) |
      init q ∈ TwoDim.erealBand X F G ∧ lastCoord q = Hout (init q)} 2 := by
  have hbandbdd : Bornology.IsBounded (TwoDim.erealBand X F G) := by
    exact PlanarGraphAssembly.isBounded_base_of_isBounded_graphOver
      (B := TwoDim.erealBand X F G) (f := Hout) hbdd
  have hparam := finiteDefinableCellLipschitzParametrizationTwo_erealBand_of_base_one
    S hX hFd hGd hfg hbandbdd
  have hband : IsCell S (m + 1) (TwoDim.erealBand X F G) 2 :=
    IsCell.ivl hX hFc hGc hFd hGd hfg
  apply isHJRctifiable_cell_two_of_measure_finite S (IsCell.graph hband houtc houtdef)
  exact H_graph_cell_two_ne_top_of_finiteDefinableCellLipschitzParametrization
    S hband houtc houtdef hbdd hparam

#print axioms CountingOMinimal.GraphTower.finiteDefinableCellLipschitzParametrizationTwo_erealBand_of_base_one
#print axioms CountingOMinimal.GraphTower.H_graph_over_erealBand_of_base_one_ne_top
#print axioms CountingOMinimal.GraphTower.isHJRctifiable_graph_over_erealBand_of_base_one


end
end GraphTower
end CountingOMinimal
