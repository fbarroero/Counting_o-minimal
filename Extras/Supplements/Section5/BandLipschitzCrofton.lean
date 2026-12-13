/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Extras.Supplements.Section5.BandGraphCover
import CountingOMinimal.Section5.GraphChartCrofton
import CountingOMinimal.Section5.CodimOneCrofton

/-!
# §5: the codimension-one band case, quantitatively

A band between two arbitrary real endpoints `f < g` over a Lipschitz graph, after a coordinate
permutation that selects the band's own coordinate, is a Lipschitz image of a parameter set of
dimension `d + 1` — so the `j = d + 1` inequality of Lemma 5.8 holds with an explicit constant.

* `H_image_le_coordMap_lipschitz`, `H_real_image_le_coordinate_sum_lipschitz` — Lipschitz images
  through a coordinate selection, with constants;
* `H_real_image_le_sum_const_lipschitz` — the quantitative image bound used for the band
  parametrization;
* `bandSelection`, `bandGraphParam`, `lipschitzOnWith_bandGraphParam`, `bandParameterSet`,
  `bandGraphParam_image`, `isBounded_bandParameterSet` — the parametrization of a band over a
  Lipschitz graph and its Lipschitz constant `1 + K`;
* **`H_real_realBand_permutedGraph_le_sum`** — the band estimate:
  `(H (n+1) (d+1)).real (band) ≤ ∑_{|I| = d+1} permutedGraphBandConst d n K · volume.real (π_I(band))`,
  with arbitrary endpoints `f`, `g` and the explicit constant;
* `UniformLipschitzSelectionChartCover`, `lemma_5_8_of_uniformLipschitzSelectionChartCover`, and
  `UniformPermutedGraphBandCover`, `lemma_5_8_of_uniformPermutedGraphBandCover` — Lemma 5.8 from a
  uniform cover by such charts / bands, with one constant for all parameters.

Not proved: the uniform covers, i.e. the definable decomposition that produces them (it needs the
one-sign/monotone refinement of the base curve).
-/

namespace CountingOMinimal.BandCrofton

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A Lipschitz image with a coordinate right inverse is controlled by the
corresponding coordinate projection. No measurability or convexity of the base is used. -/
theorem H_image_le_coordMap_lipschitz {d n : ℕ} (e : Fin d → Fin n)
    {B : Set (Space d)} {f : Space d → Space n} {K : NNReal}
    (hf : LipschitzOnWith K f B)
    (hproj : ∀ x ∈ B, coordMap e (f x) = x) :
    let C : NNReal := GraphChart.chartAreaConst d n K
    H n d (f '' B) ≤ (C : ℝ≥0∞) ^ (d : ℝ) * volume (coordMap e '' (f '' B)) := by
  have himage : coordMap e '' (f '' B) = B := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hproj x hx]
    · intro hy
      exact ⟨f y, ⟨y, hy, rfl⟩, hproj y hy⟩
  dsimp only
  rw [himage]
  simpa only [GraphChart.chartAreaConst] using
    (H_image_le_of_lipschitzOnWith (d := d) (n := n) (B := B) (f := f) (K := K) hf)

/-- Real-valued form of the Lipschitz coordinate-chart estimate on a bounded base. -/
theorem H_real_image_le_coordMap_lipschitz {d n : ℕ} (e : Fin d → Fin n)
    {B : Set (Space d)} (hB : IsBounded B) {f : Space d → Space n} {K : NNReal}
    (hf : LipschitzOnWith K f B)
    (hproj : ∀ x ∈ B, coordMap e (f x) = x) :
    let C : ℝ≥0∞ := (GraphChart.chartAreaConst d n K : ℝ≥0∞) ^ (d : ℝ)
    (H n d).real (f '' B) ≤ C.toReal * volume.real (coordMap e '' (f '' B)) := by
  have hle := H_image_le_coordMap_lipschitz e hf hproj
  have himage : coordMap e '' (f '' B) = B := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hproj x hx]
    · intro hy
      exact ⟨f y, ⟨y, hy, rfl⟩, hproj y hy⟩
  rw [himage] at hle ⊢
  let C : ℝ≥0∞ := (GraphChart.chartAreaConst d n K : ℝ≥0∞) ^ (d : ℝ)
  have hCtop : C ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)
  have hBtop : volume B ≠ ⊤ := hB.measure_lt_top.ne
  change (H n d (f '' B)).toReal ≤ C.toReal * (volume B).toReal
  calc
    (H n d (f '' B)).toReal ≤ (C * volume B).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hCtop hBtop) hle
    _ = C.toReal * (volume B).toReal := ENNReal.toReal_mul

/-- One Lipschitz coordinate chart, in the exact finite-coordinate-sum shape of Lemma 5.8. -/
theorem H_real_image_le_coordinate_sum_lipschitz {d n : ℕ} (e : Fin d → Fin n)
    (he : Injective e) {B : Set (Space d)} (hB : IsBounded B)
    {f : Space d → Space n} {K : NNReal} (hf : LipschitzOnWith K f B)
    (hproj : ∀ x ∈ B, coordMap e (f x) = x) :
    ∃ E : Finset (Fin n) → ℝ, (H n d).real (f '' B) ≤
      ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
        E I * volume.real (I.restrict '' (f '' B)) := by
  let I : Finset (Fin n) := Finset.univ.image e
  have hIcard : I.card = d := by
    simp [I, Finset.card_image_of_injective, he]
  let C : ℝ≥0∞ := (GraphChart.chartAreaConst d n K : ℝ≥0∞) ^ (d : ℝ)
  refine ⟨fun J => if J = I then C.toReal else 0, ?_⟩
  have hImem : I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)) := by
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩
  have hvol : volume (I.restrict '' (f '' B)) = volume (coordMap e '' (f '' B)) := by
    exact CodimOne.volume_selection_restrict_image e he (f '' B)
  rw [Finset.sum_eq_single I]
  · simp only [if_pos]
    simp only [Measure.real_def, hvol]
    exact H_real_image_le_coordMap_lipschitz e hB hf hproj
  · intro J _ hJI
    simp [hJI]
  · intro hnot
    exact (hnot hImem).elim

end
end CountingOMinimal.BandCrofton

#print axioms CountingOMinimal.BandCrofton.H_image_le_coordMap_lipschitz
#print axioms CountingOMinimal.BandCrofton.H_real_image_le_coordMap_lipschitz
#print axioms CountingOMinimal.BandCrofton.H_real_image_le_coordinate_sum_lipschitz

namespace CountingOMinimal.BandCrofton

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A uniform finite cover by Lipschitz coordinate charts. The same chart count
and Lipschitz constant serve every fibre; bases may be arbitrary bounded sets. -/
def UniformLipschitzSelectionChartCover {m n : ℕ} (Z : Set (Space (m + n))) (j : ℕ) : Prop :=
  ∃ (N : ℕ) (K : NNReal), ∀ T : Space m,
    ∃ (e : Fin N → Fin j → Fin n) (B : Fin N → Set (Space j))
      (F : ∀ q, Space j → Space n),
      (∀ q, Injective (e q)) ∧
      (∀ q, IsBounded (B q)) ∧
      (∀ q, LipschitzOnWith K (F q) (B q)) ∧
      (∀ q, ∀ x ∈ B q, coordMap (e q) (F q x) = x) ∧
      fiber Z T = ⋃ q, F q '' B q

/-- Lemma 5.8 from a uniform Lipschitz coordinate-chart cover. This is the
band-compatible version of `GraphChart.lemma_5_8_of_uniformGraphChartCover`. -/
theorem lemma_5_8_of_uniformLipschitzSelectionChartCover {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ))
    (hcover : UniformLipschitzSelectionChartCover Z j) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  classical
  obtain ⟨N, K, hcover⟩ := hcover
  let w : ℝ≥0∞ := (GraphChart.chartAreaConst j n K : ℝ≥0∞) ^ (j : ℝ)
  refine ⟨fun _ => (N : ℝ) * w.toReal, fun T => ?_⟩
  obtain ⟨e, B, F, he, hBbdd, hF, hproj, hA⟩ := hcover T
  let I : Fin N → Finset (Fin n) := fun q => Finset.univ.image (e q)
  let G : Fin N → Set (Space n) := fun q => F q '' B q
  let P : Finset (Fin n) → ℝ≥0∞ := fun J => volume (J.restrict '' fiber Z T)
  have hIcard (q : Fin N) : (I q).card = j := by
    simp [I, Finset.card_image_of_injective, he q]
  have hGsub (q : Fin N) : G q ⊆ fiber Z T := by
    intro x hx
    rw [hA]
    exact mem_iUnion.mpr ⟨q, hx⟩
  have hwtop : w ≠ ⊤ := by
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)
  have hPtop (J : Finset (Fin n)) : P J ≠ ⊤ :=
    (volume_restrict_image_lt_top (hbdd T) J).ne
  have hchart (q : Fin N) : H n j (G q) ≤ w * P (I q) := by
    have h := H_image_le_coordMap_lipschitz (e q) (hF q) (hproj q)
    have hvol : volume ((I q).restrict '' G q) = volume (coordMap (e q) '' G q) := by
      exact CodimOne.volume_selection_restrict_image (e q) (he q) (G q)
    have hmono : volume ((I q).restrict '' G q) ≤ P (I q) := by
      exact measure_mono (image_mono (hGsub q))
    calc
      H n j (G q) ≤ w * volume ((I q).restrict '' G q) := by
        rw [hvol]
        exact h
      _ ≤ w * P (I q) := mul_le_mul_right hmono w
  have hfull (q : Fin N) : H n j (G q) ≤
      ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), w * P J := by
    apply (hchart q).trans
    have hI : I q ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard q⟩
    exact Finset.single_le_sum (fun J _ => (show (0 : ℝ≥0∞) ≤ w * P J from zero_le)) hI
  have hsum : H n j (fiber Z T) ≤ (N : ℝ≥0∞) *
      ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), w * P J := by
    calc
      H n j (fiber Z T) ≤ ∑' q : Fin N, H n j (G q) := by
        rw [hA]
        exact measure_iUnion_le _
      _ = ∑ q : Fin N, H n j (G q) := by rw [tsum_fintype]
      _ ≤ ∑ _q : Fin N, (∑ J ∈ Finset.powersetCard j
          (Finset.univ : Finset (Fin n)), w * P J) :=
        Finset.sum_le_sum fun q _ => hfull q
      _ = (N : ℝ≥0∞) * ∑ J ∈ Finset.powersetCard j
          (Finset.univ : Finset (Fin n)), w * P J := by simp
  have htop : (N : ℝ≥0∞) * (∑ J ∈ Finset.powersetCard j
      (Finset.univ : Finset (Fin n)), w * P J) ≠ ⊤ := by
    apply ENNReal.mul_ne_top (by simp)
    exact ENNReal.sum_ne_top.mpr fun J _ => ENNReal.mul_ne_top hwtop (hPtop J)
  rw [Measure.real_def]
  calc
    (H n j (fiber Z T)).toReal ≤ ((N : ℝ≥0∞) *
        ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), w * P J).toReal :=
      ENNReal.toReal_mono htop hsum
    _ = (N : ℝ) * (∑ J ∈ Finset.powersetCard j
        (Finset.univ : Finset (Fin n)), w * P J).toReal := by
      rw [ENNReal.toReal_mul]
      simp
    _ = (N : ℝ) * ∑ J ∈ Finset.powersetCard j
        (Finset.univ : Finset (Fin n)), (w * P J).toReal := by
      rw [ENNReal.toReal_sum]
      exact fun J _ => ENNReal.mul_ne_top hwtop (hPtop J)
    _ = ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ((N : ℝ) * w.toReal) * volume.real (J.restrict '' fiber Z T) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      rw [ENNReal.toReal_mul]
      dsimp [P]
      rw [Measure.real_def, mul_assoc]

end
end CountingOMinimal.BandCrofton

#print axioms CountingOMinimal.BandCrofton.lemma_5_8_of_uniformLipschitzSelectionChartCover

namespace CountingOMinimal.BandCrofton

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Retain the `d` graph-base coordinates and the new vertical coordinate. -/
def bandSelection {d k : ℕ} (i : Fin (d + 1)) : Fin ((d + k) + 1) :=
  Fin.lastCases (Fin.last (d + k)) (fun a => Fin.castAdd 1 (Fin.castAdd k a)) i

@[simp] lemma bandSelection_last {d k : ℕ} :
    bandSelection (d := d) (k := k) (Fin.last d) = Fin.last (d + k) := by
  simp [bandSelection]

@[simp] lemma bandSelection_castSucc {d k : ℕ} (a : Fin d) :
    bandSelection (d := d) (k := k) (Fin.castSucc a) =
      Fin.castAdd 1 (Fin.castAdd k a) := by
  simp [bandSelection]

lemma bandSelection_injective {d k : ℕ} : Injective (@bandSelection d k) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
          have hv := congrArg Fin.val hab
          simp only [bandSelection_last, bandSelection_castSucc, Fin.val_last,
            Fin.coe_castAdd] at hv
          omega
  | cast a =>
      induction b using Fin.lastCases with
      | last =>
          have hv := congrArg Fin.val hab
          simp only [bandSelection_last, bandSelection_castSucc, Fin.val_last,
            Fin.coe_castAdd] at hv
          omega
      | cast b =>
          simp only [bandSelection_castSucc] at hab
          have hab' : Fin.castAdd k a = Fin.castAdd k b :=
            Fin.castAdd_injective (d + k) 1 hab
          have : a = b := Fin.castAdd_injective d k hab'
          subst b
          rfl

/-- The direct parametrisation of a band over a standard Lipschitz graph. -/
def bandGraphParam {d k : ℕ} (q : Space d → Space k) (u : Space (d + 1)) :
    Space ((d + k) + 1) :=
  MCellBand.graphBandIsometry (IsometryEquiv.refl (Space (d + k)))
    (pair u (q (init u)))

@[simp] lemma bandGraphParam_apply {d k : ℕ} (q : Space d → Space k)
    (u : Space (d + 1)) :
    bandGraphParam q u = snocPt (pair (init u) (q (init u))) (lastCoord u) := by
  rw [bandGraphParam, MCellBand.graphBandIsometry_apply]
  rfl

/-- The selected coordinates of the band parametrisation are exactly its parameters. -/
@[simp] lemma coordMap_bandSelection_bandGraphParam {d k : ℕ}
    (q : Space d → Space k) (u : Space (d + 1)) :
    coordMap bandSelection (bandGraphParam q u) = u := by
  funext i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [coordMap, lastCoord]
  · simp [coordMap, pair, fst, init]

lemma lipschitzWith_coordMap {d n : ℕ} (e : Fin d → Fin n) :
    LipschitzWith 1 (coordMap e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist x y (e i)

lemma lipschitzOnWith_bandGraphParam {d k : ℕ} {q : Space d → Space k}
    {B : Set (Space d)} {D : Set (Space (d + 1))} {K : NNReal}
    (hq : LipschitzOnWith K q B) (hmaps : MapsTo (@init d) D B) :
    LipschitzOnWith (1 * (1 + K)) (bandGraphParam q) D := by
  have hQ : LipschitzOnWith K (fun u : Space (d + 1) => q (init u)) D := by
    simpa only [Function.comp_def, mul_one] using
      hq.comp lipschitzWith_init.lipschitzOnWith hmaps
  have hgraph : LipschitzOnWith (1 + K) (graphMap (fun u : Space (d + 1) => q (init u))) D :=
    lipschitzOnWith_graphMap hQ
  exact (MCellBand.graphBandIsometry (IsometryEquiv.refl (Space (d + k)))).isometry.lipschitzWith
    |>.comp_lipschitzOnWith hgraph

/-- The parameter set for a band over the graph of `q` over `B`. -/
def bandParameterSet {d k : ℕ} (q : Space d → Space k) (B : Set (Space d))
    (f g : Space (d + k) → ℝ) : Set (Space (d + 1)) :=
  {u | init u ∈ B ∧
    f (pair (init u) (q (init u))) < lastCoord u ∧
    lastCoord u < g (pair (init u) (q (init u)))}

lemma bandGraphParam_image {d k : ℕ} (q : Space d → Space k) (B : Set (Space d))
    (f g : Space (d + k) → ℝ) :
    bandGraphParam q '' bandParameterSet q B f g =
      TwoDim.realBand (graphOf q ∩ {p | fst p ∈ B}) f g := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [bandGraphParam_apply]
    simpa [TwoDim.realBand, bandParameterSet, graphOf] using hu
  · intro hp
    have hpgraph : q (fst (init p)) = snd (init p) := hp.1.1
    have hpB : fst (init p) ∈ B := hp.1.2
    let u : Space (d + 1) := snocPt (fst (init p)) (lastCoord p)
    have hpair : pair (init u) (q (init u)) = init p := by
      simp only [u, init_snocPt]
      rw [hpgraph]
      exact pair_fst_snd' (init p)
    refine ⟨u, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simpa [u] using hpB
      · change f (pair (init u) (q (init u))) < lastCoord u
        rw [hpair]
        simpa [u] using hp.2.1
      · change lastCoord u < g (pair (init u) (q (init u)))
        rw [hpair]
        simpa [u] using hp.2.2
    · rw [bandGraphParam_apply, hpair]
      simp only [u, lastCoord_snocPt]
      exact snocPt_init_lastCoord p

lemma isBounded_bandParameterSet {d k : ℕ} (q : Space d → Space k) (B : Set (Space d))
    (f g : Space (d + k) → ℝ)
    (hbdd : IsBounded (TwoDim.realBand (graphOf q ∩ {p | fst p ∈ B}) f g)) :
    IsBounded (bandParameterSet q B f g) := by
  rw [← bandGraphParam_image] at hbdd
  have hbounded := (lipschitzWith_coordMap (@bandSelection d k)).isBounded_image hbdd
  simpa only [Set.image_image, coordMap_bandSelection_bandGraphParam, Set.image_id'] using hbounded

end
end CountingOMinimal.BandCrofton

#print axioms CountingOMinimal.BandCrofton.bandSelection_injective
#print axioms CountingOMinimal.BandCrofton.coordMap_bandSelection_bandGraphParam
#print axioms CountingOMinimal.BandCrofton.lipschitzOnWith_bandGraphParam
#print axioms CountingOMinimal.BandCrofton.bandGraphParam_image
#print axioms CountingOMinimal.BandCrofton.isBounded_bandParameterSet

namespace CountingOMinimal.BandCrofton

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- One constant on every coordinate set also controls a Lipschitz chart. -/
theorem H_real_image_le_sum_const_lipschitz {d n : ℕ} (e : Fin d → Fin n)
    (he : Injective e) {B : Set (Space d)} (hB : IsBounded B)
    {f : Space d → Space n} {K : NNReal} (hf : LipschitzOnWith K f B)
    (hproj : ∀ x ∈ B, coordMap e (f x) = x) :
    let C : ℝ≥0∞ := (GraphChart.chartAreaConst d n K : ℝ≥0∞) ^ (d : ℝ)
    (H n d).real (f '' B) ≤
      ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
        C.toReal * volume.real (I.restrict '' (f '' B)) := by
  let I₀ : Finset (Fin n) := Finset.univ.image e
  have hIcard : I₀.card = d := by
    simp [I₀, Finset.card_image_of_injective, he]
  have hImem : I₀ ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩
  have hvol : volume (I₀.restrict '' (f '' B)) = volume (coordMap e '' (f '' B)) :=
    CodimOne.volume_selection_restrict_image e he (f '' B)
  let C : ℝ≥0∞ := (GraphChart.chartAreaConst d n K : ℝ≥0∞) ^ (d : ℝ)
  calc
    (H n d).real (f '' B) ≤ C.toReal * volume.real (I₀.restrict '' (f '' B)) := by
      simp only [Measure.real_def, hvol]
      exact H_real_image_le_coordMap_lipschitz e hB hf hproj
    _ ≤ ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
        C.toReal * volume.real (I.restrict '' (f '' B)) := by
      exact Finset.single_le_sum
        (fun I _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hImem

/-- Explicit dimension/Lipschitz constant for a band over a standard graph. -/
def standardGraphBandConst (d k : ℕ) (K : NNReal) : ℝ :=
  (((GraphChart.chartAreaConst (d + 1) ((d + k) + 1) (1 * (1 + K)) : ℝ≥0∞) ^
    ((d + 1 : ℕ) : ℝ))).toReal

/-- **Quantitative band case.** A bounded real band over a standard Lipschitz
graph is controlled by its coordinate projections. The endpoints are arbitrary;
no continuity, differentiability, or definability is assumed. -/
theorem H_real_realBand_standardGraph_le_sum {d k : ℕ} {q : Space d → Space k}
    {B : Set (Space d)} {K : NNReal} (hq : LipschitzOnWith K q B)
    (f g : Space (d + k) → ℝ)
    (hbdd : IsBounded (TwoDim.realBand (graphOf q ∩ {p | fst p ∈ B}) f g)) :
    (H ((d + k) + 1) (d + 1)).real
        (TwoDim.realBand (graphOf q ∩ {p | fst p ∈ B}) f g) ≤
      ∑ I ∈ Finset.powersetCard (d + 1) (Finset.univ : Finset (Fin ((d + k) + 1))),
        standardGraphBandConst d k K * volume.real
          (I.restrict '' (TwoDim.realBand (graphOf q ∩ {p | fst p ∈ B}) f g)) := by
  let D := bandParameterSet q B f g
  have hmaps : MapsTo (@init d) D B := fun _ hu => hu.1
  have hD : IsBounded D := isBounded_bandParameterSet q B f g hbdd
  have hF : LipschitzOnWith (1 * (1 + K)) (bandGraphParam q) D :=
    lipschitzOnWith_bandGraphParam hq hmaps
  have hproj : ∀ u ∈ D, coordMap bandSelection (bandGraphParam q u) = u :=
    fun _ _ => coordMap_bandSelection_bandGraphParam q _
  have h := H_real_image_le_sum_const_lipschitz (@bandSelection d k)
    bandSelection_injective hD hF hproj
  rw [bandGraphParam_image] at h
  simpa only [standardGraphBandConst] using h

/-- **Uniform family form of the band case.** The coefficient is independent of
the family parameter and of the band endpoints. This is exactly the conclusion
shape of Lemma 5.8 for families of standard-graph bands with one common base
Lipschitz bound. -/
theorem exists_uniform_coordinate_bound_realBand_standardGraph_family {m d k : ℕ}
    (q : Space m → Space d → Space k) (B : Space m → Set (Space d))
    (f g : ∀ T : Space m, Space (d + k) → ℝ) (K : NNReal)
    (hq : ∀ T, LipschitzOnWith K (q T) (B T))
    (hbdd : ∀ T, IsBounded (TwoDim.realBand (graphOf (q T) ∩ {p | fst p ∈ B T}) (f T) (g T))) :
    ∃ E : Finset (Fin ((d + k) + 1)) → ℝ, ∀ T : Space m,
      (H ((d + k) + 1) (d + 1)).real
          (TwoDim.realBand (graphOf (q T) ∩ {p | fst p ∈ B T}) (f T) (g T)) ≤
        ∑ I ∈ Finset.powersetCard (d + 1) (Finset.univ : Finset (Fin ((d + k) + 1))),
          E I * volume.real (I.restrict ''
            (TwoDim.realBand (graphOf (q T) ∩ {p | fst p ∈ B T}) (f T) (g T))) := by
  refine ⟨fun _ => standardGraphBandConst d k K, fun T => ?_⟩
  exact H_real_realBand_standardGraph_le_sum (hq T) (f T) (g T) (hbdd T)

end
end CountingOMinimal.BandCrofton

#print axioms CountingOMinimal.BandCrofton.H_real_image_le_sum_const_lipschitz
#print axioms CountingOMinimal.BandCrofton.H_real_realBand_standardGraph_le_sum
#print axioms CountingOMinimal.BandCrofton.exists_uniform_coordinate_bound_realBand_standardGraph_family

namespace CountingOMinimal.BandCrofton

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Coordinate selection for a band whose base graph is presented after an
arbitrary coordinate permutation. -/
def permutedBandSelection {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n)
    (i : Fin (d + 1)) : Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun a => Fin.castSucc (σ (Fin.castAdd k a))) i

@[simp] lemma permutedBandSelection_last {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n) :
    permutedBandSelection σ (Fin.last d) = Fin.last n := by
  simp [permutedBandSelection]

@[simp] lemma permutedBandSelection_castSucc {d k n : ℕ}
    (σ : Fin (d + k) ≃ Fin n) (a : Fin d) :
    permutedBandSelection σ (Fin.castSucc a) = Fin.castSucc (σ (Fin.castAdd k a)) := by
  simp [permutedBandSelection]

lemma permutedBandSelection_injective {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n) :
    Injective (permutedBandSelection σ) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
          have hv := congrArg Fin.val hab
          simp only [permutedBandSelection_last, permutedBandSelection_castSucc,
            Fin.val_last, Fin.val_castSucc] at hv
          have hb := (σ (Fin.castAdd k b)).isLt
          omega
  | cast a =>
      induction b using Fin.lastCases with
      | last =>
          have hv := congrArg Fin.val hab
          simp only [permutedBandSelection_last, permutedBandSelection_castSucc,
            Fin.val_last, Fin.val_castSucc] at hv
          have ha := (σ (Fin.castAdd k a)).isLt
          omega
      | cast b =>
          simp only [permutedBandSelection_castSucc, Fin.castSucc_inj] at hab
          replace hab := σ.injective hab
          have : a = b := Fin.castAdd_injective d k hab
          subst b
          rfl

/-- Band parametrisation over a graph presented after a coordinate permutation. -/
def permutedBandGraphParam {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n)
    (q : Space d → Space k) (u : Space (d + 1)) : Space (n + 1) :=
  MCellBand.graphBandIsometry (IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ) (pair u (q (init u)))

@[simp] lemma permutedBandGraphParam_apply {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n)
    (q : Space d → Space k) (u : Space (d + 1)) :
    permutedBandGraphParam σ q u =
      snocPt ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ) (pair (init u) (q (init u)))) (lastCoord u) := by
  rw [permutedBandGraphParam, MCellBand.graphBandIsometry_apply]

@[simp] lemma coordMap_permutedBandSelection {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n)
    (q : Space d → Space k) (u : Space (d + 1)) :
    coordMap (permutedBandSelection σ) (permutedBandGraphParam σ q u) = u := by
  funext i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [coordMap, lastCoord]
  · simp [coordMap, pair, fst, init, IsometryEquiv.piCongrLeft_apply]

lemma lipschitzOnWith_permutedBandGraphParam {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n)
    {q : Space d → Space k} {B : Set (Space d)} {D : Set (Space (d + 1))} {K : NNReal}
    (hq : LipschitzOnWith K q B) (hmaps : MapsTo (@init d) D B) :
    LipschitzOnWith (1 * (1 + K)) (permutedBandGraphParam σ q) D := by
  have hQ : LipschitzOnWith K (fun u : Space (d + 1) => q (init u)) D := by
    simpa only [Function.comp_def, mul_one] using
      hq.comp lipschitzWith_init.lipschitzOnWith hmaps
  have hgraph : LipschitzOnWith (1 + K) (graphMap (fun u : Space (d + 1) => q (init u))) D :=
    lipschitzOnWith_graphMap hQ
  exact (MCellBand.graphBandIsometry (IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ)).isometry.lipschitzWith
    |>.comp_lipschitzOnWith hgraph

/-- Parameters for a band over a permuted standard graph. -/
def permutedBandParameterSet {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n)
    (q : Space d → Space k) (B : Set (Space d)) (f g : Space n → ℝ) : Set (Space (d + 1)) :=
  let E := IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ
  {u | init u ∈ B ∧ f (E (pair (init u) (q (init u)))) < lastCoord u ∧
    lastCoord u < g (E (pair (init u) (q (init u))))}

lemma permutedBandGraphParam_image {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n)
    (q : Space d → Space k) (B : Set (Space d)) (f g : Space n → ℝ) :
    permutedBandGraphParam σ q '' permutedBandParameterSet σ q B f g =
      TwoDim.realBand ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ) ''
        (graphOf q ∩ {p | fst p ∈ B})) f g := by
  let E := IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [permutedBandGraphParam_apply]
    simp only [TwoDim.realBand, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
    refine ⟨⟨pair (init u) (q (init u)), ⟨?_, ?_⟩, rfl⟩, hu.2.1, hu.2.2⟩
    · simp [graphOf]
    · simpa using hu.1
  · intro hp
    obtain ⟨z, hzG, hzE⟩ := hp.1
    let u : Space (d + 1) := snocPt (fst z) (lastCoord p)
    have hpair : E (pair (init u) (q (init u))) = init p := by
      simp only [u, init_snocPt]
      change E (pair (fst z) (q (fst z))) = init p
      rw [hzG.1, pair_fst_snd']
      exact hzE
    refine ⟨u, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simpa [u] using hzG.2
      · change f (E (pair (init u) (q (init u)))) < lastCoord u
        rw [hpair]
        simpa [u] using hp.2.1
      · change lastCoord u < g (E (pair (init u) (q (init u))))
        rw [hpair]
        simpa [u] using hp.2.2
    · rw [permutedBandGraphParam_apply]
      change snocPt (E (pair (init u) (q (init u)))) (lastCoord u) = p
      rw [hpair]
      simp only [u, lastCoord_snocPt]
      exact snocPt_init_lastCoord p

lemma isBounded_permutedBandParameterSet {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n)
    (q : Space d → Space k) (B : Set (Space d)) (f g : Space n → ℝ)
    (hbdd : IsBounded (TwoDim.realBand ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ) ''
      (graphOf q ∩ {p | fst p ∈ B})) f g)) :
    IsBounded (permutedBandParameterSet σ q B f g) := by
  rw [← permutedBandGraphParam_image] at hbdd
  have hbounded := (lipschitzWith_coordMap (permutedBandSelection σ)).isBounded_image hbdd
  simpa only [Set.image_image, coordMap_permutedBandSelection, Set.image_id'] using hbounded

/-- Explicit constant for a band over a coordinate-permuted standard graph. -/
def permutedGraphBandConst (d n : ℕ) (K : NNReal) : ℝ :=
  (((GraphChart.chartAreaConst (d + 1) (n + 1) (1 * (1 + K)) : ℝ≥0∞) ^
    ((d + 1 : ℕ) : ℝ))).toReal

/-- **Band case after an arbitrary coordinate permutation of the base graph.** -/
theorem H_real_realBand_permutedGraph_le_sum {d k n : ℕ} (σ : Fin (d + k) ≃ Fin n)
    {q : Space d → Space k} {B : Set (Space d)} {K : NNReal}
    (hq : LipschitzOnWith K q B) (f g : Space n → ℝ)
    (hbdd : IsBounded (TwoDim.realBand ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ) ''
      (graphOf q ∩ {p | fst p ∈ B})) f g)) :
    (H (n + 1) (d + 1)).real (TwoDim.realBand ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ) ''
      (graphOf q ∩ {p | fst p ∈ B})) f g) ≤
        ∑ I ∈ Finset.powersetCard (d + 1) (Finset.univ : Finset (Fin (n + 1))),
          permutedGraphBandConst d n K * volume.real
            (I.restrict '' TwoDim.realBand ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ) ''
              (graphOf q ∩ {p | fst p ∈ B})) f g) := by
  let D := permutedBandParameterSet σ q B f g
  have hmaps : MapsTo (@init d) D B := fun _ hu => hu.1
  have hD : IsBounded D := isBounded_permutedBandParameterSet σ q B f g hbdd
  have hF : LipschitzOnWith (1 * (1 + K)) (permutedBandGraphParam σ q) D :=
    lipschitzOnWith_permutedBandGraphParam σ hq hmaps
  have hproj : ∀ u ∈ D, coordMap (permutedBandSelection σ) (permutedBandGraphParam σ q u) = u :=
    fun _ _ => coordMap_permutedBandSelection σ q _
  have h := H_real_image_le_sum_const_lipschitz (permutedBandSelection σ)
    (permutedBandSelection_injective σ) hD hF hproj
  rw [permutedBandGraphParam_image] at h
  simpa only [permutedGraphBandConst] using h

/-- Uniform family form for bands over arbitrarily coordinate-permuted standard graphs. -/
theorem exists_uniform_coordinate_bound_realBand_permutedGraph_family {m d k n : ℕ}
    (σ : Fin (d + k) ≃ Fin n) (q : Space m → Space d → Space k)
    (B : Space m → Set (Space d)) (f g : ∀ T : Space m, Space n → ℝ) (K : NNReal)
    (hq : ∀ T, LipschitzOnWith K (q T) (B T))
    (hbdd : ∀ T, IsBounded (TwoDim.realBand ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ) ''
      (graphOf (q T) ∩ {p | fst p ∈ B T})) (f T) (g T))) :
    ∃ E : Finset (Fin (n + 1)) → ℝ, ∀ T : Space m,
      (H (n + 1) (d + 1)).real (TwoDim.realBand ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ) ''
        (graphOf (q T) ∩ {p | fst p ∈ B T})) (f T) (g T)) ≤
          ∑ I ∈ Finset.powersetCard (d + 1) (Finset.univ : Finset (Fin (n + 1))),
            E I * volume.real (I.restrict '' TwoDim.realBand ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) σ) ''
              (graphOf (q T) ∩ {p | fst p ∈ B T})) (f T) (g T)) := by
  refine ⟨fun _ => permutedGraphBandConst d n K, fun T => ?_⟩
  exact H_real_realBand_permutedGraph_le_sum σ (hq T) (f T) (g T) (hbdd T)

end
end CountingOMinimal.BandCrofton

#print axioms CountingOMinimal.BandCrofton.permutedBandSelection_injective
#print axioms CountingOMinimal.BandCrofton.coordMap_permutedBandSelection
#print axioms CountingOMinimal.BandCrofton.permutedBandGraphParam_image
#print axioms CountingOMinimal.BandCrofton.H_real_realBand_permutedGraph_le_sum
#print axioms CountingOMinimal.BandCrofton.exists_uniform_coordinate_bound_realBand_permutedGraph_family

namespace CountingOMinimal.BandCrofton

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A uniform finite cover by bands over coordinate-permuted Lipschitz graphs.
Here the fibres have Hausdorff/index dimension `d+1` in `Space (n+1)`. -/
def UniformPermutedGraphBandCover {m d n : ℕ} (Z : Set (Space (m + (n + 1)))) : Prop :=
  ∃ (N : ℕ) (K : NNReal), ∀ T : Space m,
    ∃ (k : Fin N → ℕ) (σ : ∀ r, Fin (d + k r) ≃ Fin n)
      (q : ∀ r, Space d → Space (k r)) (B : ∀ r, Set (Space d))
      (f g : ∀ r, Space n → ℝ),
      (∀ r, LipschitzOnWith K (q r) (B r)) ∧
      (∀ r, IsBounded (TwoDim.realBand ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) (σ r)) ''
        (graphOf (q r) ∩ {p | fst p ∈ B r})) (f r) (g r))) ∧
      fiber Z T = ⋃ r, TwoDim.realBand ((IsometryEquiv.piCongrLeft (Y := fun _ => ℝ) (σ r)) ''
        (graphOf (q r) ∩ {p | fst p ∈ B r})) (f r) (g r)

/-- **Lemma 5.8 for a uniform finite permuted-graph band cover.** The statement
is verbatim the `(j,n) = (d+1,n+1)` case, and `E` is independent of `T`. -/
theorem lemma_5_8_of_uniformPermutedGraphBandCover {m d n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + (n + 1)))) (hZ : S.IsDefinableFamily Z)
    (hbdd : ∀ T : Space m, IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S (n + 1) (fiber Z T) ≤ ((d + 1 : ℕ) : WithBot ℕ))
    (hcover : UniformPermutedGraphBandCover (d := d) Z) :
    ∃ E : Finset (Fin (n + 1)) → ℝ, ∀ T : Space m,
      (H (n + 1) (d + 1)).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard (d + 1) (Finset.univ : Finset (Fin (n + 1))),
          E I * volume.real (I.restrict '' fiber Z T) := by
  apply lemma_5_8_of_uniformLipschitzSelectionChartCover S Z hZ (d + 1)
    (by omega) hbdd hdim
  obtain ⟨N, K, hcover⟩ := hcover
  refine ⟨N, 1 * (1 + K), fun T => ?_⟩
  obtain ⟨k, σ, q, B, f, g, hq, hband, hcover⟩ := hcover T
  refine ⟨fun r => permutedBandSelection (σ r),
    fun r => permutedBandParameterSet (σ r) (q r) (B r) (f r) (g r),
    fun r => permutedBandGraphParam (σ r) (q r), ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact permutedBandSelection_injective (σ r)
  · intro r
    exact isBounded_permutedBandParameterSet (σ r) (q r) (B r) (f r) (g r) (hband r)
  · intro r
    exact lipschitzOnWith_permutedBandGraphParam (σ r) (hq r) (fun _ hu => hu.1)
  · intro r u _
    exact coordMap_permutedBandSelection (σ r) (q r) u
  · rw [hcover]
    apply iUnion_congr
    intro r
    exact (permutedBandGraphParam_image (σ r) (q r) (B r) (f r) (g r)).symm

end
end CountingOMinimal.BandCrofton

#print axioms CountingOMinimal.BandCrofton.lemma_5_8_of_uniformPermutedGraphBandCover
