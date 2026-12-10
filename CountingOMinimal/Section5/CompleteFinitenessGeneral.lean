/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: **Proposition 5.6, in full and unconditional**

Paper: Barroero–Widmer, IMRN 2014, §5, Proposition 5.6.

`MaximalRank.proposition_5_6_unconditional` states, for every o-minimal structure `S`, every `n`,
every bounded definable `A ⊆ ℝⁿ` of dimension `d`, and every `j` with `d ≤ j ≤ n`:
`IsHJRctifiable A j`.  No hypothesis on `d`, no ambient restriction, no Pila–Wilkie, no
Lipschitz-parameterization assumption.  It is (slightly stronger than) the paper's statement, which
assumes `0 < d`.

The last step is the **rank-drop nullity**, and the argument is worth stating because it is where the
whole campaign converged:

* on the regular region of a `C¹` definable map `G` on a full-index `d`-cell, some `d × d` minor is
  non-zero; finitely many dominant-minor regions, each peeled into *definable injective layers*, are
  bounded-derivative charts, so the image has finite `H^d`
  (`Section5/MaximalRankGeneral.lean`);
* on the complement `Z = B \ regularRegion G B` the derivative is singular everywhere, so for **every**
  coordinate injection `I : Fin d ↪ Fin m` the composed map `π_I ∘ G` is a `C¹` self-map of `Space d`
  with `det (π_I ∘ G)' = 0` on `Z`; same-space Sard makes each `π_I(Z)` volume-null;
* a definable set of dimension `d` would contain a `d`-cell whose projection to *some* coordinate
  `d`-plane has non-empty interior (`interior_coordinateProjection_nonempty`,
  `exists_open_coordinate_projection`, `exists_coordinateSection_of_isCell`) — contradicting the
  nullity of every projection.  Hence `dim (G '' Z) < d` and `H^d (G '' Z) = 0`
  (`dim_lt_of_coordinateProjection_volume_eq_zero`, `H_eq_zero_of_coordinateProjection_volume_eq_zero`).

Together with the landed assembly (`Section5/GeneralDimAssembly.lean`) and the reduction of cells to
this shape, that closes Proposition 5.6.

Provenance: swarm `smxg5ig3i`, member m4; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.MaximalRankGeneral
import CountingOMinimal.Section5.HigherNullity

namespace CountingOMinimal

open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

/-- A cell chart given by a coordinate projection, with a continuous inverse
from an open subset of the corresponding coordinate space. -/
structure CoordinateSection {d n : ℕ} (C : Set (Space n)) where
  idx : Fin d → Fin n
  idx_injective : Function.Injective idx
  base : Set (Space d)
  base_open : IsOpen base
  inverse : Space d → Space n
  inverse_continuous : ContinuousOn inverse base
  coordMem : ∀ x ∈ C, coordMap idx x ∈ base
  inverse_mem : ∀ y ∈ base, inverse y ∈ C
  left_inverse : ∀ x ∈ C, inverse (coordMap idx x) = x
  right_inverse : ∀ y ∈ base, coordMap idx (inverse y) = y

namespace CoordinateSection

variable {d n : ℕ} {C : Set (Space n)}

lemma image_eq (c : CoordinateSection (d := d) C) : coordMap c.idx '' C = c.base := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact c.coordMem x hx
  · intro hy
    exact ⟨c.inverse y, c.inverse_mem y hy, c.right_inverse y hy⟩

lemma injOn (c : CoordinateSection (d := d) C) : Set.InjOn (coordMap c.idx) C := by
  intro x hx y hy hxy
  rw [← c.left_inverse x hx, ← c.left_inverse y hy, hxy]

lemma nonempty_base (c : CoordinateSection (d := d) C) (hC : C.Nonempty) : c.base.Nonempty := by
  rw [← c.image_eq]
  exact hC.image _

lemma interior_projection_nonempty (c : CoordinateSection (d := d) C) (hC : C.Nonempty) :
    (interior (coordMap c.idx '' C)).Nonempty := by
  rw [c.image_eq, c.base_open.interior_eq]
  exact c.nonempty_base hC

end CoordinateSection

/-- Lift a coordinate selection without using the new last coordinate. -/
def liftInit {d n : ℕ} (I : Fin d → Fin n) : Fin d → Fin (n + 1) :=
  fun i => Fin.castAdd 1 (I i)

lemma liftInit_injective {d n : ℕ} {I : Fin d → Fin n} (hI : Function.Injective I) :
    Function.Injective (liftInit I) := by
  intro i j hij
  apply hI
  exact Fin.castAdd_injective n 1 hij

@[simp] lemma coordMap_liftInit {d n : ℕ} (I : Fin d → Fin n) (p : Space (n + 1)) :
    coordMap (liftInit I) p = coordMap I (init p) := by
  rfl

/-- Lift a coordinate selection, adding the new last coordinate. -/
def liftLast {d n : ℕ} (I : Fin d → Fin n) : Fin (d + 1) → Fin (n + 1) :=
  Fin.snoc (fun i => Fin.castAdd 1 (I i)) (Fin.last n)

lemma liftLast_injective {d n : ℕ} {I : Fin d → Fin n} (hI : Function.Injective I) :
    Function.Injective (liftLast I) := by
  apply Fin.snoc_injective_of_injective
  · intro i j hij
    apply hI
    exact Fin.castAdd_injective n 1 hij
  · rintro ⟨i, hi⟩
    have hval := congrArg Fin.val hi
    have hi' : (I i).val < n := (I i).isLt
    simp only [Fin.coe_castAdd, Fin.val_last] at hval
    omega

@[simp] lemma coordMap_liftLast {d n : ℕ} (I : Fin d → Fin n) (p : Space (n + 1)) :
    coordMap (liftLast I) p = snocPt (coordMap I (init p)) (lastCoord p) := by
  rw [snocPt_eq_snoc]
  funext i
  induction i using Fin.lastCases with
  | cast i =>
      simp only [liftLast, Fin.snoc_castSucc, coordMap_apply, init]
      rw [show Fin.castAdd 1 (I i) = (I i).castSucc by apply Fin.ext; rfl]
  | last =>
      simp [liftLast, lastCoord]

noncomputable section

namespace CoordinateSection

/-- Extend a coordinate section over a graph constructor. -/
def graph {d n : ℕ} {C : Set (Space n)} (c : CoordinateSection (d := d) C)
    (f : Space n → ℝ) (hf : ContinuousOn f C) :
    CoordinateSection (d := d)
      {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = f (init p)} where
  idx := liftInit c.idx
  idx_injective := liftInit_injective c.idx_injective
  base := c.base
  base_open := c.base_open
  inverse := fun y => snocPt (c.inverse y) (f (c.inverse y))
  inverse_continuous := by
    have hf' : ContinuousOn (fun y => f (c.inverse y)) c.base :=
      hf.comp c.inverse_continuous c.inverse_mem
    exact continuous_snocPt.comp_continuousOn (c.inverse_continuous.prodMk hf')
  coordMem := by
    intro p hp
    exact c.coordMem (init p) hp.1
  inverse_mem := by
    intro y hy
    exact ⟨by simpa using c.inverse_mem y hy, by simp⟩
  left_inverse := by
    intro p hp
    rw [coordMap_liftInit, c.left_inverse (init p) hp.1, ← hp.2]
    exact snocPt_init_lastCoord p
  right_inverse := by
    intro y hy
    rw [coordMap_liftInit]
    simp [c.right_inverse y hy]

/-- Extend a coordinate section over an interval-band constructor. -/
def ivl {d n : ℕ} {C : Set (Space n)} (c : CoordinateSection (d := d) C)
    (f g : Space n → EReal) (hf : ContinuousOn f C) (hg : ContinuousOn g C) :
    CoordinateSection (d := d + 1)
      {p : Space (n + 1) | init p ∈ C ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)} where
  idx := liftLast c.idx
  idx_injective := liftLast_injective c.idx_injective
  base := {q : Space (d + 1) | init q ∈ c.base ∧
    f (c.inverse (init q)) < (lastCoord q : EReal) ∧
      (lastCoord q : EReal) < g (c.inverse (init q))}
  base_open := by
    have hfc : ContinuousOn (fun y => f (c.inverse y)) c.base :=
      hf.comp c.inverse_continuous c.inverse_mem
    have hgc : ContinuousOn (fun y => g (c.inverse y)) c.base :=
      hg.comp c.inverse_continuous c.inverse_mem
    exact isOpen_ivlRegion2 c.base_open hfc hgc
  inverse := fun q => snocPt (c.inverse (init q)) (lastCoord q)
  inverse_continuous := by
    have hinv : ContinuousOn (fun q : Space (d + 1) => c.inverse (init q))
        {q : Space (d + 1) | init q ∈ c.base ∧
          f (c.inverse (init q)) < (lastCoord q : EReal) ∧
            (lastCoord q : EReal) < g (c.inverse (init q))} :=
      c.inverse_continuous.comp continuous_init.continuousOn (fun q hq => hq.1)
    have hlast : ContinuousOn (lastCoord : Space (d + 1) → ℝ)
        {q : Space (d + 1) | init q ∈ c.base ∧
          f (c.inverse (init q)) < (lastCoord q : EReal) ∧
            (lastCoord q : EReal) < g (c.inverse (init q))} :=
      continuous_lastCoord.continuousOn
    have hs := continuous_snocPt.comp_continuousOn (hinv.prodMk hlast)
    simpa only [Function.comp_def] using hs
  coordMem := by
    intro p hp
    change init (coordMap (liftLast c.idx) p) ∈ c.base ∧
      f (c.inverse (init (coordMap (liftLast c.idx) p))) <
        (lastCoord (coordMap (liftLast c.idx) p) : EReal) ∧
      (lastCoord (coordMap (liftLast c.idx) p) : EReal) <
        g (c.inverse (init (coordMap (liftLast c.idx) p)))
    simp only [coordMap_liftLast, init_snocPt, lastCoord_snocPt,
      c.left_inverse (init p) hp.1]
    exact ⟨c.coordMem (init p) hp.1, hp.2.1, hp.2.2⟩
  inverse_mem := by
    intro q hq
    exact ⟨by simpa using c.inverse_mem (init q) hq.1,
      by simpa using hq.2.1, by simpa using hq.2.2⟩
  left_inverse := by
    intro p hp
    simp only [coordMap_liftLast, init_snocPt, lastCoord_snocPt,
      c.left_inverse (init p) hp.1]
    exact snocPt_init_lastCoord p
  right_inverse := by
    intro q hq
    rw [coordMap_liftLast]
    simp only [init_snocPt, lastCoord_snocPt, c.right_inverse (init q) hq.1]
    exact snocPt_init_lastCoord q

/-- The coordinate section of a zero-cell in `Space 1`. -/
def point (r : ℝ) : CoordinateSection (d := 0) {x : Space 1 | x 0 = r} where
  idx := Fin.elim0
  idx_injective := fun i => Fin.elim0 i
  base := Set.univ
  base_open := isOpen_univ
  inverse := fun _ => (fun _ => r : Space 1)
  inverse_continuous := continuousOn_const
  coordMem := fun _ _ => Set.mem_univ _
  inverse_mem := fun _ _ => rfl
  left_inverse := by
    intro x hx
    funext i
    fin_cases i
    exact hx.symm
  right_inverse := fun _ _ => Subsingleton.elim _ _

/-- The identity coordinate section of a one-dimensional interval cell. -/
def interval (a b : EReal) :
    CoordinateSection (d := 1) {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} where
  idx := id
  idx_injective := Function.injective_id
  base := {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b}
  base_open := isOpen_Ioo.preimage
    (continuous_coe_real_ereal.comp (continuous_apply (0 : Fin 1)))
  inverse := id
  inverse_continuous := continuousOn_id
  coordMem := fun _ hx => hx
  inverse_mem := fun _ hy => hy
  left_inverse := fun _ _ => rfl
  right_inverse := fun _ _ => rfl

end CoordinateSection

/-- Every cell has a coordinate projection which is a homeomorphism onto an open
subset of the coordinate space of its index. -/
theorem exists_coordinateSection_of_isCell (S : OMinStructure) :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      Nonempty (CoordinateSection (d := d) C) := by
  intro n d C hC
  induction hC with
  | point r => exact ⟨CoordinateSection.point r⟩
  | interval a b hab => exact ⟨CoordinateSection.interval a b⟩
  | graph hX hf hdef ih => exact ⟨ih.some.graph _ hf⟩
  | ivl hX hf hg hfd hgd hfg ih => exact ⟨ih.some.ivl _ _ hf hg⟩

/-- Package the coordinate-section theorem in the form used by projection arguments. -/
theorem exists_open_coordinate_projection (S : OMinStructure) {n d : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C d) :
    ∃ (I : Fin d → Fin n) (U : Set (Space d)), Function.Injective I ∧ IsOpen U ∧
      coordMap I '' C = U ∧ Set.InjOn (coordMap I) C := by
  let c := (exists_coordinateSection_of_isCell S hC).some
  exact ⟨c.idx, c.base, c.idx_injective, c.base_open, c.image_eq, c.injOn⟩

/-- In particular, the projected coordinate cell has nonempty interior. -/
theorem interior_coordinateProjection_nonempty (S : OMinStructure) {n d : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C d) :
    ∃ I : Fin d → Fin n, Function.Injective I ∧
      (interior (coordMap I '' C)).Nonempty := by
  let c := (exists_coordinateSection_of_isCell S hC).some
  exact ⟨c.idx, c.idx_injective, c.interior_projection_nonempty (IsCell.nonempty hC)⟩

/-- A coordinate projection as a linear map. -/
def coordMapLinear {d n : ℕ} (I : Fin d → Fin n) : Space n →ₗ[ℝ] Space d where
  toFun := coordMap I
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every injective coordinate selection has a surjective coordinate projection. -/
lemma surjective_coordMap {d n : ℕ} {I : Fin d → Fin n} (hI : Function.Injective I) :
    Function.Surjective (coordMap I) := by
  intro y
  let R : Space d → Space n := fun x => Function.extend I x 0
  refine ⟨R y, ?_⟩
  funext i
  simp [R, coordMap, hI.extend_apply]

/-- An injective coordinate projection is an open map. -/
lemma isOpenMap_coordMap {d n : ℕ} {I : Fin d → Fin n} (hI : Function.Injective I) :
    IsOpenMap (coordMap I) := by
  let P : Space n →L[ℝ] Space d := LinearMap.toContinuousLinearMap (coordMapLinear I)
  have hs : Function.Surjective P := surjective_coordMap hI
  exact P.isOpenMap hs

/-- A cell cannot be contained in a set whose coordinate `d`-projections are all
volume-null, if its index is at least `d`. -/
theorem not_isCell_subset_of_coordinateProjection_volume_eq_zero {n d : ℕ}
    {A : Set (Space n)} (S : OMinStructure)
    (hzero : ∀ I : Fin d → Fin n, Function.Injective I → volume (coordMap I '' A) = 0)
    {C : Set (Space n)} {k : ℕ} (hC : IsCell S n C k)
    (hCA : C ⊆ A) (hdk : d ≤ k) : False := by
  let c := (exists_coordinateSection_of_isCell S hC).some
  let J : Fin d → Fin k := Fin.castLE hdk
  let K : Fin d → Fin n := c.idx ∘ J
  have hJ : Function.Injective J := Fin.castLE_injective hdk
  have hK : Function.Injective K := c.idx_injective.comp hJ
  have himage : coordMap K '' C = coordMap J '' c.base := by
    rw [show coordMap K = coordMap J ∘ coordMap c.idx from rfl, image_comp, c.image_eq]
  have hopen : IsOpen (coordMap K '' C) := by
    rw [himage]
    exact isOpenMap_coordMap hJ c.base c.base_open
  have hne : (coordMap K '' C).Nonempty := (IsCell.nonempty hC).image _
  have hpos : 0 < volume (coordMap K '' C) := hopen.measure_pos volume hne
  have hz : volume (coordMap K '' C) = 0 :=
    measure_mono_null (image_mono hCA) (hzero K hK)
  rw [hz] at hpos
  exact (lt_irrefl 0 hpos)

/-- If every injective coordinate `d`-projection of `A` is volume-null, then
`A` has geometric dimension strictly below `d` (for positive `d`). -/
theorem dim_lt_of_coordinateProjection_volume_eq_zero (S : OMinStructure) {n d : ℕ}
    (hd : 0 < d) {A : Set (Space n)}
    (hzero : ∀ I : Fin d → Fin n, Function.Injective I → volume (coordMap I '' A) = 0) :
    dim S n A < (d : WithBot ℕ) := by
  have hdim : dim S n A ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
    apply dim_le_iff.mpr
    intro C k hC hCA
    by_contra hkn
    have hdk : d ≤ k := by omega
    exact not_isCell_subset_of_coordinateProjection_volume_eq_zero S hzero hC hCA hdk
  have hlt : ((d - 1 : ℕ) : WithBot ℕ) < (d : WithBot ℕ) := by
    exact_mod_cast (Nat.sub_lt hd zero_lt_one)
  exact hdim.trans_lt hlt

/-- Consequently such a set is null for the project Hausdorff measure `H^d`. -/
theorem H_eq_zero_of_coordinateProjection_volume_eq_zero (S : OMinStructure)
    {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) {A : Set (Space n)}
    (hA : S.Definable n A)
    (hzero : ∀ I : Fin d → Fin n, Function.Injective I → volume (coordMap I '' A) = 0) :
    H n d A = 0 := by
  exact H_eq_zero_of_dim_lt S hA hd hdn (dim_lt_of_coordinateProjection_volume_eq_zero S hd hzero)

#print axioms CountingOMinimal.dim_lt_of_coordinateProjection_volume_eq_zero
#print axioms CountingOMinimal.H_eq_zero_of_coordinateProjection_volume_eq_zero
#print axioms CountingOMinimal.exists_coordinateSection_of_isCell
#print axioms CountingOMinimal.exists_open_coordinate_projection
#print axioms CountingOMinimal.interior_coordinateProjection_nonempty

end
end
end CountingOMinimal

namespace CountingOMinimal.MaximalRank

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators

noncomputable section

/-- The singular image is null: every coordinate `d`-projection is Sard-null,
while a cell of index at least `d` would have a coordinate projection of
positive volume. -/
theorem H_singularRegion_null (S : OMinStructure) {d m : ℕ} (hd : 0 < d)
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (d + m) (graphOf G))
    (hbdd : Bornology.IsBounded (G '' B)) :
    H m d (G '' (B \ regularRegion G B)) = 0 := by
  classical
  let Z : Set (Space d) := B \ regularRegion G B
  have hZdef : S.Definable d Z := by
    change S.Definable d (B ∩ (regularRegion G B)ᶜ)
    exact lemma_3_1_i_proof S hB
      (S.definable_compl d (definable_regularRegion S hB hGdef))
  have hYdef : S.Definable m (G '' Z) := by
    have hmap : DMapOn S Z G := definableMap_restrict S hZdef
      (dmapOn_univ_of_graphOf hGdef) (subset_univ Z)
    simpa only [inter_self] using definableMap_image S hZdef hmap
  by_cases hdm : d ≤ m
  · apply H_eq_zero_of_coordinateProjection_volume_eq_zero S hd hdm hYdef
    intro e he
    have himage : coordMap e '' (G '' Z) = coordinateSelection G e '' Z := by
      rw [← image_comp]
      rfl
    rw [himage]
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun p => fderiv ℝ (coordinateSelection G e) p)
    · intro p hp
      exact (((contDiffOn_coordinateSelection hG e).contDiffAt
        (hBopen.mem_nhds hp.1)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    · intro p hp
      have hGat : DifferentiableAt ℝ G p :=
        (hG.contDiffAt (hBopen.mem_nhds hp.1)).differentiableAt one_ne_zero
      by_contra hne
      apply hp.2
      apply mem_regularRegion.mpr
      refine ⟨hp.1, e, ?_⟩
      rw [scalarMinor_eq_fderiv_det e hGat]
      exact hne
  · have hmd : m < d := by omega
    have hbZ : Bornology.IsBounded (G '' Z) :=
      hbdd.subset (image_mono (sdiff_subset : Z ⊆ B))
    exact (isHJRctifiable_top_of_isBounded hbZ).higher_measure_eq_zero hmd

/-- On-base definability form, through the definable zero extension. -/
theorem H_singularRegion_null_of_dmapOn (S : OMinStructure) {d m : ℕ} (hd : 0 < d)
    {G : Space d → Space m} {B : Set (Space d)} (hB : S.Definable d B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (hGdef : DMapOn S B G)
    (hbdd : Bornology.IsBounded (G '' B)) :
    H m d (G '' (B \ regularRegion G B)) = 0 := by
  have hnull := H_singularRegion_null S hd hB hBopen (contDiffOn_zeroExtend hG)
    (graphOf_of_dmapOn_univ (dmapOn_zeroExtend S hB hGdef))
    (by simpa only [zeroExtend_image] using hbdd)
  rw [regularRegion_zeroExtend hBopen] at hnull
  have himage : zeroExtend B G '' (B \ regularRegion G B) =
      G '' (B \ regularRegion G B) := by
    apply image_congr
    intro p hp
    exact zeroExtend_of_mem hp.1
  rwa [himage] at hnull

/-- The singular-locus input is unconditional in every dimension. -/
theorem singularVectorImageNullAt_all (S : OMinStructure) :
    ∀ d : ℕ, SingularVectorImageNullAt S d := by
  intro d
  cases d with
  | zero =>
      intro m B G hB
      cases hB
  | succ d =>
      intro m B G hB hG hGdef hbdd
      exact H_singularRegion_null_of_dmapOn S (Nat.succ_pos _) (IsCell.definable S hB)
        (hB.isOpen_of_index_eq rfl) hG hGdef hbdd

/-- The analytic `C¹`-cell input holds in every dimension. -/
theorem c1FullCellVectorImageMeasureFiniteAt_all (S : OMinStructure) :
    ∀ d : ℕ, C1FullCellVectorImageMeasureFiniteAt S d := by
  intro d
  exact c1FullCellVectorImageMeasureFiniteAt_of_singularNull_any S
    (singularVectorImageNullAt_all S d)

/-- **Proposition 5.6 in full.** -/
theorem proposition_5_6_unconditional (S : OMinStructure)
    {n d : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j := by
  exact proposition_5_6_of_singularNull_all S (singularVectorImageNullAt_all S)
    hdef hbdd hdim

#print axioms CountingOMinimal.MaximalRank.H_singularRegion_null
#print axioms CountingOMinimal.MaximalRank.H_singularRegion_null_of_dmapOn
#print axioms CountingOMinimal.MaximalRank.singularVectorImageNullAt_all
#print axioms CountingOMinimal.MaximalRank.c1FullCellVectorImageMeasureFiniteAt_all
#print axioms CountingOMinimal.MaximalRank.proposition_5_6_unconditional

end
end CountingOMinimal.MaximalRank
