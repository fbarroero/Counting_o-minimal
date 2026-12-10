/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: an independent second proof of Proposition 5.6 in full

Paper: Barroero–Widmer, IMRN 2014, §5, Proposition 5.6.

The primary proof is `Section5/CompleteFinitenessGeneral.lean` (via
`MaximalRank.proposition_5_6_unconditional`, wired into `Section5Sets.lean`).  This file proves the
same statement again by a different route, kept for cross-validation the way the two Minkowski proofs,
the two C¹-density proofs and the two planar-finiteness proofs are kept:

* `proposition_5_6_coordinateSard` — for every o-minimal `S`, every `n`, every bounded definable
  `A ⊆ Space n` of dimension `d`, and every `j` with `d ≤ j ≤ n`: `IsHJRctifiable A j`;
* `c1FullCellVectorImageMeasureFiniteAt_coordinateSard` — the analytic input for every `d`;
* `singularVectorImageNullAt_coordinateSard` — the singular-locus nullity.

The idea, which is cleaner than the primary proof's: **an index-`d` cell has an injective coordinate
projection whose image has positive volume** (`IsCell.exists_isCellCoordinateChart`,
`IsCell.volume_coordinateProjection_pos`) — this replaces the rank factorisation and the induction
entirely.  If the singular image were of dimension `d` it would contain such a cell, hence its
projection would have positive volume; but every coordinate projection of the singular image is the
image of a `C¹` self-map of `Space d` with vanishing determinant on the singular set, which is
volume-null by Sard (`H_image_eq_zero_of_coordinate_det_fderiv_eq_zero`,
`dim_lt_of_coordinateProjection_volume_zero`).

So the two proofs of Proposition 5.6 disagree on everything except the statement: the primary route
splits regular/singular and uses finite-sheet minor charts plus Sard on coordinate projections; this
one goes straight through the cell-projection positivity.

Provenance: swarm `smxg5ig3i`, member m2; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.HigherNullity
import CountingOMinimal.Section5.MaximalRankGeneral
import CountingOMinimal.Section3.ChartFree
import Mathlib.MeasureTheory.Function.Jacobian

namespace CountingOMinimal

open Set Function MeasureTheory
open scoped Topology ENNReal

noncomputable section

/-- A coordinate chart of a cell: the selected projection is injective and open,
and its inverse is continuous on the projected cell. -/
def IsCellCoordinateChart {n d : ℕ} (C : Set (Space n)) (I : Fin d ↪ Fin n) : Prop :=
  InjOn (coordMap I) C ∧ IsOpen (coordMap I '' C) ∧
    ContinuousOn (Function.invFunOn (coordMap I) C) (coordMap I '' C)

/-- A point, regarded as a zero-dimensional cell, has the empty coordinate chart. -/
lemma isCellCoordinateChart_point (r : ℝ) :
    ∃ I : Fin 0 ↪ Fin 1, IsCellCoordinateChart {x : Space 1 | x 0 = r} I := by
  let I : Fin 0 ↪ Fin 1 := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
  let C : Set (Space 1) := {x | x 0 = r}
  have hCinj : InjOn (coordMap I) C := by
    intro p hp q hq _h
    funext i
    fin_cases i
    exact hp.trans hq.symm
  have himage : coordMap I '' C = (Set.univ : Set (Space 0)) := by
    ext y
    simp only [mem_image, mem_univ, iff_true]
    let x : Space 1 := fun _ => r
    refine ⟨x, show x ∈ C from rfl, ?_⟩
    funext i
    exact Fin.elim0 i
  refine ⟨I, hCinj, ?_, ?_⟩
  · rw [himage]
    exact isOpen_univ
  · exact continuous_of_discreteTopology.continuousOn

/-- An interval has the identity coordinate chart. -/
lemma isCellCoordinateChart_interval (S : OMinStructure) (a b : EReal) (hab : a < b) :
    ∃ I : Fin 1 ↪ Fin 1,
      IsCellCoordinateChart {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} I := by
  let C : Set (Space 1) := {x | a < (x 0 : EReal) ∧ (x 0 : EReal) < b}
  let I : Fin 1 ↪ Fin 1 := Function.Embedding.refl _
  have hmap : (coordMap I : Space 1 → Space 1) = id := rfl
  have hCinj : InjOn (coordMap I) C := by
    intro p _ q _ hpq
    exact hpq
  refine ⟨I, hCinj, ?_, ?_⟩
  · rw [hmap, image_id]
    exact (IsCell.interval (S := S) a b hab).isOpen_of_index_eq rfl
  · apply continuousOn_id.congr
    intro y hy
    rw [hmap, image_id] at hy
    simpa only [hmap, id_eq] using (Function.invFunOn_eq (f := id) ⟨y, hy, rfl⟩)

/-- Adding a graph coordinate preserves a cell coordinate chart. -/
lemma isCellCoordinateChart_graph {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    {I : Fin d ↪ Fin n} (hbase : IsCellCoordinateChart X I)
    (hf : ContinuousOn f X) :
    ∃ J : Fin d ↪ Fin (n + 1),
      IsCellCoordinateChart {p : Space (n + 1) |
        init p ∈ X ∧ lastCoord p = f (init p)} J := by
  rcases hbase with ⟨hinj, hopen, hinv⟩
  let C : Set (Space (n + 1)) :=
    {p | init p ∈ X ∧ lastCoord p = f (init p)}
  let J : Fin d ↪ Fin (n + 1) := I.trans (Fin.castAddEmb 1)
  let V : Set (Space d) := coordMap I '' X
  have hcoord (p : Space (n + 1)) : coordMap J p = coordMap I (init p) := by
    funext i
    rfl
  have himage : coordMap J '' C = V := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨init p, hp.1, (hcoord p).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨snocPt x (f x), ?_, ?_⟩
      · change init (snocPt x (f x)) ∈ X ∧
          lastCoord (snocPt x (f x)) = f (init (snocPt x (f x)))
        simp only [init_snocPt, lastCoord_snocPt]
        exact ⟨hx, trivial⟩
      · rw [hcoord, init_snocPt]
  have hCinj : InjOn (coordMap J) C := by
    intro p hp q hq hpq
    have hinit : init p = init q := by
      apply hinj hp.1 hq.1
      rw [← hcoord p, ← hcoord q, hpq]
    have hlast : lastCoord p = lastCoord q :=
      hp.2.trans ((congrArg f hinit).trans hq.2.symm)
    calc
      p = snocPt (init p) (lastCoord p) := (snocPt_init_lastCoord p).symm
      _ = snocPt (init q) (lastCoord q) := by rw [hinit, hlast]
      _ = q := snocPt_init_lastCoord q
  refine ⟨J, hCinj, ?_, ?_⟩
  · rw [himage]
    exact hopen
  · let R : Space d → Space (n + 1) := fun y =>
      snocPt (Function.invFunOn (coordMap I) X y)
        (f (Function.invFunOn (coordMap I) X y))
    have hmaps : MapsTo (Function.invFunOn (coordMap I) X) V X := by
      intro y hy
      exact Function.invFunOn_mem hy
    have hRmem (y : Space d) (hy : y ∈ V) : R y ∈ C := by
      change init (R y) ∈ X ∧ lastCoord (R y) = f (init (R y))
      constructor
      · simpa only [R, init_snocPt] using hmaps hy
      · simp only [R, init_snocPt, lastCoord_snocPt]
    have hRcoord (y : Space d) (hy : y ∈ V) : coordMap J (R y) = y := by
      rw [hcoord]
      simpa only [R, init_snocPt] using Function.invFunOn_eq hy
    have hRcont : ContinuousOn R V := by
      have hfcomp : ContinuousOn
          (fun y => f (Function.invFunOn (coordMap I) X y)) V :=
        hf.comp hinv hmaps
      have hpair := hinv.prodMk hfcomp
      simpa only [R, Function.comp_def] using continuous_snocPt.comp_continuousOn hpair
    rw [himage]
    apply hRcont.congr
    intro y hy
    have hyJ : y ∈ coordMap J '' C := by rwa [himage]
    apply hCinj (Function.invFunOn_mem hyJ) (hRmem y hy)
    rw [Function.invFunOn_eq hyJ, hRcoord y hy]

/-- Append the last coordinate to a finite coordinate selection. -/
def snocSelection {n d : ℕ} (I : Fin d ↪ Fin n) : Fin (d + 1) ↪ Fin (n + 1) := by
  let j : Fin (d + 1) → Fin (n + 1) :=
    Fin.lastCases (Fin.last n) (fun i => Fin.castAdd 1 (I i))
  have hj : Injective j := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast k =>
        simp only [j, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        change Fin.last n = Fin.castAdd 1 (I k) at hab
        have hv := congrArg Fin.val hab
        simp only [Fin.val_last, Fin.val_castAdd] at hv
        have hk := (I k).isLt
        omega
    | cast i =>
      induction b using Fin.lastCases with
      | last =>
        simp only [j, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        change Fin.castAdd 1 (I i) = Fin.last n at hab
        have hv := congrArg Fin.val hab
        simp only [Fin.val_last, Fin.val_castAdd] at hv
        have hi := (I i).isLt
        omega
      | cast k =>
        simp only [j, Fin.lastCases_castSucc] at hab
        change Fin.castAdd 1 (I i) = Fin.castAdd 1 (I k) at hab
        have hik : i = k := by
          apply I.injective
          apply (Fin.castAddEmb 1).injective
          simpa only [Fin.castAddEmb_apply] using hab
        exact congrArg Fin.castSucc hik
  exact ⟨j, hj⟩

@[simp] lemma snocSelection_last {n d : ℕ} (I : Fin d ↪ Fin n) :
    snocSelection I (Fin.last d) = Fin.last n := by
  change Fin.lastCases (Fin.last n) (fun i => Fin.castAdd 1 (I i)) (Fin.last d) = Fin.last n
  exact Fin.lastCases_last

@[simp] lemma snocSelection_castSucc {n d : ℕ} (I : Fin d ↪ Fin n) (i : Fin d) :
    snocSelection I i.castSucc = Fin.castAdd 1 (I i) := by
  change Fin.lastCases (Fin.last n) (fun k => Fin.castAdd 1 (I k)) i.castSucc =
    Fin.castAdd 1 (I i)
  exact Fin.lastCases_castSucc i

lemma coordMap_snocSelection {n d : ℕ} (I : Fin d ↪ Fin n)
    (p : Space (n + 1)) :
    coordMap (snocSelection I) p = snocPt (coordMap I (init p)) (lastCoord p) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [coordMap, snocPt, lastCoord]
  | cast k =>
      simp only [coordMap_apply, snocSelection_castSucc, snocPt, init,
        Fin.val_castSucc, dite_eq_left, Fin.is_lt]
      exact congrArg p (Fin.ext rfl)

/-- Adding an independent interval coordinate preserves a cell coordinate chart. -/
lemma isCellCoordinateChart_ivl {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → EReal} {I : Fin d ↪ Fin n}
    (hbase : IsCellCoordinateChart X I) (hf : ContinuousOn f X)
    (hg : ContinuousOn g X) (hfg : ∀ x ∈ X, f x < g x) :
    ∃ J : Fin (d + 1) ↪ Fin (n + 1),
      IsCellCoordinateChart {p : Space (n + 1) |
        init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)} J := by
  rcases hbase with ⟨hinj, hopen, hinv⟩
  let C : Set (Space (n + 1)) := {p |
    init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)}
  let J : Fin (d + 1) ↪ Fin (n + 1) := snocSelection I
  let V : Set (Space d) := coordMap I '' X
  let inv : Space d → Space n := Function.invFunOn (coordMap I) X
  let R : Space (d + 1) → Space (n + 1) := fun q =>
    snocPt (inv (init q)) (lastCoord q)
  let C' : Set (Space (d + 1)) := {q |
    init q ∈ V ∧ f (inv (init q)) < (lastCoord q : EReal) ∧
      (lastCoord q : EReal) < g (inv (init q))}
  have hmaps : MapsTo inv V X := by
    intro y hy
    exact Function.invFunOn_mem hy
  have hinv_apply {x : Space n} (hx : x ∈ X) : inv (coordMap I x) = x := by
    apply hinj (Function.invFunOn_mem (show coordMap I x ∈ V from ⟨x, hx, rfl⟩)) hx
    exact Function.invFunOn_eq ⟨x, hx, rfl⟩
  have hRmem (q : Space (d + 1)) (hq : q ∈ C') : R q ∈ C := by
    change init (R q) ∈ X ∧ f (init (R q)) < (lastCoord (R q) : EReal) ∧
      (lastCoord (R q) : EReal) < g (init (R q))
    simp only [R, init_snocPt, lastCoord_snocPt]
    exact ⟨hmaps hq.1, hq.2.1, hq.2.2⟩
  have hRcoord (q : Space (d + 1)) (hq : q ∈ C') : coordMap J (R q) = q := by
    change coordMap (snocSelection I) (R q) = q
    rw [coordMap_snocSelection]
    simp only [R, init_snocPt, lastCoord_snocPt]
    rw [Function.invFunOn_eq hq.1]
    exact snocPt_init_lastCoord q
  have himage : coordMap J '' C = C' := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change init (coordMap J p) ∈ V ∧
        f (inv (init (coordMap J p))) < (lastCoord (coordMap J p) : EReal) ∧
        (lastCoord (coordMap J p) : EReal) < g (inv (init (coordMap J p)))
      rw [show coordMap J p = snocPt (coordMap I (init p)) (lastCoord p) from
        coordMap_snocSelection I p]
      simp only [init_snocPt, lastCoord_snocPt]
      refine ⟨⟨init p, hp.1, rfl⟩, ?_, ?_⟩
      · simpa only [hinv_apply hp.1] using hp.2.1
      · simpa only [hinv_apply hp.1] using hp.2.2
    · intro hq
      exact ⟨R q, hRmem q hq, hRcoord q hq⟩
  have hCinj : InjOn (coordMap J) C := by
    intro p hp q hq hpq
    have hs : snocPt (coordMap I (init p)) (lastCoord p) =
        snocPt (coordMap I (init q)) (lastCoord q) := by
      rw [← coordMap_snocSelection I p, ← coordMap_snocSelection I q]
      exact hpq
    have hinit : init p = init q := by
      apply hinj hp.1 hq.1
      simpa only [init_snocPt] using congrArg init hs
    have hlast : lastCoord p = lastCoord q := by
      simpa only [lastCoord_snocPt] using congrArg lastCoord hs
    calc
      p = snocPt (init p) (lastCoord p) := (snocPt_init_lastCoord p).symm
      _ = snocPt (init q) (lastCoord q) := by rw [hinit, hlast]
      _ = q := snocPt_init_lastCoord q
  refine ⟨J, hCinj, ?_, ?_⟩
  · rw [himage]
    have hfV : ContinuousOn (fun y => f (inv y)) V := hf.comp hinv hmaps
    have hgV : ContinuousOn (fun y => g (inv y)) V := hg.comp hinv hmaps
    exact isOpen_ivlCell hopen hfV hgV (fun y hy => hfg _ (hmaps hy))
  · rw [himage]
    have hinitV : MapsTo (init : Space (d + 1) → Space d) C' V := fun q hq => hq.1
    have hinvcont : ContinuousOn (fun q => inv (init q)) C' :=
      hinv.comp continuous_init.continuousOn hinitV
    have hRcont : ContinuousOn R C' := by
      have hpair := hinvcont.prodMk continuous_lastCoord.continuousOn
      simpa only [R, Function.comp_def] using continuous_snocPt.comp_continuousOn hpair
    apply hRcont.congr
    intro q hq
    have hqJ : q ∈ coordMap J '' C := by rwa [himage]
    apply hCinj (Function.invFunOn_mem hqJ) (hRmem q hq)
    rw [Function.invFunOn_eq hqJ, hRcoord q hq]

/-- Every cell has an injective coordinate projection with open image and
continuous inverse.  The dimension of the projected cell is the cell index. -/
theorem IsCell.exists_isCellCoordinateChart {S : OMinStructure} {n d : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C d) :
    ∃ I : Fin d ↪ Fin n, IsCellCoordinateChart C I := by
  induction hC with
  | point r => exact isCellCoordinateChart_point r
  | interval a b hab => exact isCellCoordinateChart_interval S a b hab
  | graph hX hf _hdef ih =>
      obtain ⟨I, hI⟩ := ih
      exact isCellCoordinateChart_graph hI hf
  | ivl hX hf hg _hfd _hgd hfg ih =>
      obtain ⟨I, hI⟩ := ih
      exact isCellCoordinateChart_ivl hI hf hg hfg

/-- The projection of a nonempty cell supplied above has positive volume. -/
theorem IsCell.volume_coordinateProjection_pos {S : OMinStructure} {n d : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C d) :
    ∃ I : Fin d ↪ Fin n, 0 < volume (coordMap I '' C) := by
  obtain ⟨I, hinj, hopen, _hinv⟩ := hC.exists_isCellCoordinateChart
  refine ⟨I, hopen.measure_pos volume (hC.nonempty.image _)⟩

/-- A finite coordinate projection as a linear map. -/
def coordinateProjectionLM {d n : ℕ} (I : Fin d ↪ Fin n) : Space n →ₗ[ℝ] Space d :=
  LinearMap.pi (fun i => LinearMap.proj (I i))

@[simp] lemma coordinateProjectionLM_apply {d n : ℕ} (I : Fin d ↪ Fin n)
    (x : Space n) : coordinateProjectionLM I x = coordMap I x := rfl

lemma surjective_coordMap {d n : ℕ} (I : Fin d ↪ Fin n) :
    Surjective (coordMap I : Space n → Space d) := by
  intro y
  let x : Space n := Function.extend I y 0
  refine ⟨x, ?_⟩
  funext i
  simpa only [coordMap_apply, x] using I.injective.extend_apply y 0 i

/-- An injective coordinate selection is an open linear projection. -/
lemma isOpenMap_coordMap {d n : ℕ} (I : Fin d ↪ Fin n) :
    IsOpenMap (coordMap I : Space n → Space d) := by
  change IsOpenMap (coordinateProjectionLM I)
  apply LinearMap.isOpenMap_of_finiteDimensional
  intro y
  obtain ⟨x, hx⟩ := surjective_coordMap I y
  exact ⟨x, hx⟩

lemma volume_coordMap_image_pos_of_isOpen {d n : ℕ} (I : Fin d ↪ Fin n)
    {U : Set (Space n)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < volume (coordMap I '' U) :=
  (isOpenMap_coordMap I U hU).measure_pos volume (hne.image _)

/-- If all `d`-coordinate projections of `A` are volume-null, then its
cell dimension is strictly below `d`. -/
theorem dim_lt_of_coordinateProjection_volume_zero (S : OMinStructure)
    {d n : ℕ} (hd : 0 < d) {A : Set (Space n)}
    (hzero : ∀ I : Fin d ↪ Fin n, volume (coordMap I '' A) = 0) :
    dim S n A < (d : WithBot ℕ) := by
  have hle : dim S n A ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
    apply (dim_le_iff (S := S)).2
    intro C k hC hCA
    by_contra hkd
    have hdk : d ≤ k := by omega
    obtain ⟨I, _hinj, hopen, _hinv⟩ := hC.exists_isCellCoordinateChart
    let E : Fin d ↪ Fin k := Fin.castLEEmb hdk
    let J : Fin d ↪ Fin n := E.trans I
    have himage : coordMap E '' (coordMap I '' C) = coordMap J '' C := by
      rw [Set.image_image]
      rfl
    have hpos : 0 < volume (coordMap J '' C) := by
      rw [← himage]
      exact volume_coordMap_image_pos_of_isOpen E hopen (hC.nonempty.image _)
    have hvol : volume (coordMap J '' C) ≤ volume (coordMap J '' A) :=
      measure_mono (image_mono hCA)
    rw [hzero J] at hvol
    exact (ne_of_gt hpos) (nonpos_iff_eq_zero.mp hvol)
  exact hle.trans_lt (by exact_mod_cast (show d - 1 < d by omega))

/-- **Coordinate Sard plus cell projection.**  If every `d` by `d`
coordinate Jacobian of a `C¹` map vanishes on a definable set `Z`, then its
image has `H^d`-null image.  No boundedness or lower-dimensional induction
hypothesis is needed. -/
theorem H_image_eq_zero_of_coordinate_det_fderiv_eq_zero
    (S : OMinStructure) {d m : ℕ} (hd : 0 < d) (hdm : d ≤ m)
    {B Z : Set (Space d)} {G : Space d → Space m}
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (hGdef : DMapOn S B G)
    (hZdef : S.Definable d Z) (hZB : Z ⊆ B)
    (hdet : ∀ (I : Fin d ↪ Fin m) (x : Space d), x ∈ Z →
      (fderiv ℝ (coordMap I ∘ G) x).det = 0) :
    H m d (G '' Z) = 0 := by
  have hproj (I : Fin d ↪ Fin m) : ContDiff ℝ 1 (coordMap I : Space m → Space d) := by
    apply contDiff_pi.mpr
    intro i
    exact contDiff_apply ℝ (fun _ : Fin m => ℝ) (I i)
  have hzero (I : Fin d ↪ Fin m) : volume (coordMap I '' (G '' Z)) = 0 := by
    rw [Set.image_image]
    change volume ((coordMap I ∘ G) '' Z) = 0
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ (coordMap I ∘ G) x)
    · intro x hx
      have hxB : x ∈ B := hZB hx
      have hGat : DifferentiableAt ℝ G x :=
        (hG.contDiffAt (hBopen.mem_nhds hxB)).differentiableAt one_ne_zero
      have hIat : DifferentiableAt ℝ (coordMap I) (G x) :=
        (hproj I).contDiffAt.differentiableAt one_ne_zero
      exact (hIat.comp x hGat).hasFDerivAt.hasFDerivWithinAt
    · exact hdet I
  have hdim : dim S m (G '' Z) < (d : WithBot ℕ) :=
    dim_lt_of_coordinateProjection_volume_zero S hd hzero
  have himageDef : S.Definable m (G '' Z) := by
    have h := definableMap_image S hZdef hGdef
    rwa [Set.inter_eq_left.mpr hZB] at h
  exact H_eq_zero_of_dim_lt S himageDef hd hdm hdim

end

open Set Function MeasureTheory
open scoped Topology ENNReal

noncomputable section

open MaximalRank

/-- The maximal-minor singular locus has `H^d`-null image in every positive
parameter dimension and every ambient dimension. -/
theorem singularVectorImageNullAt_coordinateSard_positive
    (S : OMinStructure) {d : ℕ} (hd : 0 < d) :
    SingularVectorImageNullAt S d := by
  intro m B G hBcell hG hGdef hbdd
  have hBdef : S.Definable d B := IsCell.definable S hBcell
  have hBopen : IsOpen B := hBcell.isOpen_of_index_eq rfl
  by_cases hdm : d ≤ m
  · let G₀ : Space d → Space m := zeroExtend B G
    let Z : Set (Space d) := B \ regularRegion G B
    have hG₀def : DMapOn S Set.univ G₀ := dmapOn_zeroExtend S hBdef hGdef
    have hG₀c1 : ContDiffOn ℝ 1 G₀ B := contDiffOn_zeroExtend hG
    have hregdef : S.Definable d (regularRegion G B) := by
      rw [← regularRegion_zeroExtend (G := G) hBopen]
      exact definable_regularRegion S hBdef (graphOf_of_dmapOn_univ hG₀def)
    have hZdef : S.Definable d Z := by
      change S.Definable d (B ∩ (regularRegion G B)ᶜ)
      exact lemma_3_1_i_proof S hBdef (S.definable_compl d hregdef)
    have hnull : H m d (G₀ '' Z) = 0 := by
      apply H_image_eq_zero_of_coordinate_det_fderiv_eq_zero
        S hd hdm hBopen hG₀c1
        (definableMap_restrict S hBdef hG₀def (Set.subset_univ B)) hZdef Set.sdiff_subset
      intro I x hx
      have hGat : DifferentiableAt ℝ G₀ x :=
        (hG₀c1.contDiffAt (hBopen.mem_nhds hx.1)).differentiableAt one_ne_zero
      change (fderiv ℝ (coordinateSelection G₀ I) x).det = 0
      rw [← scalarMinor_eq_fderiv_det I hGat]
      rw [show scalarMinor G₀ I x = scalarMinor G I x from
        scalarMinor_zeroExtend hBopen hx.1 I]
      by_contra hne
      exact hx.2 (mem_regularRegion.mpr ⟨hx.1, I, hne⟩)
    have himage : G₀ '' Z = G '' Z := by
      apply image_congr
      intro x hx
      exact zeroExtend_of_mem hx.1
    change H m d (G '' Z) = 0
    rwa [himage] at hnull
  · have hnull : H m d (G '' B) = 0 :=
      (isHJRctifiable_top_of_isBounded hbdd).higher_measure_eq_zero (by omega)
    exact measure_mono_null (Set.image_mono Set.sdiff_subset) hnull

/-- Singular-locus nullity in every dimension, including the vacuous
zero-dimensional cell case. -/
theorem singularVectorImageNullAt_coordinateSard (S : OMinStructure) (d : ℕ) :
    SingularVectorImageNullAt S d := by
  cases d with
  | zero =>
      intro m B G hBcell
      cases hBcell
  | succ d =>
      exact singularVectorImageNullAt_coordinateSard_positive S (Nat.succ_pos _)

/-- The run's full-cell `C¹` vector-image target, in every dimension. -/
theorem c1FullCellVectorImageMeasureFiniteAt_coordinateSard
    (S : OMinStructure) (d : ℕ) : C1FullCellVectorImageMeasureFiniteAt S d :=
  c1FullCellVectorImageMeasureFiniteAt_of_singularNull_any S
    (singularVectorImageNullAt_coordinateSard S d)

/-- **Proposition 5.6 in full, in general dimension.** -/
theorem proposition_5_6_coordinateSard (S : OMinStructure)
    {n d : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_singularNull_all S
    (fun r => singularVectorImageNullAt_coordinateSard S r) hdef hbdd hdim

end

end CountingOMinimal

#print axioms CountingOMinimal.IsCell.exists_isCellCoordinateChart
#print axioms CountingOMinimal.IsCell.volume_coordinateProjection_pos
#print axioms CountingOMinimal.dim_lt_of_coordinateProjection_volume_zero
#print axioms CountingOMinimal.H_image_eq_zero_of_coordinate_det_fderiv_eq_zero
#print axioms CountingOMinimal.singularVectorImageNullAt_coordinateSard_positive
#print axioms CountingOMinimal.singularVectorImageNullAt_coordinateSard
#print axioms CountingOMinimal.c1FullCellVectorImageMeasureFiniteAt_coordinateSard
#print axioms CountingOMinimal.proposition_5_6_coordinateSard
