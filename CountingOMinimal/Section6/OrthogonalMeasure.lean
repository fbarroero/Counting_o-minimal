/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.Geometry
import CountingOMinimal.Section6.OrthogonalReduction
import CountingOMinimal.Section5.HigherNullity
import CountingOMinimal.Section5.LipschitzTransport

/-!
# §6: the orthogonal dimension residual, by Hausdorff measure (independent second proof)

`Section6/OrthogonalResolved.lean` derives `OrthogonalDimensionReflection` from `DimImageLowerBoundPos`
(the cell-chart / dimension induction of `Section6/DimImageFull.lean`).  This file proves the same
residual along an independent route, which is kept the way the two Minkowski proofs are:

* `ActiveCellChart` — an **active-coordinate chart** for every cell, built by induction on the cell
  constructors (point, interval, graph, band): a `coordMap`-selection retraction whose image is open in
  `Space e`;
* `exists_coordMap_volume_pos_of_isCell` — the chart's image is a nonempty open set, hence of positive
  volume;
* `H_cell_ne_zero` — **a cell of index `e` has `H^e C ≠ 0`**: the chart is Lipschitz, so a Lipschitz
  image bound and `H^e = volume` on `Space e` give positivity;
* `dimImageLowerBoundPos_orthogonal` — for an orthogonal map, `e ≤ dim (φ '' C)` follows from
  `H_cell_ne_zero` for the image together with `H_eq_zero_of_dim_lt` (a definable set of dimension
  `< e` is `H^e`-null) and isometry-invariance of Hausdorff measure;
* **`orthogonalDimensionReflection_proved (S) (n j) : OrthogonalDimensionReflection S n j`** — the
  residual, independently of `DimImageLowerBoundPos`.

Reusable: `H_cell_ne_zero` (positive `H^e` of a cell of index `e`) and the active-coordinate charts.
-/

namespace CountingOMinimal

open Set Function MeasureTheory
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- An open coordinate chart of a cell: the selected coordinates are injective,
their image is open, and the chart inverse is continuous on that image. -/
structure ActiveCellChart (n e : ℕ) (C : Set (Space n)) where
  idx : Fin e → Fin n
  idx_injective : Function.Injective idx
  proj_open : IsOpen (coordMap idx '' C)
  inv : Space e → Space n
  inv_continuous : ContinuousOn inv (coordMap idx '' C)
  inv_maps : MapsTo inv (coordMap idx '' C) C
  inv_left : ∀ x ∈ C, inv (coordMap idx x) = x
  inv_right : ∀ y ∈ coordMap idx '' C, coordMap idx (inv y) = y

namespace ActiveCellChart

/-- The point cell in `Space 1`, with no active coordinates. -/
def point (r : ℝ) : ActiveCellChart 1 0 {x : Space 1 | x 0 = r} where
  idx := Fin.elim0
  idx_injective := fun i => i.elim0
  proj_open := by
    have hset : coordMap (Fin.elim0 : Fin 0 → Fin 1) '' {x : Space 1 | x 0 = r} = Set.univ := by
      ext y
      constructor
      · intro _
        exact mem_univ y
      · intro _
        refine ⟨fun _ => r, rfl, ?_⟩
        funext i
        exact i.elim0
    rw [hset]
    exact isOpen_univ
  inv := fun _ => fun _ => r
  inv_continuous := by
    have hset : coordMap (Fin.elim0 : Fin 0 → Fin 1) '' {x : Space 1 | x 0 = r} = Set.univ := by
      ext y
      constructor
      · intro _
        exact mem_univ y
      · intro _
        refine ⟨fun _ => r, rfl, ?_⟩
        funext i
        exact i.elim0
    rw [hset]
    exact continuousOn_const
  inv_maps := by
    intro y _
    rfl
  inv_left := by
    intro x hx
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
    subst i
    exact hx.symm
  inv_right := by
    intro y _
    funext i
    exact i.elim0

/-- The open interval cell in `Space 1`, with its one active coordinate. -/
def interval (a b : EReal) (hab : a < b) :
    ActiveCellChart 1 1 {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} where
  idx := id
  idx_injective := Function.injective_id
  proj_open := by
    have hcoord : (coordMap (id : Fin 1 → Fin 1) : Space 1 → Space 1) = id := rfl
    rw [hcoord, Set.image_id]
    change IsOpen ((fun x : Space 1 => ((x 0 : ℝ) : EReal)) ⁻¹' Set.Ioo a b)
    exact isOpen_Ioo.preimage (continuous_coe_real_ereal.comp (continuous_apply (0 : Fin 1)))
  inv := id
  inv_continuous := by
    have hcoord : (coordMap (id : Fin 1 → Fin 1) : Space 1 → Space 1) = id := rfl
    rw [hcoord, Set.image_id]
    exact continuousOn_id
  inv_maps := by
    intro y hy
    have hcoord : (coordMap (id : Fin 1 → Fin 1) : Space 1 → Space 1) = id := rfl
    rw [hcoord, Set.image_id] at hy
    exact hy
  inv_left := by
    intro x _
    rfl
  inv_right := by
    intro y _
    rfl

/-- The active indices after one inactive (graph) coordinate is appended. -/
def graphIdx {n e : ℕ} (idx : Fin e → Fin n) : Fin e → Fin (n + 1) :=
  fun i => Fin.castSucc (idx i)

@[simp] theorem coordMap_graphIdx {n e : ℕ} (idx : Fin e → Fin n)
    (p : Space (n + 1)) :
    coordMap (graphIdx idx) p = coordMap idx (init p) := rfl

/-- The active indices after one active (band) coordinate is appended. -/
def bandIdx {n e : ℕ} (idx : Fin e → Fin n) : Fin (e + 1) → Fin (n + 1) :=
  Fin.snoc (graphIdx idx) (Fin.last n)

@[simp] theorem coordMap_bandIdx {n e : ℕ} (idx : Fin e → Fin n)
    (p : Space (n + 1)) :
    coordMap (bandIdx idx) p = snocPt (coordMap idx (init p)) (lastCoord p) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [bandIdx, coordMap, lastCoord, snocPt]
  · simp [bandIdx, graphIdx, coordMap, snocPt, init]

theorem injective_graphIdx {n e : ℕ} {idx : Fin e → Fin n}
    (hidx : Function.Injective idx) : Function.Injective (graphIdx idx) :=
  (Fin.castSucc_injective n).comp hidx

theorem injective_bandIdx {n e : ℕ} {idx : Fin e → Fin n}
    (hidx : Function.Injective idx) : Function.Injective (bandIdx idx) := by
  apply Fin.snoc_injective_of_injective (injective_graphIdx hidx)
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  simp only [Fin.val_last, graphIdx, Fin.val_castSucc] at hv
  have hlt := (idx i).isLt
  omega

/-- The active-coordinate projection of a graph is the projection of its base. -/
theorem image_graph {n e : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (c : ActiveCellChart n e X) :
    coordMap (graphIdx c.idx) ''
      {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} = coordMap c.idx '' X := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨init p, hp.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨snocPt x (f x), ⟨by simpa using hx, by simp⟩, by simp⟩

/-- The inverse of the active-coordinate chart on a graph cell. -/
def graphInv {n e : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (c : ActiveCellChart n e X) : Space e → Space (n + 1) :=
  fun y => snocPt (c.inv y) (f (c.inv y))

/-- Lift an active chart through the graph constructor. -/
def graph {n e : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (c : ActiveCellChart n e X) (hf : ContinuousOn f X) :
    ActiveCellChart (n + 1) e {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} where
  idx := graphIdx c.idx
  idx_injective := injective_graphIdx c.idx_injective
  proj_open := by
    rw [image_graph c]
    exact c.proj_open
  inv := graphInv c
  inv_continuous := by
    rw [image_graph c]
    exact continuous_snocPt.comp_continuousOn
      (c.inv_continuous.prodMk (hf.comp c.inv_continuous c.inv_maps))
  inv_maps := by
    intro y hy
    rw [image_graph c] at hy
    exact ⟨by simpa [graphInv] using c.inv_maps hy, by simp [graphInv]⟩
  inv_left := by
    intro p hp
    change snocPt (c.inv (coordMap c.idx (init p)))
      (f (c.inv (coordMap c.idx (init p)))) = p
    rw [c.inv_left (init p) hp.1, ← hp.2]
    exact snocPt_init_lastCoord p
  inv_right := by
    intro y hy
    rw [image_graph c] at hy
    change coordMap c.idx (init (snocPt (c.inv y) (f (c.inv y)))) = y
    rw [init_snocPt]
    exact c.inv_right y hy

/-- The active-coordinate projection of a band is a band over the projected base,
with the endpoints transported by the continuous base-chart inverse. -/
theorem image_band {n e : ℕ} {X : Set (Space n)} {F G : Space n → EReal}
    (c : ActiveCellChart n e X) :
    coordMap (bandIdx c.idx) ''
      {p : Space (n + 1) | init p ∈ X ∧ F (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < G (init p)} =
      {q : Space (e + 1) | init q ∈ coordMap c.idx '' X ∧
        F (c.inv (init q)) < (lastCoord q : EReal) ∧
        (lastCoord q : EReal) < G (c.inv (init q))} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [coordMap_bandIdx]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨init p, hp.1, by simp⟩
    · simpa [c.inv_left (init p) hp.1] using hp.2.1
    · simpa [c.inv_left (init p) hp.1] using hp.2.2
  · intro hq
    obtain ⟨x, hx, hxeq⟩ := hq.1
    have hlo := hq.2.1
    have hhi := hq.2.2
    rw [← hxeq, c.inv_left x hx] at hlo hhi
    refine ⟨snocPt x (lastCoord q), ?_, ?_⟩
    · exact ⟨by simpa using hx, by simpa using hlo, by simpa using hhi⟩
    · rw [coordMap_bandIdx]
      simp only [init_snocPt, lastCoord_snocPt]
      rw [hxeq]
      exact snocPt_init_lastCoord q

/-- The inverse of the active-coordinate chart on a band cell. -/
def bandInv {n e : ℕ} {X : Set (Space n)} (c : ActiveCellChart n e X) :
    Space (e + 1) → Space (n + 1) :=
  fun q => snocPt (c.inv (init q)) (lastCoord q)

/-- Lift an active chart through the band constructor. -/
def band {n e : ℕ} {X : Set (Space n)} {F G : Space n → EReal}
    (c : ActiveCellChart n e X) (hF : ContinuousOn F X) (hG : ContinuousOn G X)
    (hFG : ∀ x ∈ X, F x < G x) :
    ActiveCellChart (n + 1) (e + 1)
      {p : Space (n + 1) | init p ∈ X ∧ F (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < G (init p)} where
  idx := bandIdx c.idx
  idx_injective := injective_bandIdx c.idx_injective
  proj_open := by
    rw [image_band c]
    exact isOpen_ivlCell c.proj_open
      (hF.comp c.inv_continuous c.inv_maps) (hG.comp c.inv_continuous c.inv_maps)
      (fun y hy => hFG _ (c.inv_maps hy))
  inv := bandInv c
  inv_continuous := by
    rw [image_band c]
    let D : Set (Space (e + 1)) := {q | init q ∈ coordMap c.idx '' X ∧
      F (c.inv (init q)) < (lastCoord q : EReal) ∧
      (lastCoord q : EReal) < G (c.inv (init q))}
    change ContinuousOn (bandInv c) D
    have hmap : MapsTo init D (coordMap c.idx '' X) := by
      intro q hq
      exact hq.1
    exact continuous_snocPt.comp_continuousOn
      ((c.inv_continuous.comp continuous_init.continuousOn hmap).prodMk
        continuous_lastCoord.continuousOn)
  inv_maps := by
    intro q hq
    rw [image_band c] at hq
    exact ⟨by simpa [bandInv] using c.inv_maps hq.1,
      by simpa [bandInv] using hq.2.1, by simpa [bandInv] using hq.2.2⟩
  inv_left := by
    intro p hp
    change snocPt (c.inv (init (coordMap (bandIdx c.idx) p)))
      (lastCoord (coordMap (bandIdx c.idx) p)) = p
    rw [coordMap_bandIdx]
    simp only [init_snocPt, lastCoord_snocPt]
    rw [c.inv_left (init p) hp.1]
    exact snocPt_init_lastCoord p
  inv_right := by
    intro q hq
    rw [image_band c] at hq
    change coordMap (bandIdx c.idx) (snocPt (c.inv (init q)) (lastCoord q)) = q
    rw [coordMap_bandIdx]
    simp only [init_snocPt, lastCoord_snocPt]
    rw [c.inv_right (init q) hq.1]
    exact snocPt_init_lastCoord q

/-- Every cell has an active-coordinate chart, by induction on its constructors. -/
def ofCell {S : OMinStructure} {n e : ℕ} {C : Set (Space n)}
    (hC : IsCell S n C e) : Nonempty (ActiveCellChart n e C) := by
  induction hC with
  | point r => exact ⟨point r⟩
  | interval a b hab => exact ⟨interval a b hab⟩
  | graph hX hf hd ih =>
      obtain ⟨c⟩ := ih
      exact ⟨c.graph hf⟩
  | ivl hX hF hG hFd hGd hFG ih =>
      obtain ⟨c⟩ := ih
      exact ⟨c.band hF hG hFG⟩

end ActiveCellChart

/-- Every coordinate restriction is `1`-Lipschitz in the product metrics. -/
theorem lipschitzWith_coordMap {e n : ℕ} (idx : Fin e → Fin n) :
    LipschitzWith 1 (coordMap idx) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist x y (idx i)

/-- The active-coordinate projection of an `e`-cell has positive volume. -/
theorem exists_coordMap_volume_pos_of_isCell {S : OMinStructure} {n e : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C e) :
    ∃ idx : Fin e → Fin n, Function.Injective idx ∧ 0 < volume (coordMap idx '' C) := by
  obtain ⟨c⟩ := ActiveCellChart.ofCell hC
  refine ⟨c.idx, c.idx_injective, c.proj_open.measure_pos volume ?_⟩
  exact (IsCell.nonempty hC).image (coordMap c.idx)

/-- An `e`-cell has nonzero `e`-dimensional Hausdorff measure. -/
theorem H_cell_ne_zero {S : OMinStructure} {n e : ℕ} {C : Set (Space n)}
    (hC : IsCell S n C e) : H n e C ≠ 0 := by
  obtain ⟨idx, hidx, hvol⟩ := exists_coordMap_volume_pos_of_isCell hC
  have hle := H_image_le_of_lipschitzOnWith_general (m := n) (n := e) (j := e)
    (B := C) (lipschitzWith_coordMap idx).lipschitzOnWith
  rw [H_card_eq_volume_proved] at hle
  intro hzero
  simp only [hzero, mul_zero] at hle
  exact (ne_of_gt hvol) (nonpos_iff_eq_zero.mp hle)

/-- The linear map on the Euclidean (`L²`) copy induced by an endomorphism. -/
def orthogonalEndLinear {n : ℕ} (φ : End n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (toMatrix φ).toEuclideanLin

/-- An orthogonal endomorphism preserves the Euclidean inner product. -/
theorem orthogonalEndLinear_inner {n : ℕ} {φ : End n}
    (hφ : φ ∈ orthogonalGroup n) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (orthogonalEndLinear φ x) (orthogonalEndLinear φ y) = inner ℝ x y := by
  have hmat : (toMatrix φ).transpose * toMatrix φ = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hφ
  have h := Matrix.dotProduct_transpose_mulVec (A := toMatrix φ)
    x.ofLp ((toMatrix φ).mulVec y.ofLp)
  rw [Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec] at h
  simpa [orthogonalEndLinear, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h.symm

/-- The linear isometry induced by an orthogonal endomorphism. -/
def orthogonalEndIsometry {n : ℕ} {φ : End n} (hφ : φ ∈ orthogonalGroup n) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (orthogonalEndLinear φ).isometryOfInner (orthogonalEndLinear_inner hφ)

@[simp] theorem ofLp_orthogonalEndIsometry {n : ℕ} {φ : End n}
    (hφ : φ ∈ orthogonalGroup n) (x : Space n) :
    WithLp.ofLp (orthogonalEndIsometry hφ (WithLp.toLp 2 x)) = endApply φ x := by
  simp [orthogonalEndIsometry, orthogonalEndLinear, Matrix.toLpLin_apply, endApply]

/-- Orthogonal endomorphisms preserve every Hausdorff measure. -/
theorem H_endApply_image' {n j : ℕ} {φ : End n} (hφ : φ ∈ orthogonalGroup n)
    (A : Set (Space n)) : H n j (endApply φ '' A) = H n j A := by
  let f := orthogonalEndIsometry hφ
  have hi := Section6Geometry.H_isometry_image (j := j) (s := A) f.isometry
  have himage : WithLp.ofLp '' (f '' (WithLp.toLp 2 '' A)) = endApply φ '' A := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      exact ⟨w, hw, by simpa [f] using ofLp_orthogonalEndIsometry hφ w⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f (WithLp.toLp 2 x), ⟨WithLp.toLp 2 x, ⟨x, hx, rfl⟩, rfl⟩,
        by simpa [f] using ofLp_orthogonalEndIsometry hφ x⟩
  rw [himage] at hi
  exact hi

/-- The exact orthogonal-map case of `DimImageLowerBoundPos`: an orthogonal
image of an `e`-cell still has dimension at least `e`. -/
theorem dimImageLowerBoundPos_orthogonal {S : OMinStructure} {n e : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C e) {φ : End n}
    (hφ : φ ∈ orthogonalGroup n) :
    (e : WithBot ℕ) ≤ dim S n (endApply φ '' C) := by
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact isCell_zero_false (S := S) hC
  have hCdefOn : S.IsDefinableOn C (endApply φ) :=
    lemma_3_8_ii_proof S (isDefinableOn_endApply S φ) (IsCell.nonempty hC)
      (IsCell.definable S hC) (Set.subset_univ C)
  by_cases he0 : e = 0
  · subst e
    exact dimImageLowerBoundPos_index_zero S hn C hC (endApply φ) hCdefOn
      (injective_endApply_of_mem_orthogonalGroup hφ).injOn
  · have hepos : 0 < e := Nat.pos_of_ne_zero he0
    by_contra hlower
    have hlt : dim S n (endApply φ '' C) < (e : WithBot ℕ) := lt_of_not_ge hlower
    have himageDef : S.Definable n (endApply φ '' C) := (lemma_3_8_i_proof S hCdefOn).2
    have hnull : H n e (endApply φ '' C) = 0 :=
      H_eq_zero_of_dim_lt S himageDef hepos (IsCell.index_le hC) hlt
    rw [H_endApply_image' hφ] at hnull
    exact H_cell_ne_zero hC hnull

/-- **Full orthogonal dimension reflection**, in every ambient and target dimension.
No `DimImageLowerBoundPos` hypothesis or cell-decomposition reconstruction is needed. -/
theorem orthogonalDimensionReflection_proved (S : OMinStructure) (n j : ℕ) :
    OrthogonalDimensionReflection S n j := by
  intro A φ hφ hdim
  rw [dim_le_iff]
  intro C e hC hCA
  have hlow : (e : WithBot ℕ) ≤ dim S n (endApply φ '' C) :=
    dimImageLowerBoundPos_orthogonal hC hφ
  have hle : (e : WithBot ℕ) ≤ (j : WithBot ℕ) :=
    hlow.trans ((dim_mono (image_mono hCA)).trans hdim)
  exact_mod_cast hle

end
end CountingOMinimal

#print axioms CountingOMinimal.ActiveCellChart.point
#print axioms CountingOMinimal.ActiveCellChart.interval
#print axioms CountingOMinimal.ActiveCellChart.coordMap_bandIdx
#print axioms CountingOMinimal.ActiveCellChart.graph
#print axioms CountingOMinimal.ActiveCellChart.band
#print axioms CountingOMinimal.H_cell_ne_zero
#print axioms CountingOMinimal.dimImageLowerBoundPos_orthogonal
#print axioms CountingOMinimal.orthogonalDimensionReflection_proved
