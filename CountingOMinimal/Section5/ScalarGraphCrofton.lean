/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.GraphOnlyReduction
import CountingOMinimal.Section5.CellPointCrofton

/-!
# §5: the cell-level point Crofton bound reduces to scalar graph cells

`Section5/CellPointCrofton.lean` reduces Lemma 5.8 to `CellPointCroftonUpperENN`: the `ℝ≥0∞`
point-Crofton bound for an arbitrary cell of positive proper index.  This file sharpens that residual
to the **scalar graph cells** alone:

* `ScalarGraphCellPointCroftonUpperENN S` — the bound only for `graphOver X f` with `X` a cell of
  index `j ≥ 1` and `f` continuous on `X`; no arbitrary cell and no band case;
* `pointCroftonUpperENN_permIso`, and `restrict_permIso_map`, `fiberCount_permIso_map`,
  `lintegral_fiberCount_permIso_map`, `sum_lintegral_fiberCount` — the point-Crofton sum is invariant
  under a coordinate permutation;
* `cellPointCroftonUpperENN_of_scalarGraphCell` — every cell reduces to a scalar graph cell, using
  `Section5/GraphOnlyReduction.lean`'s `graphUpToPerm_of_isCell_of_index_lt` (bands are eliminated);
* `lemma_5_8_of_scalarGraphCellPointCroftonUpperENN` — Lemma 5.8 from the graph-cell fragment.

What is not proved: the fragment itself.  (Note: Lemma 5.8 in the paper's bounded-family form is
already a theorem, `Section5/GeneralCrofton.lean`'s `lemma_5_8_unconditional`; this reduction targets
the stronger unbounded-cell form needed by the §5 statement layer.)
-/

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

open CountingOMinimal.PlanarGraphAssembly

/-- Reindexing the parametrizing coordinates commutes with restriction after
an ambient coordinate permutation. -/
lemma restrict_permIso_map {n : ℕ} (σ : Equiv.Perm (Fin n))
    (I : Finset (Fin n)) (x : Space n) :
    (I.map σ.toEmbedding).restrict (permIso σ x) =
      MeasurableEquiv.piCongrLeft (fun _ : ↥(I.map σ.toEmbedding) => ℝ)
        (Finset.equivMap σ.toEmbedding I) (I.restrict x) := by
  funext k
  obtain ⟨i, rfl⟩ := (Finset.equivMap σ.toEmbedding I).surjective k
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp [MCellGeneral.permIso_apply_general, Finset.equivMap]

/-- Point multiplicities are transported exactly by an ambient coordinate
permutation, with the projected coordinates reindexed by the same permutation. -/
lemma fiberCount_permIso_map {n : ℕ} (σ : Equiv.Perm (Fin n))
    (I : Finset (Fin n)) (A : Set (Space n)) (y : I → ℝ) :
    fiberCount (I.map σ.toEmbedding) (permIso σ '' A)
        (MeasurableEquiv.piCongrLeft (fun _ : ↥(I.map σ.toEmbedding) => ℝ)
          (Finset.equivMap σ.toEmbedding I) y) = fiberCount I A y := by
  unfold fiberCount
  have hset :
      (permIso σ '' A) ∩ {z | (I.map σ.toEmbedding).restrict z =
        MeasurableEquiv.piCongrLeft (fun _ : ↥(I.map σ.toEmbedding) => ℝ)
          (Finset.equivMap σ.toEmbedding I) y} =
      permIso σ '' (A ∩ {x | I.restrict x = y}) := by
    ext z
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hzy⟩
      refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
      apply (MeasurableEquiv.piCongrLeft (fun _ : ↥(I.map σ.toEmbedding) => ℝ)
        (Finset.equivMap σ.toEmbedding I)).injective
      rw [← restrict_permIso_map]
      exact hzy
    · rintro ⟨x, ⟨hxA, hxy⟩, rfl⟩
      refine ⟨⟨x, hxA, rfl⟩, ?_⟩
      change (I.map σ.toEmbedding).restrict (permIso σ x) = _
      rw [restrict_permIso_map, show I.restrict x = y from hxy]
  rw [hset, ((permIso σ).injective.injOn).encard_image]

/-- The coordinate point-multiplicity integral is invariant under a
permutation of ambient coordinates. -/
lemma lintegral_fiberCount_permIso_map {n : ℕ} (σ : Equiv.Perm (Fin n))
    (I : Finset (Fin n)) (A : Set (Space n)) :
    (∫⁻ y : ↥(I.map σ.toEmbedding) → ℝ,
        (fiberCount (I.map σ.toEmbedding) (permIso σ '' A) y : ℝ≥0∞)) =
      ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
  classical
  let e : I ≃ ↥(I.map σ.toEmbedding) := Finset.equivMap σ.toEmbedding I
  let E : (I → ℝ) ≃ᵐ (↥(I.map σ.toEmbedding) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥(I.map σ.toEmbedding) => ℝ) e
  have hpres : MeasurePreserving E := by
    exact volume_measurePreserving_piCongrLeft
      (fun _ : ↥(I.map σ.toEmbedding) => ℝ) e
  calc
    (∫⁻ y : ↥(I.map σ.toEmbedding) → ℝ,
        (fiberCount (I.map σ.toEmbedding) (permIso σ '' A) y : ℝ≥0∞)) =
      ∫⁻ y : I → ℝ,
        (fiberCount (I.map σ.toEmbedding) (permIso σ '' A) (E y) : ℝ≥0∞) :=
      hpres.lintegral_map_equiv _ E
    _ = ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
      apply lintegral_congr
      intro y
      exact congrArg (fun k : ℕ∞ => (k : ℝ≥0∞))
        (fiberCount_permIso_map σ I A y)

/-- The full sum over `j`-element coordinate sets is permutation invariant. -/
lemma sum_lintegral_fiberCount_permIso {n j : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Set (Space n)) :
    (∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : J → ℝ, (fiberCount J (permIso σ '' A) y : ℝ≥0∞)) =
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
  classical
  symm
  apply Finset.sum_bij (fun I _ => I.map σ.toEmbedding)
  · intro I hI
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_map, (Finset.mem_powersetCard.mp hI).2]⟩
  · intro I _ I' _ hII'
    exact Finset.map_injective σ.toEmbedding hII'
  · intro J hJ
    refine ⟨J.map σ.symm.toEmbedding, ?_, ?_⟩
    · apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_map, (Finset.mem_powersetCard.mp hJ).2]⟩
    · ext x
      simp
  · intro I _
    exact (lintegral_fiberCount_permIso_map σ I A).symm

/-- `PointCroftonUpperENN` is invariant under every ambient coordinate
permutation. -/
theorem pointCroftonUpperENN_permIso {n j : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Set (Space n)) :
    PointCroftonUpperENN j (permIso σ '' A) ↔ PointCroftonUpperENN j A := by
  unfold PointCroftonUpperENN
  rw [H_permIso_image, sum_lintegral_fiberCount_permIso]

/-- The graph-cell fragment of point Crofton: only scalar graphs over cells of
exactly the same positive index are required. There is no boundedness or
Hausdorff-measure hypothesis. -/
def ScalarGraphCellPointCroftonUpperENN (S : OMinStructure) : Prop :=
  ∀ {n j : ℕ} {X : Set (Space n)} {f : Space n → ℝ},
    IsCell S n X j → 1 ≤ j → ContinuousOn f X →
      PointCroftonUpperENN j (PlanarGraphAssembly.graphOver X f)

/-- Every proper positive-index cell is, after a coordinate permutation, a
scalar graph over an extended parameter cell of the same index. Hence the
graph-cell fragment implies the full cell-level point-Crofton statement. -/
theorem cellPointCroftonUpperENN_of_scalarGraphCell
    (S : OMinStructure) (hgraph : ScalarGraphCellPointCroftonUpperENN S) :
    CellPointCroftonUpperENN S := by
  intro n j C hC hj hjn
  cases n with
  | zero => omega
  | succ m =>
      obtain ⟨X, f, σ, hX, hf, hrep⟩ :=
        graphUpToPerm_of_isCell_of_index_lt hC hjn
      have hXcell : IsCell S m X j := hX.isCell_of_pos (by omega)
      have hG : PointCroftonUpperENN j (PlanarGraphAssembly.graphOver X f) :=
        hgraph hXcell hj hf
      have hCrep : permIso σ.symm '' PlanarGraphAssembly.graphOver X f = C := by
        rw [← hrep, image_image]
        simp only [permIso_symm_left]
        exact Set.image_id C
      rw [← hCrep]
      exact (pointCroftonUpperENN_permIso σ.symm _).mpr hG

/-- Lemma 5.8 is reduced to point Crofton for scalar graph cells. -/
theorem lemma_5_8_of_scalarGraphCellPointCroftonUpperENN
    {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ))
    (hgraph : ScalarGraphCellPointCroftonUpperENN S) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) :=
  lemma_5_8_of_cellPointCroftonUpperENN S
    (cellPointCroftonUpperENN_of_scalarGraphCell S hgraph) Z hZ j hj hbdd hdim

#print axioms restrict_permIso_map
#print axioms fiberCount_permIso_map
#print axioms lintegral_fiberCount_permIso_map
#print axioms sum_lintegral_fiberCount_permIso
#print axioms pointCroftonUpperENN_permIso
#print axioms cellPointCroftonUpperENN_of_scalarGraphCell
#print axioms lemma_5_8_of_scalarGraphCellPointCroftonUpperENN

end
end CountingOMinimal.CroftonFiniteness
