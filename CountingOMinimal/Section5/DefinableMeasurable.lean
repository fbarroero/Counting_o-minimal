/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §3/§5: every definable set is Borel measurable — and the Crofton interfaces it licenses

Paper context: §3 (cell decomposition) and §5 (Proposition 5.6, the Crofton reduction).

The main structural fact, useful well beyond the Crofton work:

* `IsCell.measurableSet` — every cell is Borel measurable (constructor induction; the defining maps
  are continuous on cells, so each cell is a relative open/closed piece);
* **`OMinStructure.measurableSet_of_definable`** — every `S`-definable set, in every coordinate
  dimension, is Borel measurable (adapted finite cell decomposition plus the cell case).

This is exactly the property that excludes the Vitali witness which refutes the unrestricted Crofton
bound (`Extras/Counterexamples/Section5/CroftonCounterexample.lean`), so it is the structural reason the definability
restriction in `Extras/Supplements/Section5/MinimalCrofton.lean` is essential rather than cosmetic.

Repaired Crofton interfaces, each proved sufficient for the `d = 2` capstone:

* `MeasurableCoordinateComponentProjectionBound S` — the inequality for measurable sets;
* `DefinableCoordinateComponentProjectionBound S` — the minimal one the application needs, since by
  the theorem above it is implied by the measurable form for definable sets;
* the chains `H_ne_top_of_definableCoordinateComponentProjectionBound`,
  `boundedCellTwoExactMeasureFinite_of_definableCoordinateComponentProjectionBound` and
  `proposition_5_6_dimension_two_of_definableCoordinateComponentProjectionBound` (and the measurable
  versions).

Provenance: swarm `smxfw6llt`, member m2; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.CroftonFiniteness

namespace CountingOMinimal

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

lemma measurableSet_inter_preimage_closed_of_continuousOn
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {s : Set α} {f : α → β} {t : Set β}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) (ht : IsClosed t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  obtain ⟨u, hu, heq⟩ := continuousOn_iff_isClosed.1 hf t ht
  have heq' : s ∩ f ⁻¹' t = u ∩ s := by
    simpa only [Set.inter_comm] using heq
  rw [heq']
  exact hu.measurableSet.inter hs

lemma measurableSet_inter_preimage_open_of_continuousOn
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {s : Set α} {f : α → β} {t : Set β}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) (ht : IsOpen t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  obtain ⟨u, hu, heq⟩ := continuousOn_iff'.1 hf t ht
  have heq' : s ∩ f ⁻¹' t = u ∩ s := by
    simpa only [Set.inter_comm] using heq
  rw [heq']
  exact hu.measurableSet.inter hs

/-- Cells are Borel measurable. -/
theorem IsCell.measurableSet {S : OMinStructure} {n : ℕ} {C : Set (Space n)} {d : ℕ}
    (hC : IsCell S n C d) : MeasurableSet C := by
  induction hC with
  | point r =>
      change MeasurableSet {x : Space 1 | x 0 = r}
      have h : MeasurableSet ((fun x : Space 1 => x 0) ⁻¹' {r}) :=
        (continuous_apply (0 : Fin 1)).measurable (measurableSet_singleton r)
      exact h
  | @interval a b hab =>
      let q : Space 1 → EReal := fun x => (x 0 : EReal)
      have hq : Continuous q := continuous_coe_real_ereal.comp (continuous_apply 0)
      change MeasurableSet {x : Space 1 | a < q x ∧ q x < b}
      have h₁ : MeasurableSet (q ⁻¹' Ioi a) := hq.measurable isOpen_Ioi.measurableSet
      have h₂ : MeasurableSet (q ⁻¹' Iio b) := hq.measurable isOpen_Iio.measurableSet
      exact h₁.inter h₂
  | @graph n X d f hX hf hd ih =>
      let B : Set (Space (n + 1)) := init ⁻¹' X
      let F : Space (n + 1) → ℝ × ℝ := fun p => (lastCoord p, f (init p))
      have hB : MeasurableSet B := continuous_init.measurable ih
      have hF : ContinuousOn F B := by
        apply ContinuousOn.prodMk continuous_lastCoord.continuousOn
        exact hf.comp continuous_init.continuousOn (fun _ hp => hp)
      have hm : MeasurableSet (B ∩ F ⁻¹' diagonal ℝ) :=
        measurableSet_inter_preimage_closed_of_continuousOn hB hF isClosed_diagonal
      convert hm using 1
      ext p
      simp only [B, F, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
        diagonal, Prod.ext_iff]
  | @ivl n X d f g hX hf hg hfd hgd hfg ih =>
      let B : Set (Space (n + 1)) := init ⁻¹' X
      let F : Space (n + 1) → EReal × EReal :=
        fun p => (f (init p), (lastCoord p : EReal))
      let G : Space (n + 1) → EReal × EReal :=
        fun p => ((lastCoord p : EReal), g (init p))
      have hB : MeasurableSet B := continuous_init.measurable ih
      have hF : ContinuousOn F B := by
        apply ContinuousOn.prodMk _ continuous_lastCoord_ereal.continuousOn
        exact hf.comp continuous_init.continuousOn (fun _ hp => hp)
      have hG : ContinuousOn G B := by
        apply ContinuousOn.prodMk continuous_lastCoord_ereal.continuousOn
        exact hg.comp continuous_init.continuousOn (fun _ hp => hp)
      have hmF : MeasurableSet (B ∩ F ⁻¹' {q : EReal × EReal | q.1 < q.2}) :=
        measurableSet_inter_preimage_open_of_continuousOn hB hF
          (isOpen_lt continuous_fst continuous_snd)
      have hmG : MeasurableSet (B ∩ G ⁻¹' {q : EReal × EReal | q.1 < q.2}) :=
        measurableSet_inter_preimage_open_of_continuousOn hB hG
          (isOpen_lt continuous_fst continuous_snd)
      have hm := hmF.inter hmG
      convert hm using 1
      ext p
      simp only [B, F, G, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
      tauto

/-- Any subset of a zero-dimensional coordinate space is measurable. -/
lemma measurableSet_space_zero (A : Set (Space 0)) : MeasurableSet A := by
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
  · exact MeasurableSet.empty
  · have hA : A = Set.univ := Set.eq_univ_of_forall fun y => by
      rwa [Subsingleton.elim y x]
    rw [hA]
    exact MeasurableSet.univ

/-- Every definable set is Borel measurable, via the unconditional finite
adapted cell decomposition. -/
theorem OMinStructure.measurableSet_of_definable (S : OMinStructure)
    {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A) : MeasurableSet A := by
  classical
  cases n with
  | zero => exact measurableSet_space_zero A
  | succ n =>
      obtain ⟨D, hcell, hdisj, hcover, hpart⟩ :=
        cellDecomposition_pos_unconditional (S := S) (n + 1) (by omega) A hA
      let D' : Finset (Set (Space (n + 1))) := D.filter (fun C => C ⊆ A)
      have hAeq : A = ⋃ C ∈ (D' : Set (Set (Space (n + 1)))), C := by
        ext x
        constructor
        · intro hxA
          obtain ⟨C, hCD, hxC⟩ := hcover x
          have hCA : C ⊆ A := by
            rcases hpart C hCD with h | h
            · exact h
            · exact absurd hxA (Set.disjoint_left.1 h hxC)
          refine Set.mem_biUnion ?_ hxC
          exact Finset.mem_filter.2 ⟨hCD, hCA⟩
        · intro hx
          obtain ⟨C, hxC⟩ := Set.mem_iUnion.1 hx
          obtain ⟨hCD', hxC⟩ := Set.mem_iUnion.1 hxC
          have hCD : C ∈ D' := by simpa using hCD'
          have hCA : C ⊆ A := (Finset.mem_filter.1 hCD).2
          exact hCA hxC
      rw [hAeq]
      exact MeasurableSet.biUnion D'.countable_toSet fun C hC => by
        have hCD : C ∈ D' := by simpa using hC
        obtain ⟨d, hd⟩ := hcell C (Finset.mem_filter.1 hCD).1
        exact hd.measurableSet

namespace CroftonFiniteness

/-- Coordinate Crofton with the measurability hypothesis exposed.  The unmodified
version without `MeasurableSet A` is refuted by the Vitali-square example. -/
def MeasurableCoordinateComponentProjectionBound : Prop :=
  ∀ {n : ℕ} (A : Set (Space n)), IsJRectifiableModuloNull A 2 → MeasurableSet A →
    H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y

/-- Coordinate Crofton restricted to definable sets.  This is the smallest
interface needed by the present `d = 2` capstone; the rectification pieces in
the ambient definition are not restricted. -/
def DefinableCoordinateComponentProjectionBound : Prop :=
  ∀ (S : OMinStructure) {n : ℕ} (A : Set (Space n)), S.Definable n A →
    IsJRectifiableModuloNull A 2 →
      H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y

/-- The measurable-set version implies the definable-only interface. -/
theorem DefinableCoordinateComponentProjectionBound_of_measurable
    (hcrofton : MeasurableCoordinateComponentProjectionBound) :
    DefinableCoordinateComponentProjectionBound := by
  intro S n A hdef hrect
  exact hcrofton A hrect (S.measurableSet_of_definable hdef)

/-- Exact-measure finiteness of bounded definable sets from the definable-only
coordinate inequality. -/
theorem H_ne_top_of_definableCoordinateComponentProjectionBound
    (hcrofton : DefinableCoordinateComponentProjectionBound) (S : OMinStructure)
    {n : ℕ} (hn : 0 < n) {A : Set (Space n)} (hA : S.Definable n A)
    (hbdd : IsBounded A) (hrect : IsJRectifiableModuloNull A 2) : H n 2 A ≠ ⊤ := by
  exact ne_top_of_le_ne_top (coordinateMultiplicitySum_ne_top S hn hA hbdd)
    (hcrofton S A hA hrect)

/-- The graph-cell case for the definable-only inequality. -/
theorem boundedGraphCellTwoExactMeasureFinite_of_definableCoordinateComponentProjectionBound
    (hcrofton : DefinableCoordinateComponentProjectionBound) (S : OMinStructure) :
    BoundedGraphCellTwoExactMeasureFinite S := by
  intro n X F hX hFc hFd hbdd
  apply H_ne_top_of_definableCoordinateComponentProjectionBound hcrofton S (n := n + 1)
    (by omega) hFd hbdd
  exact isJRectifiableModuloNull_cell_two S (IsCell.graph hX hFc hFd)

/-- All bounded two-cells have finite exact-dimensional measure assuming the
definable-only coordinate inequality. -/
theorem boundedCellTwoExactMeasureFinite_of_definableCoordinateComponentProjectionBound
    (hcrofton : DefinableCoordinateComponentProjectionBound) (S : OMinStructure) :
    BoundedCellTwoExactMeasureFinite S :=
  boundedCellTwoExactMeasureFinite_of_graph S
    (boundedGraphCellTwoExactMeasureFinite_of_definableCoordinateComponentProjectionBound
      hcrofton S)

/-- Proposition 5.6 at dimension two from the definable-only coordinate
inequality. -/
theorem proposition_5_6_dimension_two_of_definableCoordinateComponentProjectionBound
    (hcrofton : DefinableCoordinateComponentProjectionBound) (S : OMinStructure)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : IsBounded A) (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_dimension_two_of_cellMeasureFinite S
    (boundedCellTwoExactMeasureFinite_of_definableCoordinateComponentProjectionBound
      hcrofton S)
    hdef hbdd hdim

/-- The repaired coordinate inequality is sufficient for exact-measure
finiteness of every bounded definable set rectifiable modulo null sets. -/
theorem H_ne_top_of_measurableCoordinateComponentProjectionBound
    (hcrofton : MeasurableCoordinateComponentProjectionBound) (S : OMinStructure)
    {n : ℕ} (hn : 0 < n) {A : Set (Space n)} (hA : S.Definable n A)
    (hbdd : IsBounded A) (hrect : IsJRectifiableModuloNull A 2) : H n 2 A ≠ ⊤ := by
  exact ne_top_of_le_ne_top (coordinateMultiplicitySum_ne_top S hn hA hbdd)
    (hcrofton A hrect (S.measurableSet_of_definable hA))

/-- The graph-cell input needed by the existing assembly follows from the
repaired measurable coordinate inequality. -/
theorem boundedGraphCellTwoExactMeasureFinite_of_measurableCoordinateComponentProjectionBound
    (hcrofton : MeasurableCoordinateComponentProjectionBound) (S : OMinStructure) :
    BoundedGraphCellTwoExactMeasureFinite S := by
  intro n X F hX hFc hFd hbdd
  apply H_ne_top_of_measurableCoordinateComponentProjectionBound hcrofton S (n := n + 1)
    (by omega) hFd hbdd
  exact isJRectifiableModuloNull_cell_two S (IsCell.graph hX hFc hFd)

/-- Consequently all bounded two-cells have finite exact-dimensional measure. -/
theorem boundedCellTwoExactMeasureFinite_of_measurableCoordinateComponentProjectionBound
    (hcrofton : MeasurableCoordinateComponentProjectionBound) (S : OMinStructure) :
    BoundedCellTwoExactMeasureFinite S :=
  boundedCellTwoExactMeasureFinite_of_graph S
    (boundedGraphCellTwoExactMeasureFinite_of_measurableCoordinateComponentProjectionBound
      hcrofton S)

/-- Proposition 5.6 at dimension two follows from the repaired measurable-set
coordinate Crofton inequality alone. -/
theorem proposition_5_6_dimension_two_of_measurableCoordinateComponentProjectionBound
    (hcrofton : MeasurableCoordinateComponentProjectionBound) (S : OMinStructure)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : IsBounded A) (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_dimension_two_of_cellMeasureFinite S
    (boundedCellTwoExactMeasureFinite_of_measurableCoordinateComponentProjectionBound
      hcrofton S)
    hdef hbdd hdim

#print axioms MeasurableCoordinateComponentProjectionBound
#print axioms DefinableCoordinateComponentProjectionBound_of_measurable
#print axioms H_ne_top_of_definableCoordinateComponentProjectionBound
#print axioms boundedCellTwoExactMeasureFinite_of_definableCoordinateComponentProjectionBound
#print axioms proposition_5_6_dimension_two_of_definableCoordinateComponentProjectionBound
#print axioms H_ne_top_of_measurableCoordinateComponentProjectionBound
#print axioms boundedCellTwoExactMeasureFinite_of_measurableCoordinateComponentProjectionBound
#print axioms proposition_5_6_dimension_two_of_measurableCoordinateComponentProjectionBound

end CroftonFiniteness

#print axioms IsCell.measurableSet
#print axioms OMinStructure.measurableSet_of_definable

end
end CountingOMinimal
