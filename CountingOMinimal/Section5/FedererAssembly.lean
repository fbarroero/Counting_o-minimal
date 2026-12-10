/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the countable disjoint assembly of the point-Crofton bound

The measure-theoretic back end of Theorem 5.7 (Federer 3.2.27) — no geometry here.

* `fiberCount_iUnion` — the multiplicity `N(π_I | ·, y)` is *exactly* additive over a pairwise
  disjoint indexed union (an identity of extended cardinalities, before any integral);
* `sum_lintegral_fiberCount_le_iUnion`, `tsum_lintegral_fiberCount_le_iUnion` — the corresponding
  integral estimate, in the direction needed for an upper bound and with no measurability
  hypothesis: finite sums use `le_lintegral_add`, the countable case is the supremum of its finite
  subsums;
* `pointCroftonUpperENNConst_iUnion` — a countable disjoint union of sets satisfying the
  constant-form point-Crofton inequality satisfies it with the *same* constant.

Provenance: swarm `smxg6gcoz`, member m7; recompiled and axiom-audited by the coordinator.  Every
declaration prints only [propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.FedererCrofton

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Actual coordinate-fibre multiplicity is additive over every pairwise-disjoint indexed union.
No measurability or countability of the index type is needed: this is an identity of cardinal
numbers, before any integral is taken. -/
theorem fiberCount_iUnion {ι : Type*} {n : ℕ} {A : ι → Set (Space n)}
    (hA : Pairwise (Disjoint on A)) (I : Finset (Fin n)) (y : ↥(I : Finset (Fin n)) → ℝ) :
    (fiberCount I (⋃ i, A i) y : ℝ≥0∞) =
      ∑' i, (fiberCount I (A i) y : ℝ≥0∞) := by
  let F : ι → Set (Space n) := fun i => A i ∩ {x | I.restrict x = y}
  have hF : Set.univ.PairwiseDisjoint F := by
    intro i _ j _ hij
    exact (hA hij).mono inter_subset_left inter_subset_left
  have hunion : (⋃ i, A i) ∩ {x | I.restrict x = y} = ⋃ i, F i := by
    ext x
    constructor
    · rintro ⟨hx, hxy⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨i, hxi, hxy⟩
    · intro hx
      obtain ⟨i, hxi, hxy⟩ := mem_iUnion.1 hx
      exact ⟨mem_iUnion.2 ⟨i, hxi⟩, hxy⟩
  simp only [fiberCount]
  change ((((⋃ i, A i) ∩ {x | I.restrict x = y}).encard : ENat) : ℝ≥0∞) = _
  rw [hunion, ← ENNReal.tsum_set_one,
    tsum_iUnion (f := fun _ : Space n => (1 : ℝ≥0∞)) hF]
  simp only [ENNReal.tsum_set_one, F]

/-- Finite sums of multiplicity integrals over pairwise-disjoint pieces are bounded by the
multiplicity integral of their union.  The proof uses only `le_lintegral_add`; in particular no
measurability of the pieces or multiplicities is required. -/
theorem sum_lintegral_fiberCount_le_iUnion {ι : Type*} {n : ℕ} (I : Finset (Fin n))
    (A : ι → Set (Space n)) (E : Finset ι)
    (hA : Set.PairwiseDisjoint (E : Set ι) A) :
    ∑ i ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (A i) y : ℝ≥0∞) ≤
      ∫⁻ y : I → ℝ, (fiberCount I (⋃ i ∈ E, A i) y : ℝ≥0∞) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [fiberCount]
  | @insert i E hi ih =>
      have hAE : Set.PairwiseDisjoint (E : Set ι) A := by
        intro a ha b hb hab
        exact hA (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
      have hdisj : Disjoint (A i) (⋃ j ∈ E, A j) := by
        rw [Set.disjoint_left]
        intro x hxi hx
        obtain ⟨j, hjE, hxj⟩ := mem_iUnion₂.1 hx
        exact Set.disjoint_left.1 (hA (Finset.mem_insert_self i E)
          (Finset.mem_insert_of_mem hjE) (by rintro rfl; exact hi hjE)) hxi hxj
      rw [Finset.sum_insert hi]
      calc
        (∫⁻ y : I → ℝ, (fiberCount I (A i) y : ℝ≥0∞)) +
            ∑ j ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (A j) y : ℝ≥0∞)
          ≤ (∫⁻ y : I → ℝ, (fiberCount I (A i) y : ℝ≥0∞)) +
            ∫⁻ y : I → ℝ, (fiberCount I (⋃ j ∈ E, A j) y : ℝ≥0∞) :=
          add_le_add_right (ih hAE) _
        _ ≤ ∫⁻ y : I → ℝ, ((fiberCount I (A i) y : ℝ≥0∞) +
            (fiberCount I (⋃ j ∈ E, A j) y : ℝ≥0∞)) := le_lintegral_add _ _
        _ = ∫⁻ y : I → ℝ, (fiberCount I (A i ∪ ⋃ j ∈ E, A j) y : ℝ≥0∞) := by
          apply lintegral_congr
          intro y
          rw [fiberCount_union hdisj]
        _ = ∫⁻ y : I → ℝ, (fiberCount I (⋃ j ∈ insert i E, A j) y : ℝ≥0∞) := by
          simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]

/-- Countable sums of multiplicity integrals over pairwise-disjoint pieces are bounded by the
multiplicity integral of the union.  This is the supremum of the finite-sum estimate, not an
application of `lintegral_tsum`, so it needs no measurability hypothesis. -/
theorem tsum_lintegral_fiberCount_le_iUnion {ι : Type*} [Countable ι] {n : ℕ}
    (I : Finset (Fin n)) (A : ι → Set (Space n)) (hA : Pairwise (Disjoint on A)) :
    ∑' i, ∫⁻ y : I → ℝ, (fiberCount I (A i) y : ℝ≥0∞) ≤
      ∫⁻ y : I → ℝ, (fiberCount I (⋃ i, A i) y : ℝ≥0∞) := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun E => ?_
  apply (sum_lintegral_fiberCount_le_iUnion I A E (hA.set_pairwise _)).trans
  apply lintegral_mono
  intro y
  unfold fiberCount
  apply ENat.toENNReal_mono
  apply Set.encard_mono
  intro x hx
  refine ⟨?_, hx.2⟩
  obtain ⟨i, _hiE, hxi⟩ := mem_iUnion₂.1 hx.1
  exact mem_iUnion.2 ⟨i, hxi⟩

/-- **Countable disjoint assembly for one rectifiable image, or for its linearisation pieces.**

If every piece has the same constant-form upper Crofton bound, then their union has the bound
with exactly the same constant.  Neither the pieces nor their multiplicity functions are assumed
measurable. -/
theorem pointCroftonUpperENNConst_iUnion
    {ι : Type*} [Countable ι] {n j : ℕ} {C : ℝ≥0∞} {A : ι → Set (Space n)}
    (hA : Pairwise (Disjoint on A))
    (hpiece : ∀ i, PointCroftonUpperENNConst C j (A i)) :
    PointCroftonUpperENNConst C j (⋃ i, A i) := by
  unfold PointCroftonUpperENNConst at hpiece ⊢
  calc
    H n j (⋃ i, A i) ≤ ∑' i, H n j (A i) := measure_iUnion_le _
    _ ≤ ∑' i, C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (A i) y : ℝ≥0∞) :=
      tsum_le_tsum hpiece
    _ = C * ∑' i, ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (A i) y : ℝ≥0∞) := ENNReal.tsum_mul_left
    _ = C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∑' i, ∫⁻ y : I → ℝ, (fiberCount I (A i) y : ℝ≥0∞) := by
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    _ ≤ C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (⋃ i, A i) y : ℝ≥0∞) := by
      gcongr with I hI
      exact tsum_lintegral_fiberCount_le_iUnion I A hA

#print axioms fiberCount_iUnion
#print axioms sum_lintegral_fiberCount_le_iUnion
#print axioms tsum_lintegral_fiberCount_le_iUnion
#print axioms pointCroftonUpperENNConst_iUnion

end
end CountingOMinimal.CroftonFiniteness
