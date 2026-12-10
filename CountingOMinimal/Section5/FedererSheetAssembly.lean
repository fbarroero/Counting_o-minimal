/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: assembling the point-Crofton bound over injective charts

The sheet step of Theorem 5.7 (Federer 3.2.27).  A continuous map that is injective on each of
countably many measurable charts has an image that satisfies the constant-form point-Crofton
inequality as soon as the inequality is hereditary on measurable subsets of each chart.

* `pointCroftonUpperENNConst_of_hereditary_injective_image_pieces` — the assembly.  The images
  `f '' Q k` are made pairwise disjoint by `disjointed`, the preimages `Q k ∩ f ⁻¹' D k` are
  measurable sub-charts on which `f` is still injective, and the disjointified multiplicity sum is
  dominated by the multiplicity of the union.

This solves the overlap obstruction that a naive sum over injective pieces has: several pieces may
map onto the same point of the image, and only disjointification of the *images* makes the
multiplicity integrals additive.

Provenance: swarm `smxg6gcoz`, member m6; recompiled and axiom-audited by the coordinator.  Every
declaration prints only [propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.FedererCrofton
import CountingOMinimal.Section5.LipschitzTransport
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

private lemma fiberCount_mono_aux {n : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B)
    (I : Finset (Fin n)) (y : I → ℝ) :
    (fiberCount I A y : ℝ≥0∞) ≤ fiberCount I B y := by
  unfold fiberCount
  gcongr

/-- Finite multiplicity bookkeeping for pairwise-disjoint images.  In
particular, neither measurability of `fiberCount` nor measurability of the sets
`D k` is needed for this inequality. -/
private lemma sum_lintegral_fiberCount_le_aux {n : ℕ} (I : Finset (Fin n))
    (D : ℕ → Set (Space n)) (E : Finset ℕ)
    (hdisj : Set.PairwiseDisjoint (E : Set ℕ) D) :
    ∑ k ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) ≤
      ∫⁻ y : I → ℝ, (fiberCount I (⋃ k ∈ E, D k) y : ℝ≥0∞) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [fiberCount]
  | @insert k E hk ih =>
      have hdisjE : Set.PairwiseDisjoint (E : Set ℕ) D := by
        intro a ha b hb hab
        exact hdisj (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
      have hdisjk : Disjoint (D k) (⋃ l ∈ E, D l) := by
        rw [Set.disjoint_left]
        intro x hxk hx
        obtain ⟨l, hlE, hxl⟩ := mem_iUnion₂.1 hx
        exact Set.disjoint_left.1 (hdisj (Finset.mem_insert_self k E)
          (Finset.mem_insert_of_mem hlE) (by rintro rfl; exact hk hlE)) hxk hxl
      rw [Finset.sum_insert hk]
      calc
        (∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)) +
            ∑ l ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D l) y : ℝ≥0∞)
          ≤ (∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)) +
            ∫⁻ y : I → ℝ, (fiberCount I (⋃ l ∈ E, D l) y : ℝ≥0∞) :=
          add_le_add_right (ih hdisjE) _
        _ ≤ ∫⁻ y : I → ℝ, ((fiberCount I (D k) y : ℝ≥0∞) +
            (fiberCount I (⋃ l ∈ E, D l) y : ℝ≥0∞)) := le_lintegral_add _ _
        _ = ∫⁻ y : I → ℝ, (fiberCount I (D k ∪ ⋃ l ∈ E, D l) y : ℝ≥0∞) := by
          apply lintegral_congr
          intro y
          rw [fiberCount_union hdisjk]
        _ = ∫⁻ y : I → ℝ, (fiberCount I (⋃ l ∈ insert k E, D l) y : ℝ≥0∞) := by
          simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]

/-- Countable multiplicity bookkeeping after disjointification. -/
private lemma tsum_lintegral_fiberCount_le_aux {n : ℕ} (I : Finset (Fin n))
    (D : ℕ → Set (Space n)) (A : Set (Space n))
    (hdisj : Pairwise (Disjoint on D)) (hDA : ∀ k, D k ⊆ A) :
    ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) ≤
      ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun E => ?_
  calc
    ∑ k ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)
      ≤ ∫⁻ y : I → ℝ, (fiberCount I (⋃ k ∈ E, D k) y : ℝ≥0∞) :=
        sum_lintegral_fiberCount_le_aux I D E (hdisj.set_pairwise _)
    _ ≤ ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
      apply lintegral_mono
      intro y
      exact fiberCount_mono_aux (iUnion₂_subset fun k _ => hDA k) I y

/-- **Disjointified-image assembly.**  Let `f` be continuous and injective on
each measurable chart `Q k`.  If the upper point-Crofton bound with constant
`C` is hereditary on measurable subsets of each chart, then it holds for the
whole countable image.

The proof uses the measurable domains
`R k = Q k ∩ f ⁻¹' (disjointed (fun k => f '' Q k) k)`.  Their images are
pairwise disjoint, have union `f '' ⋃ k, Q k`, and remain inside the injective
charts.  Thus the local-to-global multiplicity sum does not require every
coordinate projection to be injective simultaneously. -/
theorem pointCroftonUpperENNConst_of_hereditary_injective_image_pieces
    (C : ℝ≥0∞) {j n : ℕ} {f : Space j → Space n} (hf : Continuous f)
    (Q : ℕ → Set (Space j)) (hQmeas : ∀ k, MeasurableSet (Q k))
    (hQinj : ∀ k, InjOn f (Q k))
    (hpiece : ∀ k {R : Set (Space j)}, MeasurableSet R → R ⊆ Q k →
      PointCroftonUpperENNConst C j (f '' R)) :
    PointCroftonUpperENNConst C j (f '' ⋃ k, Q k) := by
  let P : ℕ → Set (Space n) := fun k => f '' Q k
  have hPmeas : ∀ k, MeasurableSet (P k) := fun k =>
    (hQmeas k).image_of_continuousOn_injOn hf.continuousOn (hQinj k)
  let D : ℕ → Set (Space n) := disjointed P
  have hDmeas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hPmeas
  have hDP : ∀ k, D k ⊆ P k := fun k => disjointed_subset P k
  let R : ℕ → Set (Space j) := fun k => Q k ∩ f ⁻¹' D k
  have hRmeas : ∀ k, MeasurableSet (R k) := fun k =>
    (hQmeas k).inter (hf.measurable (hDmeas k))
  have hRQ : ∀ k, R k ⊆ Q k := fun k => inter_subset_left
  have hDR : ∀ k, f '' R k = D k := by
    intro k
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hxQ, hxD⟩, rfl⟩
      exact hxD
    · intro z hz
      obtain ⟨x, hxQ, rfl⟩ := hDP k hz
      exact ⟨x, ⟨hxQ, hz⟩, rfl⟩
  have himage : f '' (⋃ k, Q k) = ⋃ k, D k := by
    rw [image_iUnion, ← iUnion_disjointed]
  have hcount : PointCroftonUpperENNConst C j (⋃ k, D k) := by
    unfold PointCroftonUpperENNConst
    calc
      H n j (⋃ k, D k) = ∑' k, H n j (D k) :=
        measure_iUnion (disjoint_disjointed P) hDmeas
      _ ≤ ∑' k, C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [← hDR k]
        exact hpiece k (hRmeas k) (hRQ k)
      _ = C * ∑' k, ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := ENNReal.tsum_mul_left
      _ = C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      _ ≤ C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I (⋃ k, D k) y : ℝ≥0∞) := by
        gcongr with I hI
        exact tsum_lintegral_fiberCount_le_aux I D (⋃ k, D k)
          (disjoint_disjointed P) (fun k => subset_iUnion D k)
  rwa [← himage] at hcount

#print axioms pointCroftonUpperENNConst_of_hereditary_injective_image_pieces

end
end CountingOMinimal.CroftonFiniteness
