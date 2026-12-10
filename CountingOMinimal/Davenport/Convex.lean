/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
module

public import CountingOMinimal.Davenport.Main

/-!
# Davenport's lemma for convex sets

As a sanity check, and a first application, we show that convex sets satisfy Davenport's
condition with `h = 1`.
-/

open MeasureTheory Set Function

@[expose] public section

namespace Davenport

variable {ι : Type*}

/-- An interval is a union of at most one interval. -/
lemma IsUnionOfIntervals.of_ordConnected {S : Set ℝ} (hS : S.OrdConnected) :
    IsUnionOfIntervals 1 S :=
  ⟨fun _ ↦ S, fun _ ↦ hS, (iUnion_const S).symm⟩

/-- A line parallel to a coordinate axis meets a convex set in an interval. -/
lemma ordConnected_lineSection_of_convex {R : Set (ι → ℝ)} (hR : Convex ℝ R) (i : ι)
    (x : ι → ℝ) : (lineSection R i x).OrdConnected := by
  classical
  rw [lineSection_eq_setOf_update]
  refine Convex.ordConnected fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_
  -- `update` is affine in the updated value, so it commutes with the convex combination
  have : a • update x i t₁ + b • update x i t₂ = update x i (a • t₁ + b • t₂) := by
    rw [← update_smul, ← update_smul, ← update_add, ← add_smul, hab, one_smul]
  simpa only [mem_ofPred_eq, this] using hR ht₁ ht₂ ha hb hab

/-- Convex sets satisfy Davenport's condition with `h = 1`. -/
theorem Conditions.of_convex {R : Set (ι → ℝ)} (hR : Convex ℝ R) : Conditions 1 R where
  line S i hi x := by
    have hS : Convex ℝ (S.restrict '' R) :=
      hR.is_linear_image ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    have := IsUnionOfIntervals.of_ordConnected
      (ordConnected_lineSection_of_convex hS ⟨i, hi⟩ (S.restrict x))
    rw [← lineSection_cyl] at this
    exact this

variable [Fintype ι]

/-- **Davenport's lemma for compact convex sets**: the difference between the number of integer
points and the volume is bounded by the sum of the volumes of the projections on the proper
coordinate subspaces. -/
theorem abs_latticeCount_sub_volume_le_of_convex {R : Set (ι → ℝ)} (hR : IsCompact R)
    (hR' : Convex ℝ R) :
    |(latticeCount R : ℝ) - volume.real R| ≤
      ∑ m ∈ Finset.range (Fintype.card ι), projVolume R m := by
  simpa using abs_latticeCount_sub_volume_le hR (.of_convex hR')

end Davenport

#print axioms Davenport.abs_latticeCount_sub_volume_le
#print axioms Davenport.abs_latticeCount_sub_volume_le'
#print axioms Davenport.abs_latticeCount_sub_volume_le_sum_finset
#print axioms Davenport.abs_latticeCount_sub_volume_le_of_convex
