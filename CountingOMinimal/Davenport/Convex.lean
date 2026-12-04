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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- An interval is a union of at most one interval. -/
lemma IsUnionOfIntervals.of_ordConnected {S : Set ℝ} (hS : S.OrdConnected) :
    IsUnionOfIntervals 1 S :=
  ⟨fun _ ↦ S, fun _ ↦ hS, (iUnion_const S).symm⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A line parallel to a coordinate axis meets a convex set in an interval. -/
lemma ordConnected_section_of_convex {κ : Type*} [DecidableEq κ] {R : Set (κ → ℝ)}
    (hR : Convex ℝ R) (i : κ) (x : κ → ℝ) : {t : ℝ | update x i t ∈ R}.OrdConnected := by
  refine Convex.ordConnected fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_
  -- `update` is affine in the updated value, so it commutes with the convex combination
  have : a • update x i t₁ + b • update x i t₂ = update x i (a • t₁ + b • t₂) := by
    rw [← update_smul, ← update_smul, ← update_add, ← add_smul, hab, one_smul]
  simpa only [mem_ofPred_eq, this] using hR ht₁ ht₂ ha hb hab

omit [Fintype ι] in
/-- Convex sets satisfy Davenport's condition with `h = 1`. -/
theorem Conditions.of_convex {R : Set (ι → ℝ)} (hR : Convex ℝ R) : Conditions 1 R where
  line S i x := by
    have hS : Convex ℝ (S.restrict '' R) :=
      hR.is_linear_image ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    simpa only [cyl, mem_preimage, restrict_update] using
      IsUnionOfIntervals.of_ordConnected (ordConnected_section_of_convex hS i (S.restrict x))

omit [DecidableEq ι] in
/-- **Davenport's lemma for compact convex sets**: the difference between the number of integer
points and the volume is bounded by the sum of the volumes of the projections on the proper
coordinate subspaces. -/
theorem abs_latticeCount_sub_volume_le_of_convex {R : Set (ι → ℝ)} (hR : IsCompact R)
    (hR' : Convex ℝ R) :
    |(latticeCount R : ℝ) - volume.real R| ≤
      ∑ m ∈ Finset.range (Fintype.card ι), projVolume R m := by
  classical
  simpa using abs_latticeCount_sub_volume_le hR (.of_convex hR')

end Davenport

#print axioms Davenport.abs_latticeCount_sub_volume_le
#print axioms Davenport.abs_latticeCount_sub_volume_le'
#print axioms Davenport.abs_latticeCount_sub_volume_le_sum_finset
#print axioms Davenport.abs_latticeCount_sub_volume_le_of_convex
