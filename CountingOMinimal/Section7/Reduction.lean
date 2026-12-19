/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section7.Bound
import CountingOMinimal.Section3.Lemma315
import CountingOMinimal.Section5.FrontierNull
import CountingOMinimal.Section2.Foundation

/-!
# Reduction to compact fibres in §7

For each bounded fibre `A`, its closure and frontier are compact. Lemma 3.15
gives definable families of these sets. We compare counts by subadditivity
and use Lemmas 5.3 and 5.4 to control volume and the error term.
-/

noncomputable section

open MeasureTheory Set

namespace CountingOMinimal

/-- A bounded set meets a full-rank lattice in finitely many points. -/
lemma reduction_finite_lattice_inter {n : ℕ} (Λ : Lattice n) {A : Set (Space n)}
    (hA : Bornology.IsBounded A) : (A ∩ Λ.carrier).Finite := by
  rw [Lattice.carrier, ← (IsZLattice.basis Λ.toSubmodule).ofZLatticeBasis_span ℝ]
  exact ZSpan.setFinite_inter _ hA

/-- Monotonicity of lattice counting when the larger set is bounded. -/
lemma reduction_count_mono {n : ℕ} (Λ : Lattice n) {A B : Set (Space n)}
    (hAB : A ⊆ B) (hB : Bornology.IsBounded B) : Λ.count A ≤ Λ.count B := by
  exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ hAB)
    (reduction_finite_lattice_inter Λ hB)

/-- The counting comparison in Section 7.  Note that `A` and `frontier A` need not
be disjoint, so this is proved by subadditivity rather than by an exact sum. -/
lemma reduction_count_closure_bound {n : ℕ} (Λ : Lattice n) {A : Set (Space n)}
    (hA : Bornology.IsBounded A) :
    |(Λ.count A : ℝ) - Λ.count (closure A)| ≤ Λ.count (frontier A) := by
  have hle : (Λ.count A : ℝ) ≤ Λ.count (closure A) := by
    exact_mod_cast reduction_count_mono Λ subset_closure hA.closure
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), sub_le_iff_le_add, add_comm]
  suffices Λ.count (closure A) ≤ Λ.count A + Λ.count (frontier A) by exact_mod_cast this
  unfold Lattice.count
  rw [closure_eq_self_union_frontier, Set.union_inter_distrib_right]
  exact Set.ncard_union_le _ _

/-- A frontier lies in the closure, even when it is disjoint from the set. -/
lemma reduction_V_frontier_le_closure {n : ℕ} {A : Set (Space n)}
    (hA : Bornology.IsBounded A) (j : ℕ) :
    V n (frontier A) j ≤ V n (closure A) j :=
  V_mono frontier_subset_closure hA.closure j

/-- The projected-volume comparison for a bounded definable set. -/
lemma reduction_V_frontier_le (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hdef : S.Definable n A) (hA : Bornology.IsBounded A) (j : ℕ) :
    V n (frontier A) j ≤ V n A j := by
  calc
    V n (frontier A) j ≤ V n (closure A) j := reduction_V_frontier_le_closure hA j
    _ = V n A j := (V_eq_V_closure_of_definable S hdef hA j).symm

@[simp] lemma reduction_fiber_clFamily {m n : ℕ} (Z : Set (Space (m + n)))
    (T : Space m) : fiber (clFamily Z) T = closure (fiber Z T) := by
  ext x
  simp [fiber, clFamily]

@[simp] lemma reduction_fiber_bdFamily {m n : ℕ} (Z : Set (Space (m + n)))
    (T : Space m) : fiber (bdFamily Z) T = frontier (fiber Z T) := by
  ext x
  simp [fiber, bdFamily]

/-- Lemma 5.4 preserves the full error term under closure. -/
theorem mainSum_closure (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hdef : S.Definable n A) (hA : Bornology.IsBounded A) (Λ : Lattice n) :
    mainSum Λ (closure A) = mainSum Λ A :=
  Finset.sum_congr rfl fun i _ =>
    congrArg (· / Λ.lambdaProd i) (V_eq_V_closure_of_definable S hdef hA i.val).symm

/-- The frontier contributes at most the original error term. -/
theorem mainSum_frontier_le (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hdef : S.Definable n A) (hA : Bornology.IsBounded A) (Λ : Lattice n) :
    mainSum Λ (frontier A) ≤ mainSum Λ A :=
  Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
    (reduction_V_frontier_le S hdef hA i.val) (lambdaProd_nonneg Λ i)

/-- The discrepancy for a fibre is bounded by the sum of the discrepancies for
its closure and its frontier. The frontier has zero volume by Lemma 5.3. -/
theorem HasCountingBound.of_closure_frontier {m n : ℕ} (S : OMinStructure)
    {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z)
    {c d : ℝ} (hc : HasCountingBound (clFamily Z) c)
    (hd : HasCountingBound (bdFamily Z) d) (hd₀ : 0 ≤ d) :
    HasCountingBound Z (d + c) := by
  intro Λ T
  have hdef := lemma_3_1_vi_proof S hZ T
  obtain ⟨hnull, _, _, hvol⟩ := lemma_5_3_proved S hdef (hb T)
  have hC := hc Λ T
  rw [reduction_fiber_clFamily, mainSum_closure S hdef (hb T), Measure.real_def, ← hvol] at hC
  have hB : (Λ.count (frontier (fiber Z T)) : ℝ) ≤ d * mainSum Λ (frontier (fiber Z T)) := by
    simpa [Measure.real_def, hnull] using hd Λ T
  rw [add_mul]
  refine (abs_sub_le _ (Λ.count (closure (fiber Z T)) : ℝ) _).trans (add_le_add ?_ hC)
  exact (reduction_count_closure_bound Λ (hb T)).trans
    (hB.trans (mul_le_mul_of_nonneg_left (mainSum_frontier_le S hdef (hb T) Λ) hd₀))

/-- Reduction in fixed dimensions. Only the two compact families associated to
`Z` are used, so no change of parameter or ambient dimension is needed. -/
theorem exists_countingBound_of_compact {m n : ℕ} (S : OMinStructure)
    (hcompact : ∀ W : Set (Space (m + n)), S.IsDefinableFamily W →
      (∀ T : Space m, IsCompact (fiber W T)) → ∃ c : ℝ, 0 ≤ c ∧ HasCountingBound W c)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) :
    ∃ c : ℝ, 0 ≤ c ∧ HasCountingBound Z c := by
  obtain ⟨_, hcl, hbd⟩ := lemma_3_15_proof S hZ
  obtain ⟨c, hc, hC⟩ := hcompact (clFamily Z) hcl fun T => by
    rw [reduction_fiber_clFamily]
    exact (hb T).isCompact_closure
  obtain ⟨d, hd, hB⟩ := hcompact (bdFamily Z) hbd fun T => by
    rw [reduction_fiber_bdFamily]
    exact (hb T).isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  exact ⟨d + c, add_nonneg hd hc, HasCountingBound.of_closure_frontier S hZ hb hC hB hd⟩

/-- **Theorem 1.3, reduction to the closed-fibre case**, uniformly for an arbitrary
`S : OMinStructure`.  This is Section 7, second and third paragraphs. -/
theorem theorem_1_3_of_closed_fibres_ominimal
    (S : OMinStructure)
    (hclosed : ∀ {m n : ℕ}, 0 < m → 0 < n → ∀ Z : Set (Space (m + n)),
      S.IsDefinableFamily Z → BoundedFibers Z →
        (∀ T : Space m, closure (fiber Z T) = fiber Z T) →
        ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
          |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
            c * mainSum Λ (fiber Z T))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) := by
  suffices ∃ c : ℝ, 0 ≤ c ∧ HasCountingBound Z c by
    obtain ⟨c, _, h⟩ := this
    exact ⟨c, h⟩
  refine exists_countingBound_of_compact S ?_ Z hZ hbdd
  intro W hW hw
  obtain ⟨c, hc⟩ := hclosed hm hn W hW (fun T => (hw T).isBounded)
    (fun T => (hw T).isClosed.closure_eq)
  exact ⟨max c 0, le_max_right _ _, fun Λ T =>
    (hc Λ T).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mainSum_nonneg Λ _))⟩

end CountingOMinimal
