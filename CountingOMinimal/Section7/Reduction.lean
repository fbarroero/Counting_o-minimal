/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Basic
import CountingOMinimal.Section3.Lemma315
import CountingOMinimal.Section5.FrontierNull
import CountingOMinimal.Section2.Foundation

/-!
# §7 of Barroero--Widmer: the reduction to closed fibres, over an arbitrary o-minimal structure

§7's second and third paragraphs: the general case follows from the closed-fibre case by applying
it to `C = {(T, x) : x ∈ cl(Z_T)}` and `B = {(T, x) : x ∈ bd(Z_T)}`.  Both families are definable
(Lemma 3.15), both have bounded closed fibres, and for every `T`

`| |Z_T ∩ Λ| − |cl(Z_T) ∩ Λ| | ≤ |bd(Z_T) ∩ Λ|`   (since `cl A = A ∪ bd A`),

`Vol (bd Z_T) = 0` and `Vol (cl Z_T) = Vol (Z_T)` (Lemma 5.3), `V_j (cl Z_T) = V_j (Z_T)`
(Lemma 5.4), and `V_j (bd Z_T) ≤ V_j (Z_T)` by monotonicity of the projected volumes, so
`mainSum Λ (bd Z_T) ≤ mainSum Λ (Z_T)`; the closed-fibre estimate on `B` then needs no
nonnegativity of its constant (Lemma 5.4 makes its `mainSum` the same as `Z_T`'s for `C`).

Nothing here assumes `S` is semialgebraic: it is proved for an arbitrary `OMinStructure`, and the
closed-fibre estimate is an explicit hypothesis (in the paper, §7 ¶1).

Provenance: swarm `smxg8y5j6`, member m8; recompiled and axiom-checked by the coordinator
(`[propext, Classical.choice, Quot.sound]`).
-/

noncomputable section

set_option maxHeartbeats 800000

open MeasureTheory Set
open scoped Topology

namespace CountingOMinimal

/-- A bounded meet with a lattice is finite. -/
lemma reduction_finite_lattice_inter {n : ℕ} (Λ : Lattice n) {A : Set (Space n)}
    (hA : Bornology.IsBounded A) : (A ∩ Λ.carrier).Finite := by
  apply Metric.finite_isBounded_inter_isClosed (s := (Λ.toSubmodule : Set (Space n)))
  · exact isDiscrete_iff_discreteTopology.mpr Λ.discrete
  · exact hA
  · have : DiscreteTopology ↥Λ.toSubmodule := Λ.discrete
    exact AddSubgroup.isClosed_of_discreteTopology (U := Λ.toSubmodule.toAddSubgroup)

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
  have hAfin := reduction_finite_lattice_inter Λ hA
  have hCfin := reduction_finite_lattice_inter Λ hA.closure
  have hFfin := reduction_finite_lattice_inter Λ
    (hA.closure.subset frontier_subset_closure)
  have hle : Λ.count A ≤ Λ.count (closure A) :=
    reduction_count_mono Λ subset_closure hA.closure
  have hsub : closure A ∩ Λ.carrier ⊆
      (A ∩ Λ.carrier) ∪ (frontier A ∩ Λ.carrier) := by
    intro x hx
    have hx' := hx.1
    rw [closure_eq_self_union_frontier] at hx'
    rcases hx' with hxA | hxF
    · exact Or.inl ⟨hxA, hx.2⟩
    · exact Or.inr ⟨hxF, hx.2⟩
  have hsum : Λ.count (closure A) ≤ Λ.count A + Λ.count (frontier A) := by
    change (closure A ∩ Λ.carrier).ncard ≤
      (A ∩ Λ.carrier).ncard + (frontier A ∩ Λ.carrier).ncard
    calc
      (closure A ∩ Λ.carrier).ncard ≤
          ((A ∩ Λ.carrier) ∪ (frontier A ∩ Λ.carrier)).ncard :=
        Set.ncard_le_ncard hsub (hAfin.union hFfin)
      _ ≤ (A ∩ Λ.carrier).ncard + (frontier A ∩ Λ.carrier).ncard :=
        Set.ncard_union_le _ _
  have hleR : (Λ.count A : ℝ) ≤ Λ.count (closure A) := by exact_mod_cast hle
  have hsumR : (Λ.count (closure A) : ℝ) ≤
      (Λ.count A : ℝ) + Λ.count (frontier A) := by exact_mod_cast hsum
  rw [abs_sub_le_iff]
  constructor <;> linarith [show (0 : ℝ) ≤ (Λ.count (frontier A) : ℝ) from Nat.cast_nonneg _]

/-- Monotonicity of `V` for the frontier inside the closure. -/
lemma reduction_V_frontier_le_closure {n : ℕ} {A : Set (Space n)}
    (hA : Bornology.IsBounded A) (j : ℕ) :
    V n (frontier A) j ≤ V n (closure A) j := by
  rw [V, V]
  split_ifs with hj
  · exact le_rfl
  · rw [Davenport.projVolume, Davenport.projVolume]
    apply Finset.sum_le_sum
    intro s _hs
    apply ENNReal.toReal_mono
    · exact (volume_restrict_image_lt_top hA.closure s).ne
    · exact measure_mono (Set.image_mono frontier_subset_closure)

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

/-- **Theorem 1.3, reduction to the closed-fibre case**, uniformly for an arbitrary
`S : OMinStructure`.  This is Section 7, second and third paragraphs. -/
theorem theorem_1_3_of_closed_fibres_ominimal
    (S : OMinStructure)
    (hclosed : ∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (Z : Set (Space (m + n))),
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
  obtain ⟨hZint, hZcl, hZbd⟩ := lemma_3_15_proof S hZ
  have hbddCl : BoundedFibers (clFamily Z) := by
    intro T
    rw [reduction_fiber_clFamily]
    exact (hbdd T).closure
  have hbddBd : BoundedFibers (bdFamily Z) := by
    intro T
    rw [reduction_fiber_bdFamily]
    exact (hbdd T).closure.subset frontier_subset_closure
  have hclCl : ∀ T : Space m, closure (fiber (clFamily Z) T) = fiber (clFamily Z) T := by
    intro T
    simp only [reduction_fiber_clFamily, closure_closure]
  have hclBd : ∀ T : Space m, closure (fiber (bdFamily Z) T) = fiber (bdFamily Z) T := by
    intro T
    rw [reduction_fiber_bdFamily]
    exact isClosed_frontier.closure_eq
  obtain ⟨cC, hC⟩ := hclosed hm hn (clFamily Z) hZcl hbddCl hclCl
  obtain ⟨cB, hB⟩ := hclosed hm hn (bdFamily Z) hZbd hbddBd hclBd
  refine ⟨cC + cB, fun Λ T => ?_⟩
  have hcB : 0 ≤ cB := by
    have hp : 0 < mainSum Λ (fiber (bdFamily Z) T) := mainSum_pos hn _ _
    apply (mul_nonneg_iff_of_pos_right hp).mp
    exact (abs_nonneg _).trans (hB Λ T)
  have hAdef : S.Definable n (fiber Z T) := lemma_3_1_vi_proof S hZ T
  have h53 := lemma_5_3_proved S hAdef (hbdd T)
  have hvol : volume.real (fiber Z T) = volume.real (closure (fiber Z T)) := by
    simp only [Measure.real_def, h53.2.2.2]
  have hvolBd : volume.real (frontier (fiber Z T)) = 0 := by
    simp [Measure.real_def, h53.1]
  have hcount := reduction_count_closure_bound Λ (hbdd T)
  have hCT := hC Λ T
  have hBT := hB Λ T
  rw [reduction_fiber_clFamily] at hCT
  rw [reduction_fiber_bdFamily] at hBT
  have hBcount : (Λ.count (frontier (fiber Z T)) : ℝ) ≤
      cB * mainSum Λ (frontier (fiber Z T)) := by
    simpa [hvolBd] using hBT
  have hmsBd : mainSum Λ (frontier (fiber Z T)) ≤ mainSum Λ (fiber Z T) := by
    unfold mainSum
    apply Finset.sum_le_sum
    intro i _hi
    exact div_le_div_of_nonneg_right
      (reduction_V_frontier_le S hAdef (hbdd T) i.val) (lambdaProd_pos Λ i).le
  have hmsCl : mainSum Λ (closure (fiber Z T)) = mainSum Λ (fiber Z T) := by
    unfold mainSum
    apply Finset.sum_congr rfl
    intro i _hi
    rw [V_eq_V_closure_of_definable S hAdef (hbdd T) i.val]
  calc
    |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| =
        |(Λ.count (fiber Z T) : ℝ) - volume.real (closure (fiber Z T)) / Λ.covol| := by
          rw [← hvol]
    _ ≤ |(Λ.count (fiber Z T) : ℝ) - Λ.count (closure (fiber Z T))| +
        |(Λ.count (closure (fiber Z T)) : ℝ) -
          volume.real (closure (fiber Z T)) / Λ.covol| := abs_sub_le _ _ _
    _ ≤ (Λ.count (frontier (fiber Z T)) : ℝ) +
        cC * mainSum Λ (closure (fiber Z T)) := add_le_add hcount hCT
    _ ≤ cB * mainSum Λ (frontier (fiber Z T)) +
        cC * mainSum Λ (closure (fiber Z T)) := add_le_add hBcount le_rfl
    _ ≤ cB * mainSum Λ (fiber Z T) + cC * mainSum Λ (closure (fiber Z T)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hmsBd hcB) le_rfl
    _ = (cC + cB) * mainSum Λ (fiber Z T) := by rw [hmsCl]; ring

end CountingOMinimal

#print axioms CountingOMinimal.theorem_1_3_of_closed_fibres_ominimal
