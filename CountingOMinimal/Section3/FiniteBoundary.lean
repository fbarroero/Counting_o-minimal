/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The boundary of a definable subset of `ℝ` is finite

The reduction in `Reduction.lean` needs one input: a uniform bound on the number of
boundary points of the fibres of a definable family `W ⊆ ℝ^{k+1}`.  This file proves the
*pointwise* half of that: a finite union of `h` order-convex sets has at most `2 * h`
boundary points.  Since a definable subset of `ℝ` is such a union
(`OMinStructure.ominimal`), every fibre `W_a` has finitely many boundary points; what the
headline still needs is uniformity in `a`.

Main results:

* `bdSet_subset_pair`: a boundary point of a nonempty order-convex `J ⊆ ℝ` is `sInf J` or
  `sSup J`.
* `bdSet_encard_le_two`: such a `J` has at most two boundary points.
* `bdSet_iUnion_subset`: `bd (⋃ k, I k) ⊆ ⋃ k, bd (I k)`.
* `bdSet_encard_le`: `#(bd (⋃ k, I k)) ≤ 2 * h`.
-/
import CountingOMinimal.Section3.BaseCase

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

/-- A boundary point of a nonempty order-convex subset of `ℝ` is one of its two
endpoints. -/
theorem bdSet_subset_pair {J : Set ℝ} (hJ : J.OrdConnected) (hne : J.Nonempty) :
    bdSet J ⊆ {sInf J, sSup J} := by
  intro t ht
  rw [mem_bdSet] at ht
  rcases Classical.em (∃ z ∈ J, t < z) with ⟨z, hzJ, htz⟩ | hup
  · -- `t` is the infimum of `J`
    have hlow : ∀ w ∈ J, t ≤ w := by
      intro w hwJ
      by_contra hcon
      push_neg at hcon
      have hsub : Ioo w z ⊆ J := fun s hs => hJ.out hwJ hzJ ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      obtain ⟨s, hs, hs1, hs2⟩ := (ht w z hcon htz).2
      exact hs (hsub ⟨hs1, hs2⟩)
    have hglb : IsGLB J t := by
      refine ⟨hlow, ?_⟩
      intro u hu
      by_contra hcon
      push_neg at hcon
      obtain ⟨s, hs, -, hs2⟩ := (ht (t - 1) u (by linarith) hcon).1
      exact absurd (hu hs) (not_le.mpr hs2)
    have hsinf : sInf J = t := hglb.sInf_eq
    rw [mem_insert_iff, hsinf]
    exact Or.inl rfl
  · -- `t` is the supremum of `J`
    push_neg at hup
    have hlub : IsLUB J t := by
      refine ⟨hup, ?_⟩
      intro u hu
      by_contra hcon
      push_neg at hcon
      obtain ⟨s, hs, hs1, -⟩ := (ht u (t + 1) hcon (by linarith)).1
      exact absurd (hu hs) (not_le.mpr hs1)
    have hssup : sSup J = t := hlub.sSup_eq
    rw [mem_insert_iff, hssup]
    exact Or.inr rfl

theorem bdSet_empty : bdSet (∅ : Set ℝ) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_bdSet] at ht
  obtain ⟨s, hs, -⟩ := (ht (t - 1) (t + 1) (by linarith) (by linarith)).1
  exact hs

/-- An order-convex subset of `ℝ` has at most two boundary points. -/
theorem bdSet_encard_le_two {J : Set ℝ} (hJ : J.OrdConnected) : (bdSet J).encard ≤ 2 := by
  rcases eq_empty_or_nonempty J with rfl | hne
  · rw [bdSet_empty, Set.encard_empty]
    exact zero_le
  · have hpair := bdSet_subset_pair hJ hne
    have hins : ({sInf J, sSup J} : Set ℝ) ⊆ insert (sInf J) ({sSup J} : Set ℝ) := by
      intro x hx
      simpa using hx
    have h2 : ({sInf J, sSup J} : Set ℝ).encard ≤ 2 := by
      refine le_trans (Set.encard_mono hins) ?_
      refine le_trans (Set.encard_insert_le ({sSup J} : Set ℝ) (sInf J)) ?_
      rw [Set.encard_singleton]
      norm_num
    exact le_trans (Set.encard_mono hpair) h2

/-- The boundary of a finite union of sets is contained in the union of their
boundaries (no hypothesis on the sets beyond finiteness of the family). -/
theorem bdSet_iUnion_subset {h : ℕ} {I : Fin h → Set ℝ} :
    bdSet (⋃ k, I k) ⊆ ⋃ k, bdSet (I k) := by
  intro t ht
  by_contra hcon
  simp only [mem_iUnion, not_exists] at hcon
  -- each `I k` is constant on a neighbourhood of `t`
  have hex : ∀ k : Fin h, ∃ l u : ℝ, l < t ∧ t < u ∧
      (Ioo l u ⊆ I k ∨ Disjoint (Ioo l u) (I k)) := by
    intro k
    have hk := hcon k
    rw [mem_bdSet] at hk
    push_neg at hk
    obtain ⟨l, u, hlt, htu, hcase⟩ := hk
    refine ⟨l, u, hlt, htu, ?_⟩
    by_cases hpos : ∃ s ∈ I k, l < s ∧ s < u
    · left
      intro s hs
      by_contra hsk
      have hle : u ≤ s := hcase hpos s hsk hs.1
      exact absurd hs.2 (not_lt.mpr hle)
    · right
      exact Set.disjoint_left.mpr fun s hs hsk => hpos ⟨s, hsk, hs.1, hs.2⟩
  choose l u hl hu hcase using hex
  -- a common refinement is a neighbourhood of `t`
  have hV : (⋂ k, Ioo (l k) (u k)) ∈ 𝓝 t :=
    Filter.iInter_mem.mpr fun k => Ioo_mem_nhds (hl k) (hu k)
  obtain ⟨a, b, htI, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨s, hs, hs1, hs2⟩ := (ht a b htI.1 htI.2).1
  simp only [mem_iUnion] at hs
  obtain ⟨k₀, hk₀⟩ := hs
  have hsub : Ioo a b ⊆ Ioo (l k₀) (u k₀) := fun s hs' => Set.mem_iInter.mp (hab hs') k₀
  have hin : s ∈ Ioo (l k₀) (u k₀) := hsub ⟨hs1, hs2⟩
  have hsubI : Ioo a b ⊆ ⋃ k, I k := by
    rcases hcase k₀ with h1 | h1
    · exact hsub.trans (h1.trans (subset_iUnion I k₀))
    · exact (Set.disjoint_left.mp h1 hin hk₀).elim
  obtain ⟨s', hs', hs1', hs2'⟩ := (ht a b htI.1 htI.2).2
  exact hs' (hsubI ⟨hs1', hs2'⟩)

/-- **The boundary of a union of `h` order-convex sets has at most `2 * h` points.** -/
theorem bdSet_encard_le {T : Set ℝ} {h : ℕ} {I : Fin h → Set ℝ}
    (hIconv : ∀ k, (I k).OrdConnected) (hIeq : T = ⋃ k, I k) :
    (bdSet T).encard ≤ 2 * h := by
  have hsub : bdSet T ⊆ ⋃ k, ({sInf (I k), sSup (I k)} : Set ℝ) := by
    rw [hIeq]
    refine bdSet_iUnion_subset.trans ?_
    intro t ht
    simp only [mem_iUnion] at ht ⊢
    obtain ⟨k, hk⟩ := ht
    by_cases hne : (I k).Nonempty
    · exact ⟨k, bdSet_subset_pair (hIconv k) hne hk⟩
    · push_neg at hne
      rw [hne, bdSet_empty] at hk
      exact absurd hk (notMem_empty t)
  refine le_trans (Set.encard_mono hsub) ?_
  have himg : (⋃ k, ({sInf (I k), sSup (I k)} : Set ℝ)) ⊆
      range (fun p : Fin h × Fin 2 =>
        if (p.2 : ℕ) = 0 then sInf (I p.1) else sSup (I p.1)) := by
    intro t ht
    simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff] at ht
    obtain ⟨k, hk | hk⟩ := ht
    · exact ⟨(k, 0), by simp [hk]⟩
    · exact ⟨(k, 1), by simp [hk]⟩
  have h1 : (range (fun p : Fin h × Fin 2 =>
      if (p.2 : ℕ) = 0 then sInf (I p.1) else sSup (I p.1))).encard ≤
      ENat.card (Fin h × Fin 2) := by
    rw [← Set.image_univ]
    refine le_trans (Set.encard_image_le
      (fun p : Fin h × Fin 2 => if (p.2 : ℕ) = 0 then sInf (I p.1) else sSup (I p.1)) univ) ?_
    rw [Set.encard_univ]
  refine le_trans (Set.encard_mono himg) (le_trans h1 ?_)
  rw [ENat.card_prod, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card]
  norm_num
  exact le_of_eq (mul_comm _ _)

/-- **A definable subset of `ℝ` has finitely many boundary points.**  Quantitative form:
`2 * h` where `h` is the number of order-convex sets in a decomposition given by the
interface's o-minimality axiom.  This is the pointwise half of the missing uniformity: for
a definable family `W ⊆ ℝ^{k+1}` every *single* fibre `W_a` has finitely many boundary
points, but the bound `h` depends on `a`. -/
theorem bdSet_encard_le_of_definable (S : OMinStructure) {T : Set (Space 1)}
    (hT : S.Definable 1 T) :
    ∃ h : ℕ, (bdSet {t : ℝ | (fun _ : Fin 1 => t) ∈ T}).encard ≤ 2 * h := by
  obtain ⟨h, I, hIconv, hIeq⟩ := S.ominimal T hT
  exact ⟨h, bdSet_encard_le hIconv hIeq⟩

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.bdSet_empty
#print axioms CountingOMinimal.bdSet_subset_pair
#print axioms CountingOMinimal.bdSet_encard_le_two
#print axioms CountingOMinimal.bdSet_iUnion_subset
#print axioms CountingOMinimal.bdSet_encard_le
#print axioms CountingOMinimal.bdSet_encard_le_of_definable
