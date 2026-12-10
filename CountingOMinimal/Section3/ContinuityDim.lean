/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# A definable function is discontinuous only on a set of dimension `< n`

The o-minimal continuity theorem, with `dim (discLocus f) ≤ n - 1`, plus the comparison
`RefinedBase S n → CellRefine S n` that makes the `PC → CDfam → PC` cycle explicit.

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md` §5o-octies.
-/
import CountingOMinimal.Section3.PCStep
import CountingOMinimal.Section3.LevelTwo

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-- The *bad locus* of `f : ℝⁿ → ℝ`: the points at which `f` is discontinuous. -/
def discLocus {n : ℕ} (f : Space n → ℝ) : Set (Space n) := {x | ¬ ContinuousAt f x}

theorem mem_discLocus {n : ℕ} {f : Space n → ℝ} {x : Space n} :
    x ∈ discLocus f ↔ ¬ ContinuousAt f x := Iff.rfl

/-- The bad locus of a definable function is definable. -/
theorem definable_discLocus {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) : S.Definable n (discLocus f) :=
  S.definable_compl n (definable_continuousAt_locus (S := S) hf)

/-- **No cell of full index sits inside the bad locus.**  If a cell `C` of index `d` is contained
in the bad locus then `d < n`: otherwise `C` is open, and open-subset continuity produces a
nonempty open `V ⊆ C` on which `f` is continuous, hence a continuity point of `f` inside `C`. -/
theorem isCell_index_lt_of_subset_discLocus {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (hoc : OpenSubsetContinuityOC S n)
    {C : Set (Space n)} {d : ℕ} (hC : IsCell S n C d) (hsub : C ⊆ discLocus f) :
    d < n := by
  rcases isCell_dimension_dichotomy (S := S) hC with ⟨-, hopen⟩ | ⟨hdlt, -⟩
  · exfalso
    have hdef : S.Definable n C := IsCell.definable S hC
    obtain ⟨x, hx⟩ := IsCell.nonempty (S := S) hC
    obtain ⟨V, hVsub, -, hVopen, hVne, hVcont⟩ :=
      hoc hdef (DRealOn.of_graphOn (S := S) hdef hf) hopen ⟨x, hx⟩
    obtain ⟨v, hv⟩ := hVne
    exact hsub (hVsub hv) ((hVcont.continuousWithinAt hv).continuousAt (hVopen.mem_nhds hv))
  · exact hdlt

/-- **The continuity theorem, stratification form.**  The bad locus of a definable real-valued
function on `ℝⁿ` is a finite union of cells of index `< n`. -/
theorem exists_lowerCells_covering_discLocus {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (hoc : OpenSubsetContinuityOC S n)
    (hcd : CellDecomposition S n) :
    ∃ D : Finset (Set (Space n)),
      (∀ C ∈ D, ∃ e : ℕ, IsCell S n C e ∧ e < n) ∧
        (∀ C ∈ D, C ⊆ discLocus f) ∧
          discLocus f ⊆ ⋃ C ∈ (D : Set (Set (Space n))), C := by
  classical
  obtain ⟨D, hcells, -, hcover, hpart⟩ := hcd (discLocus f) (definable_discLocus (S := S) hf)
  refine ⟨D.filter (fun C => decide (C ⊆ discLocus f)), ?_, ?_, ?_⟩
  · intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨hCD, hsub⟩ := hC
    obtain ⟨e, he⟩ := hcells C hCD
    exact ⟨e, he, isCell_index_lt_of_subset_discLocus (S := S) hf hoc he (of_decide_eq_true hsub)⟩
  · intro C hC
    rw [Finset.mem_filter] at hC
    exact of_decide_eq_true hC.2
  · intro p hp
    obtain ⟨C, hCD, hpC⟩ := hcover p
    have hsub : C ⊆ discLocus f := by
      rcases hpart C hCD with h | h
      · exact h
      · exact absurd (disjoint_left.mp h hpC hp) not_false
    exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨hCD, decide_eq_true hsub⟩, hpC⟩⟩

/-- **The continuity theorem, decomposition form.**  One single cell decomposition of `ℝⁿ`
witnesses both things at once: every cell of it is either lower dimensional, or `f` is continuous
on it.  So the discontinuity of a definable function is confined to a finite union of cells of a
single partition. -/
theorem exists_cellPartition_continuousOn_or_lower {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (hoc : OpenSubsetContinuityOC S n)
    (hcd : CellDecomposition S n) :
    ∃ D : Finset (Set (Space n)),
      (∀ C ∈ D, ∃ e : ℕ, IsCell S n C e) ∧
        (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
          (∀ p : Space n, ∃ C ∈ D, p ∈ C) ∧
            ∀ C ∈ D, (∃ e : ℕ, IsCell S n C e ∧ e < n) ∨ ContinuousOn f C := by
  classical
  obtain ⟨D, hcells, hdisj, hcover, hpart⟩ := hcd (discLocus f) (definable_discLocus (S := S) hf)
  refine ⟨D, hcells, hdisj, hcover, ?_⟩
  intro C hC
  rcases hpart C hC with hsub | hdis
  · obtain ⟨e, he⟩ := hcells C hC
    exact Or.inl ⟨e, he, isCell_index_lt_of_subset_discLocus (S := S) hf hoc he hsub⟩
  · refine Or.inr (continuousOn_of_forall_continuousAt ?_)
    intro x hx
    by_contra hcon
    exact disjoint_left.mp hdis hx hcon

/-- **The continuity theorem relative to a definable set.**  For a definable `A` the trace
`A ∩ discLocus f` is a finite union of cells of index `< n`, all of them inside `A`.  With `A` an
open cell this is the stratification of the discontinuity locus inside that cell. -/
theorem exists_lowerCells_covering_inter_discLocus {n : ℕ} {f : Space n → ℝ} {A : Set (Space n)}
    (hf : S.Definable (n + 1) (graphOn f)) (hoc : OpenSubsetContinuityOC S n)
    (hcd : CellDecomposition S n) (hA : S.Definable n A) :
    ∃ D : Finset (Set (Space n)),
      (∀ C ∈ D, ∃ e : ℕ, IsCell S n C e ∧ e < n) ∧
        (∀ C ∈ D, C ⊆ A ∩ discLocus f) ∧
          A ∩ discLocus f ⊆ ⋃ C ∈ (D : Set (Set (Space n))), C := by
  classical
  have hdef : S.Definable n (A ∩ discLocus f) := by
    have h1 : S.Definable n (Aᶜ ∪ (discLocus f)ᶜ) :=
      S.definable_union n (S.definable_compl n hA)
        (S.definable_compl n (definable_discLocus (S := S) hf))
    have h2 : S.Definable n ((Aᶜ ∪ (discLocus f)ᶜ)ᶜ) := S.definable_compl n h1
    convert h2 using 1
    ext x
    simp
  obtain ⟨D, hcells, -, hcover, hpart⟩ := hcd (A ∩ discLocus f) hdef
  refine ⟨D.filter (fun C => decide (C ⊆ A ∩ discLocus f)), ?_, ?_, ?_⟩
  · intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨hCD, hsub⟩ := hC
    obtain ⟨e, he⟩ := hcells C hCD
    exact ⟨e, he, isCell_index_lt_of_subset_discLocus (S := S) hf hoc he
      (fun p hp => (of_decide_eq_true hsub hp).2)⟩
  · intro C hC
    rw [Finset.mem_filter] at hC
    exact of_decide_eq_true hC.2
  · intro p hp
    obtain ⟨C, hCD, hpC⟩ := hcover p
    have hsub : C ⊆ A ∩ discLocus f := by
      rcases hpart C hCD with h | h
      · exact h
      · exact absurd (disjoint_left.mp h hpC hp) not_false
    exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨hCD, decide_eq_true hsub⟩, hpC⟩⟩

/-- **The dimension form**: `dim (discLocus f) ≤ n - 1`. -/
theorem dim_discLocus_le {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (hoc : OpenSubsetContinuityOC S n) :
    dim S n (discLocus f) ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
  classical
  unfold dim
  rcases Set.eq_empty_or_nonempty {d : WithBot ℕ | ∃ (C : Set (Space n)) (k : ℕ),
      C ⊆ discLocus f ∧ S.Definable n C ∧ IsCell S n C k ∧ (k : WithBot ℕ) = d} with hemp | hne
  · rw [hemp]
    simp
  · refine csSup_le hne ?_
    rintro d ⟨C, k, hsub, -, hC, rfl⟩
    have hk : k < n := isCell_index_lt_of_subset_discLocus (S := S) hf hoc hC hsub
    have hk' : k ≤ n - 1 := Nat.le_pred_of_lt hk
    exact WithBot.coe_le_coe.mpr hk'

/-! ## 2b. `RefinedBase n` implies `CellRefine n` in one line

`CellRefine` is the residual the tree's `PC` step consumes.  It is *strictly weaker* than the
tree's `RefinedBase` at the same level: apply the family-adapted decomposition to the family
`{C}` and the function family `{g}`.  Hence any route that delivers `RefinedBase n` (for instance
`FamAdapt`'s, once `PC_n` is known, or a hypothetical chart-free family step) delivers the
residual immediately. -/
theorem cellRefine_of_refinedBase {n : ℕ} (h : RefinedBase S n) : CellRefine S n := by
  classical
  intro C d hC _ g hg
  obtain ⟨D, ⟨hcells, hdisj, hcover, _⟩, hfam, hcont⟩ :=
    h {C} {g} C (by simpa using IsCell.definable S hC) (by simpa using hg)
      (IsCell.definable S hC)
  have hpart : Partitions D C := hfam C (by simp)
  refine ⟨D.filter (fun C' => decide (C' ⊆ C)), ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    rw [Finset.mem_filter] at hC'
    obtain ⟨hCD, hsub⟩ := hC'
    obtain ⟨e, he⟩ := hcells C' hCD
    exact ⟨e, he, of_decide_eq_true hsub⟩
  · intro C' hC' C'' hC'' hne
    rw [Finset.mem_filter] at hC' hC''
    exact hdisj C' hC'.1 C'' hC''.1 hne
  · intro p hp
    obtain ⟨C', hCD, hpC'⟩ := hcover p
    have hsub : C' ⊆ C := by
      rcases hpart C' hCD with hh | hh
      · exact hh
      · exact absurd (disjoint_left.mp hh hpC' hp) not_false
    exact ⟨C', Finset.mem_filter.mpr ⟨hCD, decide_eq_true hsub⟩, hpC'⟩
  · intro C' hC'
    rw [Finset.mem_filter] at hC'
    exact hcont C' hC'.1 g (by simp)

/-! ## 3. The unconditional low-dimensional instances -/

/-- `CD_3`, unconditionally (Theorem 3.6 at `n = 3`). -/
theorem cellDecomposition_three : CellDecomposition S 3 :=
  fun _ hA => theorem36_three_unconditional (S := S) hA

/-- `OC_3`, unconditionally. -/
theorem openSubsetContinuityOC_three : OpenSubsetContinuityOC S 3 :=
  openSubsetContinuityOC_succ (S := S) (m := 2) (openSubsetContinuityOC_two (S := S))
    (fun _ hA => theorem36_three_unconditional (S := S) hA)

/-- **The continuity theorem at `n = 2`, unconditionally.** -/
theorem exists_lowerCells_covering_discLocus_two {f : Space 2 → ℝ}
    (hf : S.Definable 3 (graphOn f)) :
    ∃ D : Finset (Set (Space 2)),
      (∀ C ∈ D, ∃ e : ℕ, IsCell S 2 C e ∧ e < 2) ∧
        (∀ C ∈ D, C ⊆ discLocus f) ∧
          discLocus f ⊆ ⋃ C ∈ (D : Set (Set (Space 2))), C :=
  exists_lowerCells_covering_discLocus (S := S) hf
    (openSubsetContinuityOC_two (S := S)) (cellDecomposition_two (S := S))

/-- **The continuity theorem at `n = 3`, unconditionally**: the discontinuity locus of a
definable `f : ℝ³ → ℝ` is a finite union of cells of index at most two. -/
theorem exists_lowerCells_covering_discLocus_three {f : Space 3 → ℝ}
    (hf : S.Definable 4 (graphOn f)) :
    ∃ D : Finset (Set (Space 3)),
      (∀ C ∈ D, ∃ e : ℕ, IsCell S 3 C e ∧ e < 3) ∧
        (∀ C ∈ D, C ⊆ discLocus f) ∧
          discLocus f ⊆ ⋃ C ∈ (D : Set (Set (Space 3))), C :=
  exists_lowerCells_covering_discLocus (S := S) hf
    (openSubsetContinuityOC_three (S := S)) (cellDecomposition_three (S := S))

/-- **The dimension form at `n = 3`, unconditionally.** -/
theorem dim_discLocus_le_three {f : Space 3 → ℝ} (hf : S.Definable 4 (graphOn f)) :
    dim S 3 (discLocus f) ≤ ((2 : ℕ) : WithBot ℕ) :=
  dim_discLocus_le (S := S) hf (openSubsetContinuityOC_three (S := S))

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_discLocus
#print axioms CountingOMinimal.isCell_index_lt_of_subset_discLocus
#print axioms CountingOMinimal.exists_lowerCells_covering_discLocus
#print axioms CountingOMinimal.exists_lowerCells_covering_inter_discLocus
#print axioms CountingOMinimal.exists_cellPartition_continuousOn_or_lower
#print axioms CountingOMinimal.cellRefine_of_refinedBase
#print axioms CountingOMinimal.dim_discLocus_le
#print axioms CountingOMinimal.openSubsetContinuityOC_three
#print axioms CountingOMinimal.exists_lowerCells_covering_discLocus_three
#print axioms CountingOMinimal.dim_discLocus_le_three

/-! ## The interface question, settled at the source

The `ivl` and `graph` constructors already carry `ContinuousOn` hypotheses on the endpoints, so
the paper's `C_∞(X)` requirement is *not* omitted by the tree's `IsCell`: no interface change is
needed for the chart, and none of the results above uses anything that the permissive reading
would have given.  Printed below so the audit is machine-checked: -/

#check @CountingOMinimal.IsCell.ivl
#check @CountingOMinimal.IsCell.graph
