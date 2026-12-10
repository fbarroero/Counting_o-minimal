/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Proposition 3.12, second claim: fibres of a decomposition

Barroero--Widmer, IMRN 2014, (3.5) Proposition (Proposition 3.12 of the statement layer).

For a decomposition `D` of `ℝ^{m+n}` (Definition 3.5) and a parameter `a ∈ ℝ^m`, the collection

  `fibreDecomp D a = { C_a : C ∈ D, a ∈ π(C) }`,  `C_a = fiber C a`,

is a decomposition of `ℝⁿ`.

The first claim of Proposition 3.12 (the fibre of a *cell* is a cell) is already proved in the
repository (`isCell_fiber_isCell_gen`) and is used here unchanged.

## What is proved here

* `isDecomposition_partitionData`: a decomposition is a finite cover by pairwise disjoint cells.
* `mem_fibreDecomp`, `fibreDecomp_cell`, `fibreDecomp_disjoint`, `fibreDecomp_cover`: the fibre
  collection inherits cells / disjointness / coverage from `D`.
* `fiber_image_init`: `init '' C_a = (init '' C)_a` — the fibre of a projection is the
  projection of the fibre.
* `image_init_fibreDecomp`: `(fibreDecomp D a).image (init '') = fibreDecomp (D.image (init '')) a`
  — the projection of the fibre collection is the fibre collection of the projection; this is
  what makes Proposition 3.12 an induction on the fibre dimension.
* `proposition_3_12_decomposition_of_cut`: **Proposition 3.12 (2) in every fibre dimension and
  every parameter dimension**, from the one-dimensional normal form of Definition 3.5 (1), which
  is the only missing input.

## The one isolated input

`CutIsPartition`: for `a₁ < ⋯ < a_k` the displayed collection
`{(-∞,a₁), …, (a_k,∞), {a₁}, …, {a_k}}` of Definition 3.5 (1) covers `ℝ` by pairwise disjoint
sets (its cell condition is already `IsDecomposition.exists_isCell` in the repository);
`CellPartitionIsCut S`: conversely every finite cover of `ℝ` by pairwise disjoint cells is such a
displayed collection.  Both are statements about `ℝ¹` only — no `dim`, no selection, no
uniformity — and are direction d8's object; nothing else is missing.

No `sorry`, no `axiom`, no `native_decide`.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section3Defs
import CountingOMinimal.Section3.Cells
import CountingOMinimal.Section3.Elementary
import CountingOMinimal.Section3.Corollary313

open Set

namespace CountingOMinimal

noncomputable section

variable {S : OMinStructure}

/-! ## 1. The two halves of the one-dimensional normal form of Definition 3.5 (1) -/

/-- The coverage and disjointness halves of Definition 3.5 (1): for `a₁ < ⋯ < a_k` the displayed
collection `{(-∞,a₁), …, (a_k,∞), {a₁}, …, {a_k}}` is a cover of `ℝ` by pairwise disjoint sets.
(The cell condition on the same collection is *already* in the repository: it is
`IsDecomposition.exists_isCell`.)  Note this statement does not mention the structure `S`. -/
def CutIsPartition : Prop :=
  ∀ (k : ℕ) (b : Fin k → ℝ), StrictMono b →
    (∀ C ∈ cellsOfCut b, ∀ C' ∈ cellsOfCut b, C ≠ C' → Disjoint C C') ∧
      (∀ p : Space 1, ∃ C ∈ cellsOfCut b, p ∈ C)

/-- Every finite cover of `ℝ` by pairwise disjoint cells is `cellsOfCut b` for some strictly
monotone `b`: the normal form of a one-dimensional decomposition. -/
def CellPartitionIsCut (S : OMinStructure) : Prop :=
  ∀ (E : Finset (Set (Space 1))),
    (∀ C ∈ E, ∃ d : ℕ, IsCell S 1 C d) →
      (∀ C ∈ E, ∀ C' ∈ E, C ≠ C' → Disjoint C C') →
        (∀ p : Space 1, ∃ C ∈ E, p ∈ C) →
          ∃ (k : ℕ) (b : Fin k → ℝ), StrictMono b ∧ E = cellsOfCut b

/-! ## 2. A decomposition is a finite cover by pairwise disjoint cells -/

/-- **A decomposition is a cover of the whole space by pairwise disjoint cells**: the content of
Definition 3.5 read as a partition.  In the `cut` case this is the one-dimensional coverage
hypothesis `CutIsCellPartition`. -/
theorem isDecomposition_partitionData (hcut : CutIsPartition) {N : ℕ}
    {D : Finset (Set (Space N))} (hD : IsDecomposition S N D) :
    (∀ C ∈ D, ∃ d : ℕ, IsCell S N C d) ∧
      (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
        (∀ p : Space N, ∃ C ∈ D, p ∈ C) := by
  have hcells := IsDecomposition.exists_isCell hD
  refine ⟨hcells, ?_⟩
  cases hD with
  | cut b hb => exact hcut _ b hb
  | succ hcell hcover hdisj hproj => exact ⟨hdisj, hcover⟩

/-! ## 3. Membership in the fibre collection -/

/-- Membership in `fibreDecomp D a`, unfolded: the fibre collection consists of the nonempty
fibres `C_a` of the members of `D`. -/
theorem mem_fibreDecomp {m n : ℕ} {D : Finset (Set (Space (m + n)))} {a : Space m}
    {E : Set (Space n)} :
    E ∈ fibreDecomp D a ↔ ∃ C ∈ D, (∃ x : Space n, pair a x ∈ C) ∧ fiber C a = E := by
  classical
  rw [fibreDecomp, Finset.mem_image]
  constructor
  · rintro ⟨C, hC, hCE⟩
    exact ⟨C, (Finset.mem_filter.1 hC).1, (Finset.mem_filter.1 hC).2, hCE⟩
  · rintro ⟨C, hCD, hne, hCE⟩
    exact ⟨C, Finset.mem_filter.2 ⟨hCD, hne⟩, hCE⟩

/-- **Proposition 3.12 (1) transported to the fibre collection**: every member of `fibreDecomp D a`
is a cell. -/
theorem fibreDecomp_cell {m n : ℕ} (hn : 0 < n) {D : Finset (Set (Space (m + n)))}
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S (m + n) C d) {a : Space m} {E : Set (Space n)}
    (hE : E ∈ fibreDecomp D a) : ∃ d : ℕ, IsCell S n E d := by
  obtain ⟨C, hCD, hne, rfl⟩ := mem_fibreDecomp.1 hE
  obtain ⟨d, hd⟩ := hcell C hCD
  exact isCell_fiber_isCell_gen n hn m hd rfl a hne

/-- The members of `fibreDecomp D a` are pairwise disjoint: fibres of disjoint sets are disjoint. -/
theorem fibreDecomp_disjoint {m n : ℕ} {D : Finset (Set (Space (m + n)))}
    (hdisj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') {a : Space m}
    {E E' : Set (Space n)} (hE : E ∈ fibreDecomp D a) (hE' : E' ∈ fibreDecomp D a)
    (hne : E ≠ E') : Disjoint E E' := by
  obtain ⟨C, hCD, -, rfl⟩ := mem_fibreDecomp.1 hE
  obtain ⟨C', hC'D, -, rfl⟩ := mem_fibreDecomp.1 hE'
  by_cases hCC : C = C'
  · exact absurd (by rw [hCC]) hne
  · exact Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 (hdisj C hCD C' hC'D hCC) hx hx'

/-- The members of `fibreDecomp D a` cover `ℝⁿ`: a cover of `ℝ^{m+n}` restricts to a cover of
each fibre. -/
theorem fibreDecomp_cover {m n : ℕ} {D : Finset (Set (Space (m + n)))}
    (hcover : ∀ p : Space (m + n), ∃ C ∈ D, p ∈ C) (a : Space m) :
    ∀ p : Space n, ∃ E ∈ fibreDecomp D a, p ∈ E := by
  intro p
  obtain ⟨C, hCD, hCp⟩ := hcover (pair a p)
  exact ⟨fiber C a, mem_fibreDecomp.2 ⟨C, hCD, ⟨p, hCp⟩, rfl⟩, hCp⟩

/-! ## 4. Fibres and projections commute -/

/-- `init '' C_a = (init '' C)_a`: taking the fibre at `a` commutes with projecting along the last
coordinate.  This is the compatibility of Definition 3.5 (2) with fibres. -/
theorem fiber_image_init {m n : ℕ} {C : Set (Space (m + (n + 1)))} (a : Space m) :
    init '' fiber C a = fiber (init '' C) a := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_fiber] at hy ⊢
    rw [← init_pair_gen a y]
    exact Set.mem_image_of_mem init hy
  · intro hx
    rw [mem_fiber] at hx
    obtain ⟨p, hpC, hp⟩ := hx
    have h1 : pair a (snocPt x (lastCoord p)) = p := by
      rw [pair_snocPt, ← hp, snocPt_init_last]
    exact ⟨snocPt x (lastCoord p), by rw [mem_fiber, h1]; exact hpC,
      init_snocPt x (lastCoord p)⟩

/-- **(Proposition 3.12, the projection step).**  The projections of the fibres of `D` at `a` are
the fibres of the projections of `D`:
`(fibreDecomp D a).image (init '') = fibreDecomp (D.image (init '')) a`.  This is what makes
Proposition 3.12 an induction on the fibre dimension. -/
theorem image_init_fibreDecomp {m n : ℕ} (D : Finset (Set (Space (m + (n + 1)))))
    (a : Space m) :
    (fibreDecomp D a).image (fun C => init '' C) =
      fibreDecomp (D.image (fun C => init '' C)) a := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨E, hE, hEx⟩ := Finset.mem_image.1 hx
    have hE' : E ∈ fibreDecomp D a := hE
    obtain ⟨C, hCD, hne, hCE⟩ := mem_fibreDecomp.1 hE'
    refine mem_fibreDecomp.2 ⟨init '' C, Finset.mem_image.2 ⟨C, hCD, rfl⟩, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := hne
      exact ⟨init y, by rw [← init_pair_gen a y]; exact Set.mem_image_of_mem init hy⟩
    · rw [← fiber_image_init a, hCE, hEx]
  · intro hx
    rw [fibreDecomp] at hx
    obtain ⟨E, hE, hEx⟩ := Finset.mem_image.1 hx
    obtain ⟨hEim, hne⟩ := Finset.mem_filter.1 hE
    obtain ⟨C₀, hC₀D, hC₀⟩ := Finset.mem_image.1 hEim
    have hmem : fiber (m := m) (n := n + 1) C₀ a ∈ fibreDecomp D a := by
      refine mem_fibreDecomp.2 ⟨C₀, hC₀D, ?_, rfl⟩
      obtain ⟨y, hy⟩ := hne
      rw [← hC₀] at hy
      obtain ⟨p, hpC, hp⟩ := hy
      have h1 : pair a (snocPt y (lastCoord p)) = p := by
        rw [pair_snocPt, ← hp, snocPt_init_last]
      exact ⟨snocPt y (lastCoord p), by rw [h1]; exact hpC⟩
    exact Finset.mem_image.2 ⟨fiber (m := m) (n := n + 1) C₀ a, hmem,
      by rw [fiber_image_init a, hC₀, hEx]⟩

/-- The projections of a decomposition of `ℝ^{M+1}` form a decomposition of `ℝ^M`
(Definition 3.5 (2), read as a projection map). -/
theorem isDecomposition_projImage : ∀ (M : ℕ) {D : Finset (Set (Space (M + 1)))},
    IsDecomposition S (M + 1) D → 1 ≤ M → IsDecomposition S M (D.image fun C => init '' C) := by
  intro M
  induction M with
  | zero => intro D hD hM; omega
  | succ M ih =>
    intro D hD _
    cases hD with
    | succ hcell hcover hdisj hproj => exact hproj

/-- **Proposition 3.12 (2)**, in every fibre dimension and every parameter dimension, from the two
halves of the one-dimensional normal form of Definition 3.5 (1). -/
theorem proposition_3_12_decomposition_of_cut (hcut : CutIsPartition)
    (hIsCut : CellPartitionIsCut S) :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) {D : Finset (Set (Space (m + n)))},
      IsDecomposition S (m + n) D → ∀ a : Space m, IsDecomposition S n (fibreDecomp D a) := by
  intro n
  induction n with
  | zero => intro hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    intro _ m D hD a
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- fibre dimension `1`: the one-dimensional normal form (direction d8)
      obtain ⟨hcell, hdisj, hcover⟩ := isDecomposition_partitionData hcut hD
      obtain ⟨kk, b, hb, hE⟩ := hIsCut (fibreDecomp D a)
        (fun E hE => fibreDecomp_cell (m := m) (a := a) Nat.one_pos hcell hE)
        (fun E hE E' hE' hne => fibreDecomp_disjoint hdisj hE hE' hne)
        (fibreDecomp_cover hcover a)
      rw [hE]
      exact IsDecomposition.cut b hb
    · -- fibre dimension `k+1 ≥ 2`
      have hproj : IsDecomposition S (m + k) (D.image fun C => init '' C) :=
        isDecomposition_projImage (m + k) hD (by omega)
      obtain ⟨hcell, hdisj, hcover⟩ := isDecomposition_partitionData hcut hD
      refine IsDecomposition.succ
        (fun E hE => fibreDecomp_cell (m := m) (a := a) (Nat.succ_pos k) hcell hE)
        (fibreDecomp_cover hcover a)
        (fun E hE E' hE' hne => fibreDecomp_disjoint hdisj hE hE' hne) ?_
      rw [image_init_fibreDecomp]
      exact ih hk m hproj a

/-! ## 6. Proposition 3.12 (1) in the statement layer's form -/

/-- **Proposition 3.12, first claim** in the statement layer's exact form
(`Section3.lean`, `proposition_3_12_cell`), from the repository's
`isCell_fiber_isCell_gen`: the fibre of a cell along any coordinate split is a cell. -/
theorem proposition_3_12_cell_proof (S : OMinStructure) {m n : ℕ} (hn : 0 < n)
    {C : Set (Space (m + n))} {d : ℕ} (hC : IsCell S (m + n) C d) {a : Space m}
    (ha : ∃ x : Space n, pair a x ∈ C) : ∃ d' : ℕ, IsCell S n (fiber C a) d' :=
  isCell_fiber_isCell_gen n hn m hC rfl a ha

/-! ## 7. Proposition 3.12 in the adapted-partition form used by Corollary 3.13 -/

/-- **Proposition 3.12, adapted-partition form (unconditional).**  The fibre collection of a cell
partition of `ℝ^{m+n}` adapted to `A` is a cell partition of `ℝⁿ` adapted to the fibre `A_a`.
This is the form of Proposition 3.12 that Corollary 3.13 consumes (`IsCellPartitionAdapted`,
`Section3/Corollary313.lean`); unlike the `IsDecomposition` form it needs no one-dimensional
normal form. -/
theorem isCellPartitionAdapted_fibreDecomp {m n : ℕ} (hn : 0 < n)
    {D : Finset (Set (Space (m + n)))} {A : Set (Space (m + n))}
    (hD : IsCellPartitionAdapted S (m + n) D A) (a : Space m) :
    IsCellPartitionAdapted S n (fibreDecomp D a) (fiber A a) := by
  obtain ⟨hcell, hdisj, hcover, hpart⟩ := hD
  refine ⟨fun E hE => fibreDecomp_cell hn hcell hE,
    fun E hE E' hE' hne => fibreDecomp_disjoint hdisj hE hE' hne,
    fibreDecomp_cover hcover a, ?_⟩
  intro E hE
  obtain ⟨C, hCD, -, rfl⟩ := mem_fibreDecomp.1 hE
  rcases hpart C hCD with h | h
  · exact Or.inl fun x hx => h hx
  · exact Or.inr (Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 h hx hx')


end

end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.mem_fibreDecomp
#print axioms CountingOMinimal.fibreDecomp_cell
#print axioms CountingOMinimal.fibreDecomp_disjoint
#print axioms CountingOMinimal.fibreDecomp_cover
#print axioms CountingOMinimal.fiber_image_init
#print axioms CountingOMinimal.image_init_fibreDecomp
#print axioms CountingOMinimal.isDecomposition_projImage
#print axioms CountingOMinimal.isDecomposition_partitionData
#print axioms CountingOMinimal.proposition_3_12_cell_proof
#print axioms CountingOMinimal.proposition_3_12_decomposition_of_cut
#print axioms CountingOMinimal.isCellPartitionAdapted_fibreDecomp
