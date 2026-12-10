/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: every 2-cell is rectifiable modulo null sets; `d = 2` needs only H²-finiteness

Paper context: §5, Proposition 5.6 (p. 4948), Definition 5.5.

`IsJRectifiableModuloNull A j` is Definition 5.5 without the clause `H^j A ≠ ⊤` — the part that
the C¹ route supplies.  This file gives the assembly:

* `isJRectifiableModuloNull_definableContinuous_image_cell` — the general induction: a definable
  continuous image of an `e`-cell is `e`-rectifiable modulo null sets, given C¹ refined bases in the
  parameter dimensions `≤ e`; full-index pieces use the countable C¹ rectification of
  `Section5/C1.lean`, lower strata recurse and are null in the higher Hausdorff dimension;
* `isJRectifiableModuloNull_cell_two` — **at `e = 2` this is unconditional** (the C¹ refined bases
  at `1` and `2` are landed): *every* 2-cell, bounded or not, is 2-rectifiable modulo null sets;
* `isHJRctifiable_cell_two_of_measure_finite` — with `H n 2 C ≠ ⊤` this upgrades to Definition 5.5
  for 2-cells;
* `BoundedCellTwoExactMeasureFinite` and `proposition_5_6_dimension_two_of_cellMeasureFinite` —
  **the whole of Proposition 5.6 at `d = 2`** from `H²`-finiteness of bounded 2-cells (2-cells from
  the finite decomposition, 1-cells from `Section5/DimensionOne.lean`, 0-cells as singletons, and
  `j > 2` by higher nullity);
* `BoundedGraphCellTwoExactMeasureFinite` (the graph shape, weakened to finiteness only) and
  `proposition_5_6_dimension_two_of_graphMeasureFinite` — the same with the finiteness input
  restricted further, the `ivl` case being supplied by the landed band theorem
  (`boundedCellTwoExactMeasureFinite_of_graph`).

So `d = 2` of Proposition 5.6 now rests on exactly one statement: `H²`-finiteness of the
graph-over-a-two-cell shape.  No rectification, decomposition or chart gap remains at `d = 2`.

Provenance: swarm `smxelpo2m`, member m3; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.AreaFiniteness
import CountingOMinimal.Section5.Reduction
import CountingOMinimal.Section5.DimensionOne
import CountingOMinimal.Section5.RuledSurfaces
import CountingOMinimal.Section3.C1Density
import CountingOMinimal.Section3.C1Refined

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

/-- Definition 5.5 without its final exact-measure finiteness clause. -/
def IsJRectifiableModuloNull {n : ℕ} (A : Set (Space n)) (j : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Countable ∧
    (∀ B ∈ T, IsJRectifiable B j) ∧
      H n j (A \ ⋃₀ T) = 0 ∧ H n j (⋃₀ T \ A) = 0

/-- Exact-dimensional finiteness upgrades rectification modulo null sets to
Definition 5.5. -/
theorem IsJRectifiableModuloNull.isHJRctifiable {n j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiableModuloNull A j) (hfin : H n j A ≠ ⊤) : IsHJRctifiable A j := by
  obtain ⟨T, hTc, hTrect, hAT, hTA⟩ := hA
  exact ⟨T, hTc, hTrect, hAT, hTA, hfin⟩

/-- An exact countable rectification is rectification modulo null sets. -/
theorem CountableJRectification.isJRectifiableModuloNull {n j : ℕ} {A : Set (Space n)}
    (hA : CountableJRectification A j) : IsJRectifiableModuloNull A j := by
  obtain ⟨T, hTc, hTrect, hAT⟩ := hA
  refine ⟨T, hTc, hTrect, ?_, ?_⟩ <;> simp [← hAT]

/-- Null sets are rectifiable modulo null sets in every dimension. -/
theorem isJRectifiableModuloNull_of_measure_eq_zero {n j : ℕ} {A : Set (Space n)}
    (hA : H n j A = 0) : IsJRectifiableModuloNull A j := by
  refine ⟨∅, countable_empty, ?_, ?_, ?_⟩
  · intro B hB
    simp at hB
  · simpa using hA
  · simp

/-- Full Definition 5.5 rectifiability implies the modulo-null version. -/
theorem IsHJRctifiable.isJRectifiableModuloNull {n j : ℕ} {A : Set (Space n)}
    (hA : IsHJRctifiable A j) : IsJRectifiableModuloNull A j := by
  obtain ⟨T, hTc, hTrect, hAT, hTA, -⟩ := hA
  exact ⟨T, hTc, hTrect, hAT, hTA⟩

/-- Rectification modulo null sets is closed under binary unions (with no extra
measure-finiteness assumption). -/
theorem IsJRectifiableModuloNull.union {n j : ℕ} {A B : Set (Space n)}
    (hA : IsJRectifiableModuloNull A j) (hB : IsJRectifiableModuloNull B j) :
    IsJRectifiableModuloNull (A ∪ B) j := by
  obtain ⟨T, hTc, hTrect, hAT, hTA⟩ := hA
  obtain ⟨U, hUc, hUrect, hBU, hUB⟩ := hB
  refine ⟨T ∪ U, hTc.union hUc, ?_, ?_, ?_⟩
  · intro C hC
    rcases hC with hC | hC
    · exact hTrect C hC
    · exact hUrect C hC
  · rw [sUnion_union]
    apply measure_mono_null ?_ (measure_union_null hAT hBU)
    intro x hx
    rcases hx.1 with hxA | hxB
    · exact Or.inl ⟨hxA, fun hxt => hx.2 (Or.inl hxt)⟩
    · exact Or.inr ⟨hxB, fun hxu => hx.2 (Or.inr hxu)⟩
  · rw [sUnion_union]
    apply measure_mono_null ?_ (measure_union_null hTA hUB)
    intro x hx
    rcases hx.1 with hxT | hxU
    · exact Or.inl ⟨hxT, fun hxA => hx.2 (Or.inl hxA)⟩
    · exact Or.inr ⟨hxU, fun hxB => hx.2 (Or.inr hxB)⟩

/-- Finite-union closure for rectification modulo null sets. -/
theorem isJRectifiableModuloNull_sUnion_finset {n j : ℕ} (D : Finset (Set (Space n)))
    (hD : ∀ A ∈ D, IsJRectifiableModuloNull A j) :
    IsJRectifiableModuloNull (⋃₀ (D : Set (Set (Space n)))) j := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      simpa using isJRectifiableModuloNull_of_measure_eq_zero (n := n) (j := j)
        (A := (∅ : Set (Space n))) (measure_empty (μ := H n j))
  | @insert A D hAD ih =>
      rw [Finset.coe_insert, sUnion_insert]
      exact (hD A (Finset.mem_insert_self A D)).union
        (ih fun B hB => hD B (Finset.mem_insert_of_mem hB))

/-- A set rectifiable modulo null sets in dimension e is H^j-null for j > e. -/
theorem IsJRectifiableModuloNull.higher_measure_eq_zero {n e j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiableModuloNull A e) (hej : e < j) : H n j A = 0 := by
  obtain ⟨T, hTc, hTrect, hAT, hTA⟩ := hA
  have hT : H n j (⋃₀ T) = 0 :=
    (measure_sUnion_null_iff hTc).2 fun C hC => (hTrect C hC).higher_measure_eq_zero hej
  have hdiff : H n j (A \ ⋃₀ T) = 0 := measure_eq_zero_of_lt hAT hej
  apply measure_mono_null ?_ (measure_union_null hdiff hT)
  intro x hx
  by_cases hxT : x ∈ ⋃₀ T
  · exact Or.inr hxT
  · exact Or.inl ⟨hx, hxT⟩

/-- The C1-chart induction.  A definable continuous image of an e-cell is
(H^e,e)-rectifiable modulo null sets if C1 refined bases are available in all
positive parameter dimensions up to e. -/
theorem isJRectifiableModuloNull_definableContinuous_image_cell (S : OMinStructure) :
    ∀ e : ℕ, (∀ k : ℕ, 1 ≤ k → k ≤ e → C1RefinedBase S k) →
      ∀ {m n : ℕ} {X : Set (Space m)}, IsCell S m X e →
        ∀ F : Space m → Space n, Continuous F → S.Definable (m + n) (graphOf F) →
          IsJRectifiableModuloNull (F '' X) e := by
  classical
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
      intro hreg m n X hX F hFcont hFdef
      by_cases he : e = 0
      · subst e
        obtain ⟨x, hx⟩ := IsCell.nonempty hX
        have hXx : X = {x} := by
          ext y
          simp only [mem_singleton_iff]
          exact ⟨fun hy => IsCell.subsingleton_of_index_zero hX hy hx,
            fun hy => hy ▸ hx⟩
        rw [hXx, image_singleton]
        exact (isHJRctifiable_singleton_zero (F x)).isJRectifiableModuloNull
      · obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hX
        let G : Space e → Space n := F ∘ c.φ
        have hGcont : Continuous G := hFcont.comp c.contφ
        have hGdef : S.Definable (e + n) (graphOf G) := by
          have hcomp : DMapOn S univ (fun u => F (c.φ u)) :=
            definableMap_comp S (dmapOn_univ_of_graphOf hcdef)
              (dmapOn_univ_of_graphOf hFdef) (fun u _ => mem_univ (c.φ u))
          exact graphOf_of_dmapOn_univ hcomp
        let fs : Finset (Space e → ℝ) :=
          Finset.univ.image (fun i : Fin n => fun u => G u i)
        have hfs : ∀ f ∈ fs, S.Definable (e + 1) (graphOn f) := by
          intro f hf
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
          exact definable_graphOn_coordinate S hGdef i
        obtain ⟨D, ⟨hDcell, hDdisj, hDcover, -⟩, -, hDcont⟩ :=
          hreg e (by omega) le_rfl ∅ fs (univ : Set (Space e)) (by simp) hfs
            (definable_univ S e)
        let E : Finset (Set (Space n)) := D.image (fun B => G '' B)
        have hErect : ∀ A ∈ E, IsJRectifiableModuloNull A e := by
          intro A hA
          change A ∈ E at hA
          obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨k, hB⟩ := hDcell B hBD
          by_cases hke : k = e
          · subst k
            apply CountableJRectification.isJRectifiableModuloNull
            apply countableJRectification_image_of_contDiffOn
              (IsCell.isOpen_of_index_eq hB rfl)
            apply contDiffOn_pi.mpr
            intro i
            exact hDcont B hBD (fun u => G u i) (Finset.mem_image.mpr
              ⟨i, Finset.mem_univ i, rfl⟩)
          · have hlt : k < e := lt_of_le_of_ne hB.index_le hke
            have hkreg : ∀ l : ℕ, 1 ≤ l → l ≤ k → C1RefinedBase S l :=
              fun l hl hlk => hreg l hl (hlk.trans hlt.le)
            have hrec := ih k hlt hkreg hB G hGcont hGdef
            exact isJRectifiableModuloNull_of_measure_eq_zero
              (hrec.higher_measure_eq_zero hlt)
        have hFX : F '' X = ⋃₀ (E : Set (Set (Space n))) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨u, rfl⟩ := c.surjOn x hx
            obtain ⟨B, hBD, huB⟩ := hDcover u
            refine ⟨G '' B, ?_, ⟨u, huB, rfl⟩⟩
            change G '' B ∈ E
            exact Finset.mem_image.mpr ⟨B, hBD, rfl⟩
          · intro hy
            obtain ⟨A, hA, hyA⟩ := hy
            change A ∈ E at hA
            obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨u, huB, rfl⟩ := hyA
            exact ⟨c.φ u, c.mapsTo (mem_univ u), rfl⟩
        rw [hFX]
        exact isJRectifiableModuloNull_sUnion_finset E hErect

/-- At parameter dimension two all positive C1 refined bases are proved. -/
theorem isJRectifiableModuloNull_definableContinuous_image_cell_two
    (S : OMinStructure) {m n : ℕ} {X : Set (Space m)} (hX : IsCell S m X 2)
    (F : Space m → Space n) (hFcont : Continuous F)
    (hFdef : S.Definable (m + n) (graphOf F)) :
    IsJRectifiableModuloNull (F '' X) 2 := by
  apply isJRectifiableModuloNull_definableContinuous_image_cell S 2 ?_ hX F hFcont hFdef
  intro k hk hk2
  have hk' : k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl
  · exact c1RefinedBase_one
  · exact DefinableFDeriv.c1RefinedBase_two_proved S

/-- At index two, exact H^2-finiteness is the only additional clause needed for
full Definition 5.5 rectifiability of a definable continuous image of a 2-cell. -/
theorem isHJRctifiable_definableContinuous_image_cell_two_of_measure_finite
    (S : OMinStructure) {m n : ℕ} {X : Set (Space m)} (hX : IsCell S m X 2)
    (F : Space m → Space n) (hFcont : Continuous F)
    (hFdef : S.Definable (m + n) (graphOf F)) (hfin : H n 2 (F '' X) ≠ ⊤) :
    IsHJRctifiable (F '' X) 2 :=
  (isJRectifiableModuloNull_definableContinuous_image_cell_two S hX F hFcont hFdef).isHJRctifiable
    hfin

/-- The identity map has definable graph. -/
theorem definable_graphOf_id (S : OMinStructure) (n : ℕ) :
    S.Definable (n + n) (graphOf (id : Space n → Space n)) := by
  have h := definable_setOf_forall S
    (fun i : Fin n => {p : Space (n + n) |
      p (Fin.castAdd n i) = p (Fin.natAdd n i)})
    (fun i : Fin n => S.definable_eq (n + n) (Fin.castAdd n i) (Fin.natAdd n i))
  convert h using 1
  ext p
  simp only [mem_ofPred_eq, graphOf, id_eq, Set.mem_iInter]
  change (fun i : Fin n => p (Fin.castAdd n i)) =
    (fun i => p (Fin.natAdd n i)) ↔ _
  exact funext_iff

/-- Cell form of the general C1 assembly, with no boundedness or finiteness
hypothesis in the modulo-null conclusion. -/
theorem isJRectifiableModuloNull_cell (S : OMinStructure) {d : ℕ}
    (hreg : ∀ k : ℕ, 1 ≤ k → k ≤ d → C1RefinedBase S k)
    {n : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) :
    IsJRectifiableModuloNull C d := by
  have h := isJRectifiableModuloNull_definableContinuous_image_cell S d hreg hC
    (id : Space n → Space n) continuous_id (definable_graphOf_id S n)
  simpa using h

/-- **Two-dimensional C1 assembly.** Every 2-cell is (H^2,2)-rectifiable modulo
null sets, unconditionally.  No boundedness assumption is needed here. -/
theorem isJRectifiableModuloNull_cell_two (S : OMinStructure)
    {n : ℕ} {C : Set (Space n)} (hC : IsCell S n C 2) :
    IsJRectifiableModuloNull C 2 := by
  have h := isJRectifiableModuloNull_definableContinuous_image_cell_two S hC
    (id : Space n → Space n) continuous_id (definable_graphOf_id S n)
  simpa using h

/-- **Two-dimensional M1 assembly.** For a 2-cell, the sole remaining input to
full Definition 5.5 rectifiability is exact-dimensional Hausdorff finiteness.
Boundedness is not needed as a separate hypothesis. -/
theorem isHJRctifiable_cell_two_of_measure_finite (S : OMinStructure)
    {n : ℕ} {C : Set (Space n)} (hC : IsCell S n C 2) (hfin : H n 2 C ≠ ⊤) :
    IsHJRctifiable C 2 :=
  (isJRectifiableModuloNull_cell_two S hC).isHJRctifiable hfin

/-- The sole finiteness input for the full two-dimensional assembly. -/
def BoundedCellTwoExactMeasureFinite (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)}, IsCell S n C 2 →
    Bornology.IsBounded C → H n 2 C ≠ ⊤

/-- Bounded definable two-dimensional sets are (H^2,2)-rectifiable if their
bounded 2-cell constituents satisfy the named finiteness clause. -/
theorem isHJRctifiable_of_dim_eq_two_of_cellMeasureFinite
    (S : OMinStructure) (hfinite : BoundedCellTwoExactMeasureFinite S)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A = (2 : WithBot ℕ)) :
    IsHJRctifiable A 2 := by
  classical
  have hn : 0 < n := by
    have hle := dim_le_rank (S := S) n A
    rw [hdim] at hle
    exact_mod_cast (lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 2) hle)
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hdef
  let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
  have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
    apply Subset.antisymm
    · intro x hxA
      obtain ⟨C, hCD, hxC⟩ := hDcover x
      have hCA : C ⊆ A := by
        rcases hDadapted C hCD with hCA | hdisj
        · exact hCA
        · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
      exact ⟨C, by simp [E, hCD, hCA], hxC⟩
    · intro x hx
      obtain ⟨C, hCE, hxC⟩ := hx
      exact ((Finset.mem_filter.1 hCE).2) hxC
  rw [hAE]
  apply isHJRctifiable_sUnion_finset
  intro C hCE
  have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
  obtain ⟨e, hC⟩ := hDcell C hdata.1
  have he : e ≤ 2 := by
    have h := (le_dim_of_cell hC hdata.2).trans_eq hdim
    exact_mod_cast h
  have hCbdd : Bornology.IsBounded C := hbdd.subset hdata.2
  by_cases he2 : e = 2
  · subst e
    exact isHJRctifiable_cell_two_of_measure_finite S hC (hfinite hC hCbdd)
  by_cases he1 : e = 1
  · subst e
    apply isHJRctifiable_of_measure_eq_zero
    exact (OneDim.isHJRctifiable_cell_of_index_one S hC hCbdd).higher_measure_eq_zero
      (by omega)
  · have he0 : e = 0 := by omega
    subst e
    exact isHJRctifiable_of_measure_eq_zero
      (hC.isHJRctifiable_zero.higher_measure_eq_zero (by omega))

/-- **Proposition 5.6 in dimension two from cell H^2-finiteness alone.**
The C1 rectification and all higher-nullity clauses are proved. -/
theorem proposition_5_6_dimension_two_of_cellMeasureFinite
    (S : OMinStructure) (hfinite : BoundedCellTwoExactMeasureFinite S)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j := by
  intro j h2j hjn
  have hA2 := isHJRctifiable_of_dim_eq_two_of_cellMeasureFinite S hfinite hdef hbdd hdim
  rcases h2j.eq_or_lt with hj | hj
  · subst j
    exact hA2
  · exact isHJRctifiable_of_measure_eq_zero (hA2.higher_measure_eq_zero hj)

/-- The graph-only finiteness input.  It has exactly the same shape as
`Ruled.BoundedGraphCellTwoFiniteRectification`, but asks only for H^2-finiteness,
not a finite rectification. -/
def BoundedGraphCellTwoExactMeasureFinite (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {X : Set (Space n)} {F : Space n → ℝ}, IsCell S n X 2 →
    ContinuousOn F X →
    S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = F (init q)} →
    Bornology.IsBounded {q | init q ∈ X ∧ lastCoord q = F (init q)} →
    H (n + 1) 2 {q | init q ∈ X ∧ lastCoord q = F (init q)} ≠ ⊤

/-- Graph-only H^2-finiteness gives cell H^2-finiteness: the other index-two
constructor is the band over a 1-cell, whose landed finite rectification
supplies the finiteness clause. -/
theorem boundedCellTwoExactMeasureFinite_of_graph
    (S : OMinStructure) (hgraph : BoundedGraphCellTwoExactMeasureFinite S) :
    BoundedCellTwoExactMeasureFinite S := by
  intro n C hC hbdd
  cases n with
  | zero => have hle := hC.index_le; omega
  | succ n =>
      cases hC with
      | graph hX hFc hFd => exact hgraph hX hFc hFd hbdd
      | ivl hX hf hg hfd hgd hfg =>
          obtain ⟨T, hTc, hTrect, hdiff1, hdiff2, hfin⟩ :=
            Ruled.isHJRctifiable_ereBand_of_base_index_one S hX hf hg hfd hgd hfg hbdd
          exact hfin

/-- Proposition 5.6 in dimension two reduced to H^2-finiteness only for the
single remaining graph constructor. -/
theorem proposition_5_6_dimension_two_of_graphMeasureFinite
    (S : OMinStructure) (hgraph : BoundedGraphCellTwoExactMeasureFinite S)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_dimension_two_of_cellMeasureFinite S
    (boundedCellTwoExactMeasureFinite_of_graph S hgraph) hdef hbdd hdim

end

end CountingOMinimal

#print axioms CountingOMinimal.IsJRectifiableModuloNull.isHJRctifiable
#print axioms CountingOMinimal.IsJRectifiableModuloNull.higher_measure_eq_zero
#print axioms CountingOMinimal.isJRectifiableModuloNull_definableContinuous_image_cell
#print axioms CountingOMinimal.isJRectifiableModuloNull_definableContinuous_image_cell_two
#print axioms CountingOMinimal.isHJRctifiable_definableContinuous_image_cell_two_of_measure_finite
#print axioms CountingOMinimal.definable_graphOf_id
#print axioms CountingOMinimal.isJRectifiableModuloNull_cell
#print axioms CountingOMinimal.isJRectifiableModuloNull_cell_two
#print axioms CountingOMinimal.isHJRctifiable_cell_two_of_measure_finite
#print axioms CountingOMinimal.isHJRctifiable_of_dim_eq_two_of_cellMeasureFinite
#print axioms CountingOMinimal.proposition_5_6_dimension_two_of_cellMeasureFinite
#print axioms CountingOMinimal.boundedCellTwoExactMeasureFinite_of_graph
#print axioms CountingOMinimal.proposition_5_6_dimension_two_of_graphMeasureFinite
