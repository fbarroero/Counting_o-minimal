/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The `IsCell` induction with its constructor steps as arguments

Part of the cell-preservation / `CellRefine` chain of `docs/plan.md` §5o-octies;
swarm `smxdhmcy3` member `m4` (lemmas 2 and 3).
-/
import CountingOMinimal.Section3.CellChartDefinable
import CountingOMinimal.Section3.PCStep
import CountingOMinimal.Section3.LevelTwo

open Set Function
namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 0. Lemma 2: the canonical chart of a cell preserves cells -/

/-- **Lemma 2 of the four, canonical-chart form.**  A cell of index `d` carries a definable chart
whose map sends cells of `Space d` to cells of `Space n`. -/
def IsCellImg (S : OMinStructure) (n d : ℕ) (C : Set (Space n)) : Prop :=
  ∃ c : CellChart n d C,
    S.Definable (d + n) (graphOf c.φ) ∧
      ∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e' : ℕ, IsCell S n (c.φ '' E) e'

/-- **The `point` constructor** of `IsCellImg`: the image conjunct is vacuous, because `Space 0`
carries no cells (`isCell_zero_false`). -/
theorem exists_definableCellChart_point_image (r : ℝ) :
    IsCellImg S 1 0 {x : Space 1 | x 0 = r} := by
  obtain ⟨c, hc⟩ := exists_definableCellChart_point (S := S) r
  exact ⟨c, hc, fun hE => (isCell_zero_false (S := S) hE).elim⟩

/-- **`IsCellImg` for every cell**, from the four constructor steps (`point` is discharged here).
This is `IsCell.exists_definableCellChart_of_ivl` with the image conjunct added. -/
theorem IsCell.isCellImg_of
    (hinterval : ∀ {a b : EReal}, a < b →
      IsCellImg S 1 1 {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b})
    (hgraph : ∀ {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ},
      (hf : ContinuousOn f X) →
      (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) →
      IsCellImg S n d X →
      IsCellImg S (n + 1) d {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
    (hivl : ∀ {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal},
      (hf : ContinuousOn f X) → (hg : ContinuousOn g X) →
      (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) = (lastCoord p : EReal)}) →
      (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        g (init p) = (lastCoord p : EReal)}) →
      (hfg : ∀ x ∈ X, f x < g x) →
      IsCellImg S n d X →
      IsCellImg S (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}) :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → IsCellImg S n d C := by
  intro n d C hC
  induction hC with
  | point r => exact exists_definableCellChart_point_image (S := S) r
  | interval a b hab => exact hinterval hab
  | graph hX hf hd ih => exact hgraph hf hd ih
  | ivl hX hf hg hfd hgd hfg ih => exact hivl hf hg hfd hgd hfg ih

/-! ### Chart bookkeeping -/

namespace CellChartAux

/-- A chart map is injective: it has a left inverse (`CellChart.left`). -/
theorem injective {n d : ℕ} {C : Set (Space n)} (c : CellChart n d C) :
    Function.Injective c.φ :=
  fun u v huv => by rw [← c.left u, ← c.left v, huv]

/-- A chart map sends every point of the cube into the cell. -/
theorem image_subset {n d : ℕ} {C : Set (Space n)} (c : CellChart n d C) (E : Set (Space d)) :
    c.φ '' E ⊆ C := by
  rintro p ⟨u, -, rfl⟩
  exact c.mapsTo (mem_univ u)

end CellChartAux

/-- **Lemma 2 of the four (cell preservation) at level `n`**: every cell of `Space n` carries a
definable chart whose map sends cells to cells. -/
def CellChartImage (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ {d : ℕ} {C : Set (Space n)}, IsCell S n C d → IsCellImg S n d C

/-! ## 1. Lemma 3: `CellRefine` from `PiecewiseContinuity` strictly below the level -/

/-- **Lemma 3 of the four**, usable form: if piecewise continuity holds at every positive level
`d' < n`, then every cell of `Space n` of index `d < n` admits a cell sub-partition on which
every definable real-valued function is continuous.

The hypothesis is restricted to positive levels because `PiecewiseContinuity S 0` is false
(`LevelZero.lean`: `Space 0` carries no cells); cells of index `0` are single points
(`isCell_subsingleton_of_index_zero`) and need no input. -/
theorem cellRefine_of_pc_lt {n : ℕ} (himg : CellChartImage S n)
    (h : ∀ d', 1 ≤ d' → d' < n → PiecewiseContinuity S d') : CellRefine S n := by
  classical
  intro C d hC hd g hg
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · -- index `0`: the cell is a point
    subst hd0
    exact subdecomp_of_index_le_one n C 0 hC (by omega) g hg
  · -- index `d ≥ 1`: use the chart of the cell and piecewise continuity at level `d`
    obtain ⟨c, hcdef, himgc⟩ := himg hC
    have hφ : DMapOn S univ c.φ := dmapOn_univ_of_graphOf hcdef
    have hgφ : S.Definable (d + 1) (graphOn fun u => g (c.φ u)) :=
      definable_graphOn_comp' (S := S) hφ hg
    obtain ⟨D, hDcell, hDdisj, hDcov, hDcont⟩ := h d hdpos hd _ hgφ
    have hinj : Function.Injective c.φ := CellChartAux.injective c
    refine ⟨D.image (fun E => c.φ '' E), ?_, ?_, ?_, ?_⟩
    · -- each piece is a cell inside `C`
      intro C' hC'
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
      obtain ⟨e, hEcell⟩ := hDcell E hE
      obtain ⟨e', he'⟩ := himgc hEcell
      exact ⟨e', he', CellChartAux.image_subset c E⟩
    · -- pairwise disjoint, by injectivity of the chart
      intro C' hC' C'' hC'' hne
      obtain ⟨E1, hE1, rfl⟩ := Finset.mem_image.mp hC'
      obtain ⟨E2, hE2, rfl⟩ := Finset.mem_image.mp hC''
      rw [Set.disjoint_left]
      rintro p ⟨u1, hu1, hu1p⟩ ⟨u2, hu2, hu2p⟩
      have huv : u1 = u2 := hinj (by rw [hu1p, hu2p])
      by_cases hEE : E1 = E2
      · subst hEE
        exact hne rfl
      · exact (Set.disjoint_left.mp (hDdisj E1 hE1 E2 hE2 hEE)) hu1 (huv ▸ hu2)
    · -- the pieces cover `C`
      intro p hp
      obtain ⟨E, hE, hpE⟩ := hDcov (c.ψ p)
      exact ⟨c.φ '' E, Finset.mem_image.mpr ⟨E, hE, rfl⟩,
        c.ψ p, hpE, c.right p hp⟩
    · -- continuity transfers back along the inverse chart
      intro C' hC'
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
      have hsub : c.φ '' E ⊆ C := CellChartAux.image_subset c E
      have hψcont : ContinuousOn c.ψ (c.φ '' E) := c.contψ.mono hsub
      have hmaps : MapsTo c.ψ (c.φ '' E) E := by
        rintro p ⟨u, hu, rfl⟩
        rwa [c.left u]
      have hcomp : ContinuousOn (fun p : Space n => g (c.φ (c.ψ p))) (c.φ '' E) :=
        ContinuousOn.comp (f := c.ψ) (g := fun u => g (c.φ u)) (t := E)
          (hDcont E hE) hψcont hmaps
      refine hcomp.congr (fun p hp => ?_)
      show g p = g (c.φ (c.ψ p))
      rw [c.right p (hsub hp)]

/-- **Lemma 3 of the four**, in the shape stated by the direction brief (piecewise continuity at
every level `d' < n`, level `0` included even though it holds nowhere). -/
theorem cellRefine_of_pc_le {n : ℕ} (himg : CellChartImage S n)
    (h : ∀ d' < n, PiecewiseContinuity S d') : CellRefine S n :=
  cellRefine_of_pc_lt himg (fun d' _ hd' => h d' hd')

end
end CountingOMinimal

/-! ## 2. The induction: `PiecewiseContinuity` at every positive level

`PC_n` follows from `CD_n + OC_n + CellRefine n` (`piecewiseContinuity_of_cellRefine`), and
`CellRefine n` needs only `PC_{d}` for `d < n` (Lemma 3).  So a strong induction on `n` closes
as soon as the cell decomposition and open-subset continuity of the tree are available at every
positive level — and those are the tree's own inputs, not part of this direction. -/

namespace CountingOMinimal

variable {S : OMinStructure}

/-- **The induction of Lemma 3's direction**: piecewise continuity at every positive level,
assuming the tree's cell decomposition and open-subset continuity at every positive level. -/
theorem piecewiseContinuity_all_of_cd_oc
    (hcd : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k)
    (hoc : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k)
    (himg : ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → IsCellImg S n d C) :
    ∀ n : ℕ, 1 ≤ n → PiecewiseContinuity S n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    refine piecewiseContinuity_of_cellRefine (S := S) (n := n) (hcd n hn) (hoc n hn) ?_
    exact cellRefine_of_pc_lt (fun hC => himg hC) (fun d' h1 h2 => ih d' h2 h1)

/-- The same, indexed at positive levels, as the downstream chain consumes it. -/
theorem piecewiseContinuity_succ_all_of_cd_oc
    (hcd : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k)
    (hoc : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k)
    (himg : ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → IsCellImg S n d C) :
    ∀ m : ℕ, PiecewiseContinuity S (m + 1) :=
  fun m => piecewiseContinuity_all_of_cd_oc hcd hoc himg (m + 1) (by omega)

/-- **`CellRefine` at every positive level** — the residual of the tree's `PC` step, discharged
from Lemma 3 and piecewise continuity strictly below the level. -/
theorem cellRefine_all_of_cd_oc
    (hcd : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k)
    (hoc : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k)
    (himg : ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → IsCellImg S n d C) :
    ∀ n : ℕ, 1 ≤ n → CellRefine S n :=
  fun _ _ => cellRefine_of_pc_lt (fun hC => himg hC)
    (fun d' h1 _ => piecewiseContinuity_all_of_cd_oc hcd hoc himg d' h1)

/-! ## 3. Theorem 3.6 and Lemma 4.1 from `PiecewiseContinuity` at positive levels

These are the two-line consequences of the accepted chain (`cellDecomposition_of_piecewiseContinuity`
at level `n ≥ 2`, the tree's unconditional level `1`, and `lemma_4_1_of_theorem36`); they are
recorded here so that the payoff of the induction is visible from this file. -/

/-- **Theorem 3.6 in every dimension** from `PiecewiseContinuity` at every positive level. -/
theorem theorem36Hypothesis_of_piecewiseContinuity_succ
    (hpc : ∀ m : ℕ, PiecewiseContinuity S (m + 1)) : Theorem36Hypothesis S := by
  intro n hn A hA
  match n with
  | 0 => exact absurd hn (Nat.lt_irrefl 0)
  | 1 => exact cd_of_cdFam (S := S) (m := 1) (cellDecompositionFam_one (S := S)) A hA
  | (j + 2) =>
    exact cellDecomposition_of_piecewiseContinuity (S := S) (m := j + 2) (hpc (j + 1)) A hA

/-- **Lemma 4.1** (Barroero--Widmer, §4) from `PiecewiseContinuity` at every positive level. -/
theorem lemma_4_1_of_piecewiseContinuity_succ {m n : ℕ} (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hpc : ∀ m : ℕ, PiecewiseContinuity S (m + 1)) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_of_theorem36 S Z hZ (theorem36Hypothesis_of_piecewiseContinuity_succ hpc)

end CountingOMinimal

#print axioms CountingOMinimal.cellRefine_of_pc_lt
#print axioms CountingOMinimal.cellRefine_of_pc_le
#print axioms CountingOMinimal.piecewiseContinuity_all_of_cd_oc
#print axioms CountingOMinimal.piecewiseContinuity_succ_all_of_cd_oc
#print axioms CountingOMinimal.cellRefine_all_of_cd_oc
#print axioms CountingOMinimal.theorem36Hypothesis_of_piecewiseContinuity_succ
#print axioms CountingOMinimal.lemma_4_1_of_piecewiseContinuity_succ
#print axioms CountingOMinimal.exists_definableCellChart_point_image
#print axioms CountingOMinimal.IsCell.isCellImg_of
#print axioms CountingOMinimal.CellChartAux.injective
