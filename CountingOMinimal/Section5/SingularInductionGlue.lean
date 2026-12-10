/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the measure-theoretic glue for the singular-locus step of the general induction

Paper: Barroero–Widmer, IMRN 2014, §5, Proposition 5.6.  The induction
(`docs/plan.md`, run `smxg5ig3i`) is: a `C¹` definable image of a full-index `d`-cell splits into the
maximal-rank locus (finite-sheeted charts, no induction) and the rank-`< d` locus, whose image must be
`H^d`-null given the statement at all lower dimensions.  This file proves the *glue* of the second
half, so that only a rank parametrisation is left to supply.

* `H_eq_zero_of_ne_top_of_lt`, `isHJRctifiable_of_ne_top_of_lt` — finite `H^r` gives `H^d = 0` for
  `d > r`;
* `H_eq_zero_of_subset_iUnion_of_ne_top`, `..._of_ne_top_of_isLt` — a set covered by countably many
  sets of finite `H^r` (`r < d`) is `H^d`-null;
* `H_image_eq_zero_of_lipschitzOnWith_general`, `..._of_ne_top_of_lt`,
  `H_image_eq_zero_of_subset_iUnion_lower_dimensional_lipschitz` — the same after pushing through
  Lipschitz maps, in arbitrary source/target dimension;
* **`H_image_eq_zero_of_lower_dimensional_c1FullCell_cover`** — the precise step: if `f '' A` is
  covered by countably many images `(f ∘ Q r i) '' B r i` where each `B r i` is a **full-index
  `r`-cell** with `r < d`, each `f ∘ Q r i` is `C¹` and definable on it with bounded image, and the
  statement `C1FullCellVectorImageMeasureFiniteAt S r` holds for all `r < d`, then
  `H n d (f '' A) = 0`.

So the remaining content of the general induction is exactly: **cover the rank-`< d` locus by countably
many `C¹`-definable parametrisations from full-index lower-dimensional cells** (a rank
parametrisation / factorisation), everything else being proved.

Provenance: swarm `smxg5ig3i`, member m7; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.GeneralDimAssembly
import CountingOMinimal.Section5.LipschitzTransport

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Finiteness in a smaller Hausdorff dimension forces nullity in a larger one.
No rectifiability, measurability, or boundedness hypothesis is needed. -/
theorem H_eq_zero_of_ne_top_of_lt {n r d : ℕ} {A : Set (Space n)}
    (hfin : H n r A ≠ ⊤) (hrd : r < d) : H n d A = 0 := by
  rw [H_apply]
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top hrd
    (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) with hzero | htop
  · exact hzero
  · exact (hfin ((H_apply n r A).trans htop)).elim

/-- A set of finite lower-dimensional Hausdorff measure is HJ-rectifiable in
every larger dimension, since it is null there. -/
theorem isHJRctifiable_of_ne_top_of_lt {n r d : ℕ} {A : Set (Space n)}
    (hfin : H n r A ≠ ⊤) (hrd : r < d) : IsHJRctifiable A d :=
  isHJRctifiable_of_measure_eq_zero (H_eq_zero_of_ne_top_of_lt hfin hrd)

/-- A countable union of sets of finite `H^r` measure is `H^d`-null for
`r < d`. No measurability is required. -/
theorem H_eq_zero_of_subset_iUnion_of_ne_top {n r d : ℕ} {A : Set (Space n)}
    {ι : Type*} [Countable ι] {B : ι → Set (Space n)}
    (hcover : A ⊆ ⋃ i, B i) (hrd : r < d) (hfin : ∀ i, H n r (B i) ≠ ⊤) :
    H n d A = 0 := by
  apply measure_mono_null hcover
  apply measure_iUnion_null
  intro i
  exact H_eq_zero_of_ne_top_of_lt (hfin i) hrd

/-- Version with the lower Hausdorff dimension varying over `Fin d`. -/
theorem H_eq_zero_of_subset_iUnion_of_ne_top_of_isLt {n d : ℕ} {A : Set (Space n)}
    {ι : Fin d → Type*} [∀ r, Countable (ι r)]
    {B : ∀ r : Fin d, ι r → Set (Space n)}
    (hcover : A ⊆ ⋃ (r : Fin d), ⋃ (i : ι r), B r i)
    (hfin : ∀ (r : Fin d) (i : ι r), H n (r : ℕ) (B r i) ≠ ⊤) :
    H n d A = 0 := by
  apply measure_mono_null hcover
  apply measure_iUnion_null
  intro r
  apply measure_iUnion_null
  intro i
  exact H_eq_zero_of_ne_top_of_lt (hfin r i) r.isLt

/-- Lipschitz maps preserve Hausdorff nullity in the same dimension. -/
theorem H_image_eq_zero_of_lipschitzOnWith_general {k n d : ℕ} {B : Set (Space k)}
    {K : NNReal} {f : Space k → Space n} (hf : LipschitzOnWith K f B)
    (hB : H k d B = 0) : H n d (f '' B) = 0 := by
  apply le_antisymm _ zero_le
  calc
    H n d (f '' B) ≤ _ := H_image_le_of_lipschitzOnWith_general hf
    _ = 0 := by rw [hB, mul_zero]

/-- A lower-dimensional finite-measure set has null Lipschitz image in every
larger Hausdorff dimension. -/
theorem H_image_eq_zero_of_lipschitzOnWith_of_ne_top_of_lt
    {k n r d : ℕ} {B : Set (Space k)} {K : NNReal} {f : Space k → Space n}
    (hf : LipschitzOnWith K f B) (hfin : H k r B ≠ ⊤) (hrd : r < d) :
    H n d (f '' B) = 0 := by
  have himg : H n r (f '' B) ≠ ⊤ := H_image_ne_top_of_lipschitzOnWith_general hf hfin
  exact H_eq_zero_of_ne_top_of_lt himg hrd

/-- Measure-theoretic endpoint for the singular-locus induction: it suffices to
cover the source by countably many pieces on which the map is Lipschitz and the
piece has finite Hausdorff measure in some dimension strictly below `d`. The
Lipschitz constants and the lower dimensions may vary from piece to piece. -/
theorem H_image_eq_zero_of_subset_iUnion_lower_dimensional_lipschitz
    {k n d : ℕ} {ι : Type*} [Countable ι] {A : Set (Space k)}
    {B : ι → Set (Space k)} {f : Space k → Space n}
    (hA : A ⊆ ⋃ i, B i)
    (hB : ∀ i, ∃ (K : NNReal) (r : ℕ), r < d ∧
      LipschitzOnWith K f (B i) ∧ H k r (B i) ≠ ⊤) :
    H n d (f '' A) = 0 := by
  have hsub : f '' A ⊆ ⋃ i, f '' B i := by
    rw [← image_iUnion]
    exact image_mono hA
  apply measure_mono_null hsub
  apply measure_iUnion_null
  intro i
  obtain ⟨K, r, hrd, hf, hfin⟩ := hB i
  exact H_image_eq_zero_of_lipschitzOnWith_of_ne_top_of_lt hf hfin hrd

/-- Fixed-source-dimension form of the singular-locus induction endpoint. -/
theorem H_image_eq_zero_of_c1FullCell_cover
    (S : OMinStructure) {k n r d : ℕ} {A : Set (Space k)} {f : Space k → Space n}
    {ι : Type*} [Countable ι] {B : ι → Set (Space r)} {Q : ι → Space r → Space k}
    (hrd : r < d)
    (hcover : f '' A ⊆ ⋃ i, (f ∘ Q i) '' B i)
    (hcell : ∀ i, IsCell S r (B i) r)
    (hcont : ∀ i, ContDiffOn ℝ 1 (f ∘ Q i) (B i))
    (hdef : ∀ i, DMapOn S (B i) (f ∘ Q i))
    (hbdd : ∀ i, Bornology.IsBounded ((f ∘ Q i) '' B i))
    (hfin : C1FullCellVectorImageMeasureFiniteAt S r) :
    H n d (f '' A) = 0 := by
  apply H_eq_zero_of_subset_iUnion_of_ne_top hcover hrd
  intro i
  exact hfin (hcell i) (hcont i) (hdef i) (hbdd i)

/-- **Singular-locus induction endpoint.** Suppose the image is covered by
countably many families of `C¹` definable images of full-index cells, one
family for each source dimension `r < d`. If all those lower-dimensional
images have finite `H^r`, their union has zero `H^d` measure. No continuity or
definability of `Q r i` itself is required beyond what is visible in the
composed map `f ∘ Q r i`. -/
theorem H_image_eq_zero_of_lower_dimensional_c1FullCell_cover
    (S : OMinStructure) {k n d : ℕ} {A : Set (Space k)} {f : Space k → Space n}
    {ι : Fin d → Type*} [∀ r, Countable (ι r)]
    {B : ∀ r : Fin d, ι r → Set (Space (r : ℕ))}
    {Q : ∀ r : Fin d, ι r → Space (r : ℕ) → Space k}
    (hcover : f '' A ⊆ ⋃ (r : Fin d), ⋃ (i : ι r), (f ∘ Q r i) '' B r i)
    (hcell : ∀ (r : Fin d) (i : ι r), IsCell S (r : ℕ) (B r i) (r : ℕ))
    (hcont : ∀ (r : Fin d) (i : ι r), ContDiffOn ℝ 1 (f ∘ Q r i) (B r i))
    (hdef : ∀ (r : Fin d) (i : ι r), DMapOn S (B r i) (f ∘ Q r i))
    (hbdd : ∀ (r : Fin d) (i : ι r), Bornology.IsBounded ((f ∘ Q r i) '' B r i))
    (ih : ∀ r : ℕ, r < d → C1FullCellVectorImageMeasureFiniteAt S r) :
    H n d (f '' A) = 0 := by
  apply H_eq_zero_of_subset_iUnion_of_ne_top_of_isLt hcover
  intro r i
  exact ih (r : ℕ) r.isLt (hcell r i) (hcont r i) (hdef r i) (hbdd r i)

#print axioms CountingOMinimal.H_eq_zero_of_ne_top_of_lt
#print axioms CountingOMinimal.isHJRctifiable_of_ne_top_of_lt
#print axioms CountingOMinimal.H_eq_zero_of_subset_iUnion_of_ne_top
#print axioms CountingOMinimal.H_eq_zero_of_subset_iUnion_of_ne_top_of_isLt
#print axioms CountingOMinimal.H_image_eq_zero_of_lipschitzOnWith_general
#print axioms CountingOMinimal.H_image_eq_zero_of_lipschitzOnWith_of_ne_top_of_lt
#print axioms CountingOMinimal.H_image_eq_zero_of_subset_iUnion_lower_dimensional_lipschitz
#print axioms CountingOMinimal.H_image_eq_zero_of_c1FullCell_cover
#print axioms CountingOMinimal.H_image_eq_zero_of_lower_dimensional_c1FullCell_cover

end
end CountingOMinimal
