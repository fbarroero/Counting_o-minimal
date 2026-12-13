/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: local-to-global glue for Hausdorff-null and finite-measure images

Paper: Barroero–Widmer, IMRN 2014, §5, Proposition 5.6.  The general induction is local: on a small
piece of the domain a `C¹` map is controlled.  This file supplies the passage from local statements to
global ones, for both nullity and finiteness, and in arbitrary ambient dimension.

* **nullity**: `measure_image_eq_zero_of_countable_cover`, `measure_image_eq_zero_of_locally`,
  `measure_image_eq_zero_of_locally_nhds`, `measure_image_eq_zero_of_locally_image` — if every point
  has a neighbourhood on which the image is null (or is covered by countably many such charts), the
  whole image is null; with the `H` and project-measure forms `H_image_eq_zero_of_locally`,
  `H_image_eq_zero_of_locally_nhds`, `H_image_eq_zero_of_countable_cover`,
  `H_image_eq_zero_of_countable_cover_ne_top`, and the varying-dimension version
  `H_image_eq_zero_of_countable_cover_ne_top_varying`;
* **finiteness**: `measure_image_ne_top_of_finite_cover`, `H_image_ne_top_of_finite_cover`,
  `H_image_ne_top_of_isCompact_of_locally`, `measure_image_ne_top_of_isCompact_of_locally` — from
  finitely many pieces, or from a local statement plus compactness;
* `measure_eq_zero_of_ne_top_of_lt` — finite `H^r` implies `H^d = 0` for `d > r`, with no
  rectifiability or measurability assumption.

This is the passage the singular-locus argument needs in order to use a *local* rank estimate, and it
is independent of which rank argument is used.

Provenance: swarm `smxg5ig3i`, member m1; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import Extras.Supplements.Section5.ZeroDerivativeNull

namespace CountingOMinimal

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

/-- A countable cover by subsets with null images has null image. -/
theorem measure_image_eq_zero_of_countable_cover
    {α β ι : Type*} [MeasurableSpace β] [Countable ι]
    {μ : Measure β} {B : Set α} {f : α → β} {t : ι → Set α}
    (hBcover : B ⊆ ⋃ i, t i)
    (hnull : ∀ i, μ (f '' (B ∩ t i)) = 0) :
    μ (f '' B) = 0 := by
  have hcover : (⋃ i, B ∩ t i) = B := by
    rw [← inter_iUnion, inter_eq_left]
    exact hBcover
  calc
    μ (f '' B) = μ (⋃ i, f '' (B ∩ t i)) := by
      rw [← image_iUnion, hcover]
    _ = 0 := measure_iUnion_null hnull

/-- Nullity of images is local on a second-countable source. -/
theorem measure_image_eq_zero_of_locally
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace β] {μ : Measure β} {B : Set α} {f : α → β}
    (hlocal : ∀ x ∈ B, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧
      μ (f '' (B ∩ U)) = 0) :
    μ (f '' B) = 0 := by
  have hlocal' : ∀ x : B, ∃ U : Set α, IsOpen U ∧ x.1 ∈ U ∧
      μ (f '' (B ∩ U)) = 0 := fun x => hlocal x.1 x.2
  choose U hUopen hxU hUnull using hlocal'
  obtain ⟨T, hTc, hTunion⟩ :=
    TopologicalSpace.isOpen_iUnion_countable U hUopen
  apply measure_mono_null
    (show f '' B ⊆ ⋃ x ∈ T, f '' (B ∩ U x) from ?_)
    ((measure_biUnion_null_iff hTc).2 (fun x _ => hUnull x))
  rintro y ⟨x, hxB, rfl⟩
  have hxall : x ∈ ⋃ z : B, U z :=
    mem_iUnion.mpr ⟨⟨x, hxB⟩, hxU ⟨x, hxB⟩⟩
  have hxsub : x ∈ ⋃ z ∈ T, U z := by
    rw [hTunion]
    exact hxall
  obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.mp hxsub
  exact mem_iUnion₂.mpr ⟨z, hzT, x, ⟨hxB, hxz⟩, rfl⟩

/-- Neighbourhood form of local nullity of images. -/
theorem measure_image_eq_zero_of_locally_nhds
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace β] {μ : Measure β} {B : Set α} {f : α → β}
    (hlocal : ∀ x ∈ B, ∃ U : Set α, U ∈ 𝓝 x ∧
      μ (f '' (B ∩ U)) = 0) :
    μ (f '' B) = 0 := by
  apply measure_image_eq_zero_of_locally
  intro x hx
  obtain ⟨U, hUmem, hUnull⟩ := hlocal x hx
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hUmem
  refine ⟨V, hVopen, hxV, measure_mono_null ?_ hUnull⟩
  exact image_mono (fun _ hy => ⟨hy.1, hVU hy.2⟩)

/-- A convenient variant where the whole open patch, rather than its
intersection with `B`, is known to have null image. -/
theorem measure_image_eq_zero_of_locally_image
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [MeasurableSpace β] {μ : Measure β} {B : Set α} {f : α → β}
    (hlocal : ∀ x ∈ B, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧ μ (f '' U) = 0) :
    μ (f '' B) = 0 := by
  apply measure_image_eq_zero_of_locally
  intro x hx
  obtain ⟨U, hUopen, hxU, hUnull⟩ := hlocal x hx
  exact ⟨U, hUopen, hxU,
    measure_mono_null (image_mono inter_subset_right) hUnull⟩

/-- Finite-cover assembly of image-measure finiteness. -/
theorem measure_image_ne_top_of_finite_cover
    {α β ι : Type*} [MeasurableSpace β]
    {μ : Measure β} {B : Set α} {f : α → β} {t : ι → Set α} {T : Set ι}
    (hT : T.Finite) (hBcover : B ⊆ ⋃ i ∈ T, t i)
    (hfin : ∀ i ∈ T, μ (f '' (B ∩ t i)) ≠ ∞) :
    μ (f '' B) ≠ ∞ := by
  apply ne_top_of_le_ne_top (measure_biUnion_ne_top hT hfin) (measure_mono ?_)
  rintro y ⟨x, hxB, rfl⟩
  obtain ⟨i, hiT, hxi⟩ := mem_iUnion₂.mp (hBcover hxB)
  exact mem_iUnion₂.mpr ⟨i, hiT, x, ⟨hxB, hxi⟩, rfl⟩

/-- Hausdorff-measure form of countable null-cover assembly. -/
theorem H_image_eq_zero_of_countable_cover
    {d m : ℕ} {ι : Type*} [Countable ι]
    {B : Set (Space d)} {G : Space d → Space m} {t : ι → Set (Space d)}
    (hBcover : B ⊆ ⋃ i, t i)
    (hnull : ∀ i, H m d (G '' (B ∩ t i)) = 0) :
    H m d (G '' B) = 0 :=
  measure_image_eq_zero_of_countable_cover hBcover hnull

/-- Hausdorff-measure form of Lindelöf local-nullity assembly. -/
theorem H_image_eq_zero_of_locally
    {d m : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    (hlocal : ∀ x ∈ B, ∃ U : Set (Space d), IsOpen U ∧ x ∈ U ∧
      H m d (G '' (B ∩ U)) = 0) :
    H m d (G '' B) = 0 :=
  measure_image_eq_zero_of_locally hlocal

/-- Hausdorff-measure form of neighbourhood-local nullity assembly. -/
theorem H_image_eq_zero_of_locally_nhds
    {d m : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    (hlocal : ∀ x ∈ B, ∃ U : Set (Space d), U ∈ 𝓝 x ∧
      H m d (G '' (B ∩ U)) = 0) :
    H m d (G '' B) = 0 :=
  measure_image_eq_zero_of_locally_nhds hlocal

/-- Hausdorff-measure finiteness assembles over an arbitrary finite cover. -/
theorem H_image_ne_top_of_finite_cover
    {d m : ℕ} {ι : Type*} {B : Set (Space d)} {G : Space d → Space m}
    {t : ι → Set (Space d)} {T : Set ι}
    (hT : T.Finite) (hBcover : B ⊆ ⋃ i ∈ T, t i)
    (hfin : ∀ i ∈ T, H m d (G '' (B ∩ t i)) ≠ ∞) :
    H m d (G '' B) ≠ ∞ :=
  measure_image_ne_top_of_finite_cover hT hBcover hfin

/-- Finiteness at one Hausdorff dimension implies nullity at every strictly
larger dimension.  In contrast with rectifiability-based higher-nullity lemmas,
no geometric structure of `A` is required. -/
theorem measure_eq_zero_of_ne_top_of_lt {n e j : ℕ} {A : Set (Space n)}
    (hA : H n e A ≠ ∞) (hej : e < j) : H n j A = 0 := by
  rw [H_apply]
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top hej
    (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) with hzero | htop
  · exact hzero
  · exact (hA ((H_apply n e A).trans htop)).elim

/-- The induction-step nullity estimate for a countable cover: finiteness of
all piece images in a fixed lower Hausdorff dimension gives nullity in `d`. -/
theorem H_image_eq_zero_of_countable_cover_ne_top
    {d m r : ℕ} {ι : Type*} [Countable ι]
    {B : Set (Space d)} {G : Space d → Space m} {t : ι → Set (Space d)}
    (hrd : r < d) (hBcover : B ⊆ ⋃ i, t i)
    (hfin : ∀ i, H m r (G '' (B ∩ t i)) ≠ ∞) :
    H m d (G '' B) = 0 := by
  apply H_image_eq_zero_of_countable_cover hBcover
  exact fun i => measure_eq_zero_of_ne_top_of_lt (hfin i) hrd

/-- The local form of the induction-step nullity estimate.  It needs no
rectifiability or definability hypothesis on the chart images. -/
theorem H_image_eq_zero_of_locally_ne_top
    {d m r : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    (hrd : r < d)
    (hlocal : ∀ x ∈ B, ∃ U : Set (Space d), IsOpen U ∧ x ∈ U ∧
      H m r (G '' (B ∩ U)) ≠ ∞) :
    H m d (G '' B) = 0 := by
  apply H_image_eq_zero_of_locally
  intro x hx
  obtain ⟨U, hUopen, hxU, hfin⟩ := hlocal x hx
  exact ⟨U, hUopen, hxU, measure_eq_zero_of_ne_top_of_lt hfin hrd⟩

/-- Neighbourhood form of the lower-dimensional local-finiteness estimate. -/
theorem H_image_eq_zero_of_locally_nhds_ne_top
    {d m r : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    (hrd : r < d)
    (hlocal : ∀ x ∈ B, ∃ U : Set (Space d), U ∈ 𝓝 x ∧
      H m r (G '' (B ∩ U)) ≠ ∞) :
    H m d (G '' B) = 0 := by
  apply H_image_eq_zero_of_locally_nhds
  intro x hx
  obtain ⟨U, hUmem, hfin⟩ := hlocal x hx
  exact ⟨U, hUmem, measure_eq_zero_of_ne_top_of_lt hfin hrd⟩

/-- Countable-cover nullity when the lower Hausdorff dimension is allowed to
vary from piece to piece. -/
theorem H_image_eq_zero_of_countable_cover_ne_top_varying
    {d m : ℕ} {ι : Type*} [Countable ι]
    {B : Set (Space d)} {G : Space d → Space m} {t : ι → Set (Space d)}
    {r : ι → ℕ} (hrd : ∀ i, r i < d) (hBcover : B ⊆ ⋃ i, t i)
    (hfin : ∀ i, H m (r i) (G '' (B ∩ t i)) ≠ ∞) :
    H m d (G '' B) = 0 := by
  apply H_image_eq_zero_of_countable_cover hBcover
  exact fun i => measure_eq_zero_of_ne_top_of_lt (hfin i) (hrd i)

/-- Pointwise-local nullity when different constant-rank charts have different
lower dimensions. -/
theorem H_image_eq_zero_of_locally_exists_ne_top
    {d m : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    (hlocal : ∀ x ∈ B, ∃ (r : ℕ) (U : Set (Space d)), r < d ∧ IsOpen U ∧ x ∈ U ∧
      H m r (G '' (B ∩ U)) ≠ ∞) :
    H m d (G '' B) = 0 := by
  apply H_image_eq_zero_of_locally
  intro x hx
  obtain ⟨r, U, hrd, hUopen, hxU, hfin⟩ := hlocal x hx
  exact ⟨U, hUopen, hxU, measure_eq_zero_of_ne_top_of_lt hfin hrd⟩

/-- On a compact source, pointwise-local image finiteness gives global image
finiteness: compactness supplies a finite subcover. -/
theorem measure_image_ne_top_of_isCompact_of_locally
    {α β : Type*} [TopologicalSpace α] [MeasurableSpace β]
    {μ : Measure β} {K : Set α} {f : α → β} (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧
      μ (f '' (K ∩ U)) ≠ ∞) :
    μ (f '' K) ≠ ∞ := by
  have hlocal' : ∀ x : K, ∃ U : Set α, IsOpen U ∧ x.1 ∈ U ∧
      μ (f '' (K ∩ U)) ≠ ∞ := fun x => hlocal x.1 x.2
  choose U hUopen hxU hUfin using hlocal'
  have hKcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U hUopen hKcover
  apply measure_image_ne_top_of_finite_cover (T := (T : Set K)) T.finite_toSet
  · simpa using hT
  · exact fun i _ => hUfin i

/-- Hausdorff-measure form of compact local-to-global finiteness. -/
theorem H_image_ne_top_of_isCompact_of_locally
    {d m : ℕ} {K : Set (Space d)} {G : Space d → Space m} (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ U : Set (Space d), IsOpen U ∧ x ∈ U ∧
      H m d (G '' (K ∩ U)) ≠ ∞) :
    H m d (G '' K) ≠ ∞ :=
  measure_image_ne_top_of_isCompact_of_locally hK hlocal

#print axioms CountingOMinimal.H_image_eq_zero_of_countable_cover_ne_top_varying
#print axioms CountingOMinimal.H_image_eq_zero_of_locally_exists_ne_top
#print axioms CountingOMinimal.measure_image_ne_top_of_isCompact_of_locally
#print axioms CountingOMinimal.H_image_ne_top_of_isCompact_of_locally
#print axioms CountingOMinimal.measure_eq_zero_of_ne_top_of_lt
#print axioms CountingOMinimal.H_image_eq_zero_of_countable_cover_ne_top
#print axioms CountingOMinimal.H_image_eq_zero_of_locally_ne_top
#print axioms CountingOMinimal.H_image_eq_zero_of_locally_nhds_ne_top
#print axioms CountingOMinimal.measure_image_eq_zero_of_countable_cover
#print axioms CountingOMinimal.measure_image_eq_zero_of_locally
#print axioms CountingOMinimal.measure_image_eq_zero_of_locally_nhds
#print axioms CountingOMinimal.measure_image_eq_zero_of_locally_image
#print axioms CountingOMinimal.measure_image_ne_top_of_finite_cover
#print axioms CountingOMinimal.H_image_eq_zero_of_countable_cover
#print axioms CountingOMinimal.H_image_eq_zero_of_locally
#print axioms CountingOMinimal.H_image_eq_zero_of_locally_nhds
#print axioms CountingOMinimal.H_image_ne_top_of_finite_cover

end
end CountingOMinimal
