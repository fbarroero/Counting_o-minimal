/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the Crofton target, reduced to the *ordinary point* multiplicity

Paper context: §5, Proposition 5.6; Theorem 5.7 (Federer 3.2.27); `Extras/Supplements/Section5/MinimalCrofton.lean`.

Two findings, both machine-checked here.

**1. Component multiplicities do not assemble.**  For `A = A₁ ∪ A₂` the number of connected
components of a fibre satisfies `N_A ≤ N_{A₁} + N_{A₂}` (components can merge across the pieces), so the
sum of the *component* integrals over the pieces only gives `RHS(A) ≤ RHS(A₁) + RHS(A₂)` — the wrong
direction for the assembly `H²(A) ≤ H²(A₁) + H²(A₂) ≤ Σ RHS(Aᵢ)`.  So piecewise Crofton does **not**
combine by naive finite-union subadditivity, and countable exhaustion inherits the same defect
(recorded as a dead end on the swarm board).

**2. But component multiplicity is almost everywhere the ordinary cardinality.**  For any bounded
Lipschitz planar map on an arbitrary (possibly non-measurable) domain, the parameters with infinite
restricted fibre form a null set — proved from a global finite-dimensional Lipschitz extension,
accumulation of an infinite fibre, `HasFDerivAt.eventually_ne`, Rademacher and Sard
(`volume_infinite_fiber_eq_zero_of_lipschitzOnWith_planar`).  Consequently
`volume_infinite_coordinateSlice_eq_zero_of_isJRectifiable`, and for a bounded definable `A` of
dimension `≤ 2` the same for `A` itself; hence
`componentMultiplicity_eq_encard_ae_of_moduloNull` and
`lintegral_componentMultiplicity_eq_pointMultiplicity`: the component integral **equals** the point
(cardinality) integral.

So `H_le_coordinateComponentMultiplicitySum_of_point_of_uniformComponents` and
`H_le_coordinateComponentMultiplicitySum_of_point_definable_dim_le_two` prove the component Crofton
inequality from the **ordinary point-multiplicity Crofton inequality for the same set**:

`H n 2 A ≤ Σ_{I : Fin 2 ↪ Fin n} ∫⁻ y, pointMultiplicity A I y`

with rectifiability modulo null *derived* (not assumed) from `dim ≤ 2`
(`direct_isJRectifiableModuloNull_definable_of_dim_le_two`), and no separate fibre-regularisation or
boundedness gap left.  The remaining input is exactly the analytic point-area estimate — the
Banach-indicatrix form of Federer's inequality, which is the form an area formula provides.

Provenance: swarm `smxfw6llt`, member m4; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.CroftonFiniteness
import CountingOMinimal.Section5.LipschitzTransport
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- A countable subset of a T3.5 space has as many connected components as points. -/
lemma encard_connectedComponents_of_countable {α : Type*} [TopologicalSpace α]
    [T35Space α] {s : Set α} (hs : s.Countable) :
    ENat.card (ConnectedComponents ↥s) = s.encard := by
  have : TotallyDisconnectedSpace ↥s :=
    totallyDisconnectedSpace_subtype_iff.2 hs.isTotallyDisconnected
  have hbij : Bijective (fun x : ↥s => (⟦x⟧ : ConnectedComponents ↥s)) := by
    refine ⟨fun x y h => ?_, fun C => ?_⟩
    · have h1 : connectedComponent x = connectedComponent y := Quotient.exact h
      rw [connectedComponent_eq_singleton, connectedComponent_eq_singleton] at h1
      simpa using h1
    · obtain ⟨x, hx⟩ := Quot.exists_rep C
      exact ⟨x, hx⟩
  calc
    ENat.card (ConnectedComponents ↥s) = ENat.card ↥s :=
      ENat.card_congr (Equiv.ofBijective _ hbij).symm
    _ = s.encard := ENat.card_coe_set_eq s

/-- For a Lipschitz map on a bounded planar set, the parameters whose restricted
fibre is infinite form a volume-null set.  The domain need not be measurable. -/
lemma volume_infinite_fiber_eq_zero_of_lipschitzOnWith_planar {K : NNReal}
    {B : Set (Space 2)} {f : Space 2 → Space 2}
    (hB : IsBounded B) (hf : LipschitzOnWith K f B) :
    volume {y | (B ∩ f ⁻¹' {y}).Infinite} = 0 := by
  obtain ⟨g, hg, hgf⟩ := hf.extend_finite_dimension
  have hfiber (y : Space 2) : B ∩ f ⁻¹' {y} = B ∩ g ⁻¹' {y} := by
    ext x
    by_cases hx : x ∈ B
    · simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      rw [hgf hx]
    · simp [hx]
  simp_rw [hfiber]
  let N : Set (Space 2) := {x | ¬ DifferentiableAt ℝ g x}
  let Z : Set (Space 2) := {x | DifferentiableAt ℝ g x ∧ (fderiv ℝ g x).det = 0}
  have hN : volume N = 0 := by
    rw [show N = {x | ¬ DifferentiableAt ℝ g x} from rfl, ← ae_iff]
    exact hg.ae_differentiableAt
  have hNimg : volume (g '' N) = 0 := by
    have hle := H_image_le_of_lipschitzOnWith (d := 2) (n := 2) (B := N)
      hg.lipschitzOnWith
    simp only [hN, mul_zero] at hle
    rw [← H_card_eq_volume_proved]
    exact nonpos_iff_eq_zero.1 hle
  have hZimg : volume (g '' Z) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ g x)
    · intro x hx
      exact hx.1.hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact hx.2
  have hsubset : {y | (B ∩ g ⁻¹' {y}).Infinite} ⊆ g '' Z ∪ g '' N := by
    intro y hy
    let F : Set (Space 2) := B ∩ g ⁻¹' {y}
    have hFsub : F ⊆ closure B :=
      (inter_subset_left.trans subset_closure)
    obtain ⟨x, -, hacc⟩ := hy.exists_accPt_of_subset_isCompact
      hB.isCompact_closure hFsub
    have hxcl : x ∈ closure B := closure_mono inter_subset_left
      (by
        rw [mem_closure_iff_frequently]
        exact (accPt_iff_frequently_nhdsNE.1 hacc).filter_mono nhdsWithin_le_nhds)
    have hxclF : x ∈ closure F := by
      rw [mem_closure_iff_frequently]
      exact (accPt_iff_frequently_nhdsNE.1 hacc).filter_mono nhdsWithin_le_nhds
    have hfximage : g x ∈ closure (g '' F) :=
      mem_closure_image hg.continuous.continuousAt hxclF
    have hFimage : g '' F ⊆ {y} := by
      rintro z ⟨w, hw, rfl⟩
      exact hw.2
    have hfx : g x = y := by
      have : g x ∈ {y} := (closure_minimal hFimage isClosed_singleton) hfximage
      exact this
    by_cases hxg : DifferentiableAt ℝ g x
    · have hxZ : x ∈ Z := by
        refine ⟨hxg, ?_⟩
        by_contra hdet
        have hker : (fderiv ℝ g x).toLinearMap.ker = ⊥ := by
          by_contra hk
          exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk)
        obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith
          (fderiv ℝ g x).toLinearMap hker
        have hev : ∀ᶠ z in 𝓝[≠] x, g z ≠ y :=
          hxg.hasFDerivAt.eventually_ne (c := y) ⟨C, hC⟩
        have hfreq : ∃ᶠ z in 𝓝[≠] x, z ∈ F :=
          accPt_iff_frequently_nhdsNE.1 hacc
        have hfalse : ∃ᶠ z in 𝓝[≠] x, False :=
          (hfreq.and_eventually hev).mono fun z hz => hz.2 hz.1.2
        simp at hfalse
      exact Or.inl ⟨x, hxZ, hfx⟩
    · exact Or.inr ⟨x, hxg, hfx⟩
  exact measure_mono_null hsubset (measure_union_null hZimg hNimg)

/-- Ambient slices of an image are images of the corresponding restricted domain fibres. -/
lemma coordinateSlice_image {n d : ℕ} {B : Set (Space d)} {f : Space d → Space n}
    (I : Fin 2 ↪ Fin n) (y : Space 2) :
    coordinateSlice (f '' B) I y =
      f '' (B ∩ (fun x => coordinateProjection I (f x)) ⁻¹' {y}) := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hy⟩

/-- One bounded Lipschitz rectifiable piece has infinite coordinate slices only
on a volume-null parameter set. -/
lemma volume_infinite_coordinateSlice_eq_zero_of_isJRectifiable {n : ℕ}
    {A : Set (Space n)} (hA : IsJRectifiable A 2) (I : Fin 2 ↪ Fin n) :
    volume {y | (coordinateSlice A I y).Infinite} = 0 := by
  obtain ⟨B, K, f, hB, hf, rfl⟩ := hA
  have hplan := volume_infinite_fiber_eq_zero_of_lipschitzOnWith_planar
    (B := B) (f := fun x => coordinateProjection I (f x)) hB
    ((lipschitzWith_coordinateProjection I).comp_lipschitzOnWith hf)
  apply measure_mono_null ?_ hplan
  intro y hy hfin
  apply hy
  rw [coordinateSlice_image]
  exact hfin.image _

/-- Modulo-null rectifiability plus a uniform component bound forces infinite
coordinate slices to occur only on a volume-null parameter set. -/
lemma volume_infinite_coordinateSlice_eq_zero_of_moduloNull {n : ℕ}
    {A : Set (Space n)} (hA : IsJRectifiableModuloNull A 2) (I : Fin 2 ↪ Fin n)
    (hcomp : ∃ M : ℕ, ∀ y, componentMultiplicity A I y ≤ M) :
    volume {y | (coordinateSlice A I y).Infinite} = 0 := by
  obtain ⟨T, hTc, hTrect, hAT, hTA⟩ := hA
  let R : Set (Space n) := A \ ⋃₀ T
  let U : Set (Space 2) := ⋃ B ∈ T, {y | (coordinateSlice B I y).Infinite}
  have hTnull : volume U = 0 := by
    apply (measure_biUnion_null_iff hTc).2
    intro B hBT
    exact volume_infinite_coordinateSlice_eq_zero_of_isJRectifiable (hTrect B hBT) I
  have hRnull : volume (coordinateProjection I '' R) = 0 := by
    have hle := H_image_le_of_lipschitzOnWith_general (m := n) (n := 2) (j := 2)
      (B := R) (lipschitzWith_coordinateProjection I).lipschitzOnWith
    have hR : H n 2 R = 0 := hAT
    simp only [hR, mul_zero] at hle
    rw [← H_card_eq_volume_proved]
    exact nonpos_iff_eq_zero.1 hle
  apply measure_mono_null ?_ (measure_union_null hTnull hRnull)
  intro y hy
  by_contra hnot
  have hyU : y ∉ U := fun h => hnot (Or.inl h)
  have hyR : y ∉ coordinateProjection I '' R := fun h => hnot (Or.inr h)
  have hBfin (B : Set (Space n)) (hBT : B ∈ T) :
      (coordinateSlice B I y).Finite := by
    by_contra hinf
    exact hyU (Set.mem_biUnion hBT hinf)
  have hsub : coordinateSlice A I y ⊆
      ⋃ B ∈ T, coordinateSlice B I y := by
    intro x hx
    have hxT : x ∈ ⋃₀ T := by
      by_contra hxT
      apply hyR
      exact ⟨x, ⟨hx.1, hxT⟩, hx.2⟩
    obtain ⟨B, hBT, hxB⟩ := hxT
    exact Set.mem_biUnion hBT ⟨hxB, hx.2⟩
  have hcount : (coordinateSlice A I y).Countable := by
    apply (hTc.biUnion (fun B hBT => (hBfin B hBT).countable)).mono
    exact hsub
  obtain ⟨M, hM⟩ := hcomp
  have htop : componentMultiplicity A I y = ⊤ := by
    unfold componentMultiplicity
    rw [encard_connectedComponents_of_countable hcount, Set.encard_eq_top hy]
    rfl
  have hle := hM y
  rw [htop] at hle
  exact (not_le_of_gt (by exact ENNReal.coe_lt_top)) hle

/-- Definability supplies the uniform component bound used in the preceding theorem. -/
lemma volume_infinite_coordinateSlice_eq_zero_of_definable (S : OMinStructure)
    {n : ℕ} (hn : 0 < n) {A : Set (Space n)} (hdef : S.Definable n A)
    (hA : IsJRectifiableModuloNull A 2) (I : Fin 2 ↪ Fin n) :
    volume {y | (coordinateSlice A I y).Infinite} = 0 :=
  volume_infinite_coordinateSlice_eq_zero_of_moduloNull hA I
    (exists_componentMultiplicity_bound S hn hdef I)

/-- Component multiplicity agrees with ordinary fibre cardinality almost everywhere
under modulo-null rectifiability and a uniform component bound. -/
lemma componentMultiplicity_eq_encard_ae_of_moduloNull {n : ℕ}
    {A : Set (Space n)} (hA : IsJRectifiableModuloNull A 2) (I : Fin 2 ↪ Fin n)
    (hcomp : ∃ M : ℕ, ∀ y, componentMultiplicity A I y ≤ M) :
    ∀ᵐ y, componentMultiplicity A I y = (coordinateSlice A I y).encard := by
  have hnull := volume_infinite_coordinateSlice_eq_zero_of_moduloNull hA I hcomp
  have hfin : ∀ᵐ y, (coordinateSlice A I y).Finite := by
    rw [ae_iff]
    exact hnull
  filter_upwards [hfin] with y hy
  exact componentMultiplicity_eq_encard_of_finite I hy

/-- Every cell of index at most two is `H²`-rectifiable modulo null sets.
This is the direct cell-decomposition input used below; local prefix avoids a
name clash with the independently developed capstone audit. -/
lemma direct_isJRectifiableModuloNull_cell_at_two (S : OMinStructure)
    {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) (hd : d ≤ 2) :
    IsJRectifiableModuloNull C 2 := by
  have hreg : ∀ k : ℕ, 1 ≤ k → k ≤ d → C1RefinedBase S k := by
    intro k hk hkd
    have hk2 : k ≤ 2 := hkd.trans hd
    have hk' : k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl
    · exact c1RefinedBase_one
    · exact DefinableFDeriv.c1RefinedBase_two_proved S
  have hrect := isJRectifiableModuloNull_cell S hreg hC
  by_cases hd2 : d = 2
  · simpa [hd2] using hrect
  · exact isJRectifiableModuloNull_of_measure_eq_zero
      (hrect.higher_measure_eq_zero (by omega))

/-- Direct cell decomposition removes rectifiability as a separate hypothesis
for definable sets of dimension at most two. -/
lemma direct_isJRectifiableModuloNull_definable_of_dim_le_two (S : OMinStructure)
    {n : ℕ} (hn : 0 < n) {A : Set (Space n)} (hA : S.Definable n A)
    (hdim : dim S n A ≤ (2 : WithBot ℕ)) : IsJRectifiableModuloNull A 2 := by
  classical
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hA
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
  apply isJRectifiableModuloNull_sUnion_finset
  intro C hCE
  have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
  obtain ⟨d, hC⟩ := hDcell C hdata.1
  have hd : d ≤ 2 := by
    exact_mod_cast (le_dim_of_cell hC hdata.2).trans hdim
  exact direct_isJRectifiableModuloNull_cell_at_two S hC hd

/-- Infinite fibres are parameter-null for the exact direct-definable class. -/
lemma volume_infinite_coordinateSlice_eq_zero_of_definable_dim_le_two
    (S : OMinStructure) {n : ℕ} (hn : 0 < n) {A : Set (Space n)}
    (hdef : S.Definable n A) (hdim : dim S n A ≤ (2 : WithBot ℕ))
    (I : Fin 2 ↪ Fin n) :
    volume {y | (coordinateSlice A I y).Infinite} = 0 :=
  volume_infinite_coordinateSlice_eq_zero_of_definable S hn hdef
    (direct_isJRectifiableModuloNull_definable_of_dim_le_two S hn hdef hdim) I

/-- Ordinary (unregularized) point multiplicity of a coordinate fibre. -/
def pointMultiplicity {n : ℕ} (A : Set (Space n)) (I : Fin 2 ↪ Fin n)
    (y : Space 2) : ℝ≥0∞ :=
  (ENat.card ↥(coordinateSlice A I y) : ℝ≥0∞)

/-- Under a uniform component bound, the component and point integrals coincide. -/
lemma lintegral_componentMultiplicity_eq_pointMultiplicity {n : ℕ}
    {A : Set (Space n)} (hA : IsJRectifiableModuloNull A 2) (I : Fin 2 ↪ Fin n)
    (hcomp : ∃ M : ℕ, ∀ y, componentMultiplicity A I y ≤ M) :
    (∫⁻ y, componentMultiplicity A I y) = ∫⁻ y, pointMultiplicity A I y := by
  apply lintegral_congr_ae
  filter_upwards [componentMultiplicity_eq_encard_ae_of_moduloNull hA I hcomp] with y hy
  simpa [pointMultiplicity] using hy

/-- The ordinary point inequality for one set implies its component inequality
whenever every coordinate family has uniformly bounded component multiplicity. -/
theorem H_le_coordinateComponentMultiplicitySum_of_point_of_uniformComponents
    {n : ℕ} {A : Set (Space n)}
    (hpoint : H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity A I y)
    (hA : IsJRectifiableModuloNull A 2)
    (hcomp : ∀ I : Fin 2 ↪ Fin n,
      ∃ M : ℕ, ∀ y, componentMultiplicity A I y ≤ M) :
    H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y := by
  calc
    H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity A I y := hpoint
    _ = ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y := by
      apply Finset.sum_congr rfl
      intro I _
      exact (lintegral_componentMultiplicity_eq_pointMultiplicity hA I (hcomp I)).symm

/-- Definable special case: the point inequality for the same set implies its
component inequality. -/
theorem H_le_coordinateComponentMultiplicitySum_of_point_definable
    (S : OMinStructure) {n : ℕ} (hn : 0 < n) {A : Set (Space n)}
    (hdef : S.Definable n A) (hA : IsJRectifiableModuloNull A 2)
    (hpoint : H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity A I y) :
    H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y :=
  H_le_coordinateComponentMultiplicitySum_of_point_of_uniformComponents hpoint hA
    (fun I => exists_componentMultiplicity_bound S hn hdef I)

/-- The same reduction for the direct class of definable sets of dimension at most two.
Rectifiability is discharged by cell decomposition. -/
theorem H_le_coordinateComponentMultiplicitySum_of_point_definable_dim_le_two
    (S : OMinStructure) {n : ℕ} (hn : 0 < n) {A : Set (Space n)}
    (hdef : S.Definable n A) (hdim : dim S n A ≤ (2 : WithBot ℕ))
    (hpoint : H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity A I y) :
    H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y :=
  H_le_coordinateComponentMultiplicitySum_of_point_definable S hn hdef
    (direct_isJRectifiableModuloNull_definable_of_dim_le_two S hn hdef hdim) hpoint

#print axioms direct_isJRectifiableModuloNull_cell_at_two
#print axioms direct_isJRectifiableModuloNull_definable_of_dim_le_two
#print axioms volume_infinite_coordinateSlice_eq_zero_of_definable_dim_le_two
#print axioms H_le_coordinateComponentMultiplicitySum_of_point_definable_dim_le_two

#print axioms encard_connectedComponents_of_countable
#print axioms volume_infinite_fiber_eq_zero_of_lipschitzOnWith_planar
#print axioms volume_infinite_coordinateSlice_eq_zero_of_isJRectifiable
#print axioms volume_infinite_coordinateSlice_eq_zero_of_moduloNull
#print axioms volume_infinite_coordinateSlice_eq_zero_of_definable
#print axioms componentMultiplicity_eq_encard_ae_of_moduloNull
#print axioms lintegral_componentMultiplicity_eq_pointMultiplicity
#print axioms H_le_coordinateComponentMultiplicitySum_of_point_of_uniformComponents
#print axioms H_le_coordinateComponentMultiplicitySum_of_point_definable

end

end CountingOMinimal.CroftonFiniteness
