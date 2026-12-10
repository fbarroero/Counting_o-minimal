/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: equation (5.2) in every dimension, and Lemma 5.8 from the upper half of Federer's theorem

Equation (5.2) is the multiplicity step of the paper's proof of Lemma 5.8:

  `∫ N(π_I | Z_T, y) dL^j y ≤ E_I · Vol_j(π_I (Z_T))`, with `E_I` depending only on the family.

* `eq_5_2_proved` — **(5.2) verbatim, every `m, n, j`**, with a natural-number constant: proves the
  parametrised uniform bound on the component multiplicity (`Corollary 3.13`,
  `hasUniformFiniteness`), derives the a.e. equality of the actual multiplicity with the component
  multiplicity from the unconditional cell rectification, and integrates.  This is the statement
  `Section5Area.lean`'s `eq_5_2` records as a `sorry`.
* `lemma_5_8_of_pointCrofton` — **Lemma 5.8 from the point-Crofton inequality**
  `H^j(A) ≤ ∑_I fiberIntegral I A` on each fibre: (5.2) supplies both the projected volumes and the
  family-independent constants.
* `RectifiablePointCroftonUpper` — the upper half of Theorem 5.7 (Federer 3.2.27) as a single `Prop`
  for one `(H^j, j)`-rectifiable set: no family, no constants, no uniformity.  **Careful: in this
  literal form it is FALSE** — `IsHJRctifiable` does not require `A` to be measurable, and `∫⁻` of a
  non-measurable function is its inner integral; the Vitali-set diagonal refutes it.  The repaired
  forms (`PointCroftonUpperENNConst`, `MeasurableRectifiablePointCroftonUpperENNConst`) and the
  refutation are in `Section5/FedererCrofton.lean` and plan §5ag.  The reductions below are valid as
  reductions; only the hypothesis they name needs the measurability repair;
* `lemma_5_8_of_rectifiablePointCroftonUpper` — Lemma 5.8 in proper codimension from that upper half
  plus rectifiability of the fibres (Proposition 5.6 at `d ≤ j`).

So Lemma 5.8 is now exactly: the upper half of Federer's area formula, plus rectifiability of the
fibres.  Both are §5 statements about a single bounded definable set.
-/import CountingOMinimal.Section5.DefinableCrofton
import CountingOMinimal.Section5.GeneralDimAssembly
import CountingOMinimal.Section5.Lemma54Projections
import CountingOMinimal.Section5.FiberNotation

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- For a Lipschitz self-map on a bounded subset of `Space d`, the parameters
whose restricted fibre is infinite form a volume-null set. -/
lemma volume_infinite_fiber_eq_zero_of_lipschitzOnWith_general
    {d : ℕ} {K : NNReal} {B : Set (Space d)} {f : Space d → Space d}
    (hB : IsBounded B) (hf : LipschitzOnWith K f B) :
    volume {y | (B ∩ f ⁻¹' {y}).Infinite} = 0 := by
  obtain ⟨g, hg, hgf⟩ := hf.extend_finite_dimension
  have hfiber (y : Space d) : B ∩ f ⁻¹' {y} = B ∩ g ⁻¹' {y} := by
    ext x
    by_cases hx : x ∈ B
    · simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      rw [hgf hx]
    · simp [hx]
  simp_rw [hfiber]
  let N : Set (Space d) := {x | ¬ DifferentiableAt ℝ g x}
  let Z : Set (Space d) := {x | DifferentiableAt ℝ g x ∧ (fderiv ℝ g x).det = 0}
  have hN : volume N = 0 := by
    rw [show N = {x | ¬ DifferentiableAt ℝ g x} from rfl, ← ae_iff]
    exact hg.ae_differentiableAt
  have hNimg : volume (g '' N) = 0 := by
    have hle := H_image_le_of_lipschitzOnWith (d := d) (n := d) (B := N)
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
    let F : Set (Space d) := B ∩ g ⁻¹' {y}
    have hFsub : F ⊆ closure B := inter_subset_left.trans subset_closure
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

#print axioms volume_infinite_fiber_eq_zero_of_lipschitzOnWith_general

end
end CountingOMinimal.CroftonFiniteness

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A finite coordinate projection, normalized to have codomain `Space I.card`. -/
def finsetCoordinateProjection {n : ℕ} (I : Finset (Fin n)) (x : Space n) : Space I.card :=
  coordMap (fun i => ((I.equivFin.symm i : I) : Fin n)) x

/-- The fibre of a finite coordinate projection. -/
def finsetCoordinateSlice {n : ℕ} (A : Set (Space n)) (I : Finset (Fin n))
    (y : Space I.card) : Set (Space n) :=
  {x | x ∈ A ∧ finsetCoordinateProjection I x = y}

/-- Number of connected components of a finite coordinate fibre. -/
def finsetComponentMultiplicity {n : ℕ} (A : Set (Space n)) (I : Finset (Fin n))
    (y : Space I.card) : ℝ≥0∞ :=
  (ENat.card (ConnectedComponents ↥(finsetCoordinateSlice A I y)) : ℝ≥0∞)

@[simp] lemma restrictReindexEquiv_finsetCoordinateProjection {n : ℕ}
    (I : Finset (Fin n)) (x : Space n) :
    restrictReindexEquiv I (finsetCoordinateProjection I x) = I.restrict x :=
  restrictReindexEquiv_coordMap I x

lemma finsetComponentMultiplicity_eq_encard_of_finite {n : ℕ} {A : Set (Space n)}
    (I : Finset (Fin n)) {y : Space I.card} (hy : (finsetCoordinateSlice A I y).Finite) :
    finsetComponentMultiplicity A I y = (finsetCoordinateSlice A I y).encard := by
  unfold finsetComponentMultiplicity
  rw [encard_connectedComponents_of_finite hy]

lemma finsetComponentMultiplicity_eq_zero_of_notMem {n : ℕ} {A : Set (Space n)}
    (I : Finset (Fin n)) {y : Space I.card}
    (hy : y ∉ finsetCoordinateProjection I '' A) :
    finsetComponentMultiplicity A I y = 0 := by
  have hempty : finsetCoordinateSlice A I y = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact hy ⟨x, hx.1, hx.2⟩
  unfold finsetComponentMultiplicity
  apply ENat.toENNReal_eq_zero.2
  rw [hempty, ENat.card_eq_zero_iff_empty, ConnectedComponents.isEmpty_iff_isEmpty]
  infer_instance

lemma lipschitzWith_finsetCoordinateProjection {n : ℕ} (I : Finset (Fin n)) :
    LipschitzWith 1 (finsetCoordinateProjection I) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  simp only [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).2 fun k =>
    dist_le_pi_dist x z ((I.equivFin.symm k : I) : Fin n)

/-- Image slices are images of the corresponding restricted domain fibres. -/
lemma finsetCoordinateSlice_image {n j : ℕ} {B : Set (Space j)}
    {f : Space j → Space n} (I : Finset (Fin n)) (y : Space I.card) :
    finsetCoordinateSlice (f '' B) I y =
      f '' (B ∩ (fun x => finsetCoordinateProjection I (f x)) ⁻¹' {y}) := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hy⟩

lemma volume_infinite_finsetCoordinateSlice_eq_zero_of_isJRectifiable {n : ℕ}
    {A : Set (Space n)} {I : Finset (Fin n)} (hA : IsJRectifiable A I.card) :
    volume {y | (finsetCoordinateSlice A I y).Infinite} = 0 := by
  obtain ⟨B, K, f, hB, hf, rfl⟩ := hA
  have hplan := volume_infinite_fiber_eq_zero_of_lipschitzOnWith_general
    (B := B) (f := fun x => finsetCoordinateProjection I (f x)) hB
    ((lipschitzWith_finsetCoordinateProjection I).comp_lipschitzOnWith hf)
  apply measure_mono_null ?_ hplan
  intro y hy hfin
  apply hy
  rw [finsetCoordinateSlice_image]
  exact hfin.image _

/-- A definable family whose fibres are the finite-coordinate slices. -/
def finsetCoordinateFiberFamily {n : ℕ} (A : Set (Space n)) (I : Finset (Fin n)) :
    Set (Space (I.card + n)) :=
  {p | snd p ∈ A ∧ finsetCoordinateProjection I (snd p) = fst p}

lemma fiber_finsetCoordinateFiberFamily {n : ℕ} (A : Set (Space n))
    (I : Finset (Fin n)) (y : Space I.card) :
    fiber (finsetCoordinateFiberFamily A I) y = finsetCoordinateSlice A I y := by
  ext x
  simp [finsetCoordinateFiberFamily, finsetCoordinateSlice, fiber]

lemma definable_finset_snd_mem (S : OMinStructure) {n k : ℕ} {A : Set (Space n)}
    (hA : S.Definable n A) : S.Definable (k + n) {p | snd p ∈ A} := by
  have h := definable_coordMap_preimage S (fun j : Fin n => Fin.natAdd k j) hA
  convert h using 1
  ext p
  apply iff_of_eq (congrArg (fun x : Space n => x ∈ A) ?_)
  funext j
  rfl

lemma definable_finsetCoordinateProjection_eq_fst (S : OMinStructure) {n : ℕ}
    (I : Finset (Fin n)) :
    S.Definable (I.card + n) {p | finsetCoordinateProjection I (snd p) = fst p} := by
  let e : Fin I.card → Fin n := fun i => ((I.equivFin.symm i : I) : Fin n)
  let E : Fin I.card → Set (Space (I.card + n)) := fun k =>
    {p | p (Fin.natAdd I.card (e k)) = p (Fin.castAdd n k)}
  have hE : S.Definable (I.card + n) (⋂ k, E k) := by
    simpa using definable_biInter S (Finset.univ : Finset (Fin I.card)) E
      (fun k _ => S.definable_eq (I.card + n)
        (Fin.natAdd I.card (e k)) (Fin.castAdd n k))
  convert hE using 1
  ext p
  simp [E, e, finsetCoordinateProjection, coordMap, snd, fst, funext_iff]

lemma definable_finsetCoordinateFiberFamily (S : OMinStructure) {n : ℕ}
    {A : Set (Space n)} (hA : S.Definable n A) (I : Finset (Fin n)) :
    S.Definable (I.card + n) (finsetCoordinateFiberFamily A I) := by
  exact S.definable_inter (definable_finset_snd_mem S hA)
    (definable_finsetCoordinateProjection_eq_fst S I)

lemma exists_finsetComponentMultiplicity_bound (S : OMinStructure) {n : ℕ} (hn : 0 < n)
    {A : Set (Space n)} (hA : S.Definable n A) (I : Finset (Fin n)) :
    ∃ M : ℕ, ∀ y, finsetComponentMultiplicity A I y ≤ M := by
  obtain ⟨M, hM⟩ := corollary_3_13_gen (S := S)
    theorem36Hypothesis_unconditional (m := I.card) (n := n) hn
      (definable_finsetCoordinateFiberFamily S hA I)
  refine ⟨M, fun y => ?_⟩
  have hbound := ENat.toENNReal_mono (hM y).2
  rw [finsetComponentMultiplicity, ← fiber_finsetCoordinateFiberFamily A I y]
  exact hbound

#print axioms finsetCoordinateProjection
#print axioms finsetCoordinateSlice_image
#print axioms volume_infinite_finsetCoordinateSlice_eq_zero_of_isJRectifiable
#print axioms definable_finsetCoordinateFiberFamily
#print axioms exists_finsetComponentMultiplicity_bound

end
end CountingOMinimal.CroftonFiniteness

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Modulo-null rectifiability and a uniform component bound imply that
infinite finite-coordinate fibres occur only on a null parameter set. -/
lemma volume_infinite_finsetCoordinateSlice_eq_zero_of_moduloNull {n : ℕ}
    {A : Set (Space n)} {I : Finset (Fin n)}
    (hA : IsJRectifiableModuloNull A I.card)
    (hcomp : ∃ M : ℕ, ∀ y, finsetComponentMultiplicity A I y ≤ M) :
    volume {y | (finsetCoordinateSlice A I y).Infinite} = 0 := by
  obtain ⟨T, hTc, hTrect, hAT, hTA⟩ := hA
  let R : Set (Space n) := A \ ⋃₀ T
  let U : Set (Space I.card) := ⋃ B ∈ T, {y | (finsetCoordinateSlice B I y).Infinite}
  have hTnull : volume U = 0 := by
    apply (measure_biUnion_null_iff hTc).2
    intro B hBT
    exact volume_infinite_finsetCoordinateSlice_eq_zero_of_isJRectifiable (hTrect B hBT)
  have hRnull : volume (finsetCoordinateProjection I '' R) = 0 := by
    have hle := H_image_le_of_lipschitzOnWith_general
      (m := n) (n := I.card) (j := I.card) (B := R)
      (lipschitzWith_finsetCoordinateProjection I).lipschitzOnWith
    have hR : H n I.card R = 0 := hAT
    simp only [hR, mul_zero] at hle
    rw [← H_card_eq_volume_proved]
    exact nonpos_iff_eq_zero.1 hle
  apply measure_mono_null ?_ (measure_union_null hTnull hRnull)
  intro y hy
  by_contra hnot
  have hyU : y ∉ U := fun h => hnot (Or.inl h)
  have hyR : y ∉ finsetCoordinateProjection I '' R := fun h => hnot (Or.inr h)
  have hBfin (B : Set (Space n)) (hBT : B ∈ T) :
      (finsetCoordinateSlice B I y).Finite := by
    by_contra hinf
    exact hyU (Set.mem_biUnion hBT hinf)
  have hsub : finsetCoordinateSlice A I y ⊆
      ⋃ B ∈ T, finsetCoordinateSlice B I y := by
    intro x hx
    have hxT : x ∈ ⋃₀ T := by
      by_contra hxT
      apply hyR
      exact ⟨x, ⟨hx.1, hxT⟩, hx.2⟩
    obtain ⟨B, hBT, hxB⟩ := hxT
    exact Set.mem_biUnion hBT ⟨hxB, hx.2⟩
  have hcount : (finsetCoordinateSlice A I y).Countable := by
    apply (hTc.biUnion (fun B hBT => (hBfin B hBT).countable)).mono
    exact hsub
  obtain ⟨M, hM⟩ := hcomp
  have htop : finsetComponentMultiplicity A I y = ⊤ := by
    unfold finsetComponentMultiplicity
    rw [encard_connectedComponents_of_countable hcount, Set.encard_eq_top hy]
    rfl
  have hle := hM y
  rw [htop] at hle
  exact (not_le_of_gt (by exact ENNReal.coe_lt_top)) hle

lemma finsetComponentMultiplicity_eq_encard_ae_of_moduloNull {n : ℕ}
    {A : Set (Space n)} {I : Finset (Fin n)}
    (hA : IsJRectifiableModuloNull A I.card)
    (hcomp : ∃ M : ℕ, ∀ y, finsetComponentMultiplicity A I y ≤ M) :
    ∀ᵐ y, finsetComponentMultiplicity A I y = (finsetCoordinateSlice A I y).encard := by
  have hnull := volume_infinite_finsetCoordinateSlice_eq_zero_of_moduloNull hA hcomp
  have hfin : ∀ᵐ y, (finsetCoordinateSlice A I y).Finite := by
    rw [ae_iff]
    exact hnull
  filter_upwards [hfin] with y hy
  exact finsetComponentMultiplicity_eq_encard_of_finite I hy

/-- Definable sets of dimension at most `j` are `H^j`-rectifiable modulo null. -/
lemma isJRectifiableModuloNull_definable_of_dim_le (S : OMinStructure)
    {n j : ℕ} (hn : 0 < n) {A : Set (Space n)} (hA : S.Definable n A)
    (hdim : dim S n A ≤ (j : WithBot ℕ)) : IsJRectifiableModuloNull A j := by
  classical
  obtain ⟨D, hDcell, _hDdisj, hDcover, hDadapted⟩ :=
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
  have hd : d ≤ j := by
    exact_mod_cast (le_dim_of_cell hC hdata.2).trans hdim
  have hrect := isJRectifiableModuloNull_cell_all S hC
  by_cases hd_eq : d = j
  · simpa [hd_eq] using hrect
  · exact isJRectifiableModuloNull_of_measure_eq_zero
      (hrect.higher_measure_eq_zero (by omega))

lemma finsetComponentMultiplicity_eq_encard_ae_of_definable_dim_le (S : OMinStructure)
    {n : ℕ} (hn : 0 < n) {A : Set (Space n)} (hdef : S.Definable n A)
    (I : Finset (Fin n)) (hdim : dim S n A ≤ (I.card : WithBot ℕ)) :
    ∀ᵐ y, finsetComponentMultiplicity A I y = (finsetCoordinateSlice A I y).encard :=
  finsetComponentMultiplicity_eq_encard_ae_of_moduloNull
    (isJRectifiableModuloNull_definable_of_dim_le S hn hdef hdim)
    (exists_finsetComponentMultiplicity_bound S hn hdef I)

#print axioms volume_infinite_finsetCoordinateSlice_eq_zero_of_moduloNull
#print axioms finsetComponentMultiplicity_eq_encard_ae_of_moduloNull
#print axioms isJRectifiableModuloNull_definable_of_dim_le
#print axioms finsetComponentMultiplicity_eq_encard_ae_of_definable_dim_le

end
end CountingOMinimal.CroftonFiniteness

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Indices selecting `(T,x)` from a point `(T,y,x)`. -/
def parameterizedFinsetSliceIndices (m n k : ℕ) : Fin (m + n) → Fin ((m + k) + n) :=
  Fin.addCases
    (fun j : Fin m => Fin.castAdd n (Fin.castAdd k j))
    (fun j : Fin n => Fin.natAdd (m + k) j)

@[simp] lemma coordMap_parameterizedFinsetSliceIndices (m n k : ℕ)
    (p : Space ((m + k) + n)) :
    coordMap (parameterizedFinsetSliceIndices m n k) p =
      pair (fst (m := m) (n := k) (fst (m := m + k) (n := n) p)) (snd p) := by
  funext l
  refine Fin.addCases (motive := fun l => coordMap (parameterizedFinsetSliceIndices m n k) p l =
      pair (fst (m := m) (n := k) (fst (m := m + k) (n := n) p)) (snd p) l)
    (fun j => ?_) (fun r => ?_) l
  · simp [coordMap, pair, parameterizedFinsetSliceIndices, fst]
  · simp [coordMap, pair, parameterizedFinsetSliceIndices, snd]

/-- One definable family whose fibre at `(T,y)` is the `y`-coordinate slice
of `Z_T`, with finite coordinate sets normalized to `Fin I.card`. -/
def parameterizedFinsetSliceFamily {m n : ℕ} (Z : Set (Space (m + n)))
    (I : Finset (Fin n)) : Set (Space ((m + I.card) + n)) :=
  {p : Space ((m + I.card) + n) |
    pair (fst (m := m) (n := I.card) (fst (m := m + I.card) (n := n) p)) (snd p) ∈ Z ∧
      finsetCoordinateProjection I (snd p) =
        snd (m := m) (n := I.card) (fst (m := m + I.card) (n := n) p)}

lemma definable_parameterizedFinsetSliceFamily (S : OMinStructure) {m n : ℕ}
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) (I : Finset (Fin n)) :
    S.Definable ((m + I.card) + n) (parameterizedFinsetSliceFamily Z I) := by
  classical
  have hZ' : S.Definable ((m + I.card) + n)
      {p : Space ((m + I.card) + n) |
        coordMap (parameterizedFinsetSliceIndices m n I.card) p ∈ Z} :=
    definable_coordMap_preimage S (parameterizedFinsetSliceIndices m n I.card) hZ
  let e : Fin I.card → Fin n := fun i => ((I.equivFin.symm i : I) : Fin n)
  let E : Fin I.card → Set (Space ((m + I.card) + n)) := fun k =>
    {p | p (Fin.natAdd (m + I.card) (e k)) = p (Fin.castAdd n (Fin.natAdd m k))}
  have hE : S.Definable ((m + I.card) + n) (⋂ k, E k) := by
    simpa using definable_biInter S (Finset.univ : Finset (Fin I.card)) E
      (fun k _ => S.definable_eq ((m + I.card) + n)
        (Fin.natAdd (m + I.card) (e k)) (Fin.castAdd n (Fin.natAdd m k)))
  have hE' : S.Definable ((m + I.card) + n)
      {p : Space ((m + I.card) + n) | finsetCoordinateProjection I (snd p) =
        snd (m := m) (n := I.card) (fst (m := m + I.card) (n := n) p)} := by
    convert hE using 1
    ext p
    simp [E, e, finsetCoordinateProjection, coordMap, snd, fst, funext_iff]
  have h := S.definable_inter hZ' hE'
  convert h using 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  rw [coordMap_parameterizedFinsetSliceIndices]
  rfl

@[simp] lemma fiber_parameterizedFinsetSliceFamily {m n : ℕ}
    (Z : Set (Space (m + n))) (I : Finset (Fin n)) (a : Space (m + I.card)) :
    fiber (parameterizedFinsetSliceFamily Z I) a =
      finsetCoordinateSlice (fiber Z (fst a)) I (snd a) := by
  ext x
  simp [parameterizedFinsetSliceFamily, finsetCoordinateSlice, fiber]

lemma exists_finsetComponentMultiplicity_bound_parameterized (S : OMinStructure)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (I : Finset (Fin n)) :
    ∃ M : ℕ, ∀ (T : Space m) (y : Space I.card),
      finsetComponentMultiplicity (fiber Z T) I y ≤ M := by
  obtain ⟨M, hM⟩ := corollary_3_13_gen (S := S)
    theorem36Hypothesis_unconditional (m := m + I.card) (n := n) hn
      (definable_parameterizedFinsetSliceFamily S Z hZ I)
  refine ⟨M, fun T y => ?_⟩
  have hbound := ENat.toENNReal_mono (hM (pair T y)).2
  rw [fiber_parameterizedFinsetSliceFamily] at hbound
  rw [fst_pair T y, snd_pair T y] at hbound
  simpa [finsetComponentMultiplicity] using hbound

lemma lintegral_finsetComponentMultiplicity_le_parameterized (S : OMinStructure)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (I : Finset (Fin n)) :
    ∃ M : ℕ, ∀ T : Space m, (∫⁻ y, finsetComponentMultiplicity (fiber Z T) I y) ≤
      M * volume (finsetCoordinateProjection I '' fiber Z T) := by
  obtain ⟨M, hM⟩ := exists_finsetComponentMultiplicity_bound_parameterized S hn Z hZ I
  refine ⟨M, fun T => ?_⟩
  calc
    (∫⁻ y, finsetComponentMultiplicity (fiber Z T) I y) ≤
        ∫⁻ y, (finsetCoordinateProjection I '' fiber Z T).indicator
          (fun _ => (M : ℝ≥0∞)) y := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ finsetCoordinateProjection I '' fiber Z T
      · simpa [Set.indicator_of_mem hy] using hM T y
      · simp [Set.indicator_of_notMem hy, finsetComponentMultiplicity_eq_zero_of_notMem I hy]
    _ ≤ M * volume (finsetCoordinateProjection I '' fiber Z T) :=
      lintegral_indicator_const_le _ _

/-- Point fibre cardinality, after coordinate reindexing. -/
lemma fiberCount_reindex_eq_finsetCoordinateSlice_encard {n : ℕ}
    (A : Set (Space n)) (I : Finset (Fin n)) (y : Space I.card) :
    fiberCount I A (restrictReindexEquiv I y) = (finsetCoordinateSlice A I y).encard := by
  unfold fiberCount finsetCoordinateSlice
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  apply and_congr_right
  intro _hx
  rw [← restrictReindexEquiv_finsetCoordinateProjection I x]
  constructor
  · intro h
    exact (restrictReindexEquiv I).injective h
  · intro h
    rw [h]

lemma finsetComponentMultiplicity_eq_fiberCount_ae_of_definable_dim_le
    (S : OMinStructure) {n : ℕ} (hn : 0 < n) {A : Set (Space n)}
    (hdef : S.Definable n A) (I : Finset (Fin n))
    (hdim : dim S n A ≤ (I.card : WithBot ℕ)) :
    ∀ᵐ y : Space I.card, finsetComponentMultiplicity A I y =
      (fiberCount I A (restrictReindexEquiv I y) : ℝ≥0∞) := by
  filter_upwards [finsetComponentMultiplicity_eq_encard_ae_of_definable_dim_le
    S hn hdef I hdim] with y hy
  rw [hy, fiberCount_reindex_eq_finsetCoordinateSlice_encard]

lemma measurePreserving_restrictReindexEquiv {n : ℕ} (I : Finset (Fin n)) :
    MeasurePreserving (restrictReindexEquiv I) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) I.equivFin.symm

lemma lintegral_fiberCount_eq_reindex {n : ℕ} (A : Set (Space n)) (I : Finset (Fin n)) :
    (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) =
      ∫⁻ y : Space I.card, (fiberCount I A (restrictReindexEquiv I y) : ℝ≥0∞) := by
  exact MeasurePreserving.lintegral_map_equiv
    (fun y : I → ℝ => (fiberCount I A y : ℝ≥0∞))
    (restrictReindexEquiv I) (measurePreserving_restrictReindexEquiv I)

lemma volume_restrictReindexEquiv_image_general {n : ℕ} (I : Finset (Fin n))
    (B : Set (Space I.card)) :
    volume (restrictReindexEquiv I '' B) = volume B := by
  have h := (measurePreserving_restrictReindexEquiv I).measure_preimage_equiv
    (restrictReindexEquiv I '' B)
  rw [Set.preimage_image_eq _ (restrictReindexEquiv I).injective] at h
  exact h.symm

lemma restrictReindexEquiv_image_finsetProjection {n : ℕ}
    (I : Finset (Fin n)) (A : Set (Space n)) :
    restrictReindexEquiv I '' (finsetCoordinateProjection I '' A) = I.restrict '' A := by
  rw [Set.image_image]
  congr 1
  funext x
  exact restrictReindexEquiv_finsetCoordinateProjection I x

lemma volume_finsetCoordinateProjection_image {n : ℕ}
    (I : Finset (Fin n)) (A : Set (Space n)) :
    volume (I.restrict '' A) = volume (finsetCoordinateProjection I '' A) := by
  rw [← restrictReindexEquiv_image_finsetProjection I A,
    volume_restrictReindexEquiv_image_general]

#print axioms definable_parameterizedFinsetSliceFamily
#print axioms exists_finsetComponentMultiplicity_bound_parameterized
#print axioms lintegral_finsetComponentMultiplicity_le_parameterized
#print axioms fiberCount_reindex_eq_finsetCoordinateSlice_encard
#print axioms finsetComponentMultiplicity_eq_fiberCount_ae_of_definable_dim_le
#print axioms lintegral_fiberCount_eq_reindex
#print axioms volume_finsetCoordinateProjection_image

end
end CountingOMinimal.CroftonFiniteness

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- **Equation (5.2), in every dimension.** For each finite coordinate set `I`,
the integral of the actual projection-fibre cardinality is at most a constant
(independent of `T`) times the volume of the coordinate projection. -/
theorem eq_5_2_proved {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      ∃ E : ℝ, ∀ T : Space m,
        fiberIntegral I (fiber Z T) ≤ E * volume.real (I.restrict '' fiber Z T) := by
  classical
  intro I hI
  have hIdata := Finset.mem_powersetCard.1 hI
  have hcard : I.card = j := hIdata.2
  have hcard_le : I.card ≤ n := by
    have hle := Finset.card_le_card hIdata.1
    simpa using hle
  have hn : 0 < n := by omega
  obtain ⟨M, hM⟩ := lintegral_finsetComponentMultiplicity_le_parameterized S hn Z hZ I
  refine ⟨(M : ℝ), fun T => ?_⟩
  have hdef : S.Definable n (fiber Z T) := lemma_3_1_vi_proof S hZ T
  have hdimI : dim S n (fiber Z T) ≤ (I.card : WithBot ℕ) := by
    rw [hcard]
    exact hdim T
  have hcomp : (∫⁻ y : Space I.card, finsetComponentMultiplicity (fiber Z T) I y) =
      ∫⁻ y : Space I.card, (fiberCount I (fiber Z T) (restrictReindexEquiv I y) : ℝ≥0∞) := by
    apply lintegral_congr_ae
    exact finsetComponentMultiplicity_eq_fiberCount_ae_of_definable_dim_le
      S hn hdef I hdimI
  have hle := hM T
  rw [hcomp] at hle
  rw [← lintegral_fiberCount_eq_reindex (fiber Z T) I,
    ← volume_finsetCoordinateProjection_image I (fiber Z T)] at hle
  have hvol : volume (I.restrict '' fiber Z T) ≠ ⊤ :=
    (volume_restrict_image_lt_top (hbdd T) I).ne
  have htop : (M : ℝ≥0∞) * volume (I.restrict '' fiber Z T) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) hvol
  have hint : (∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top htop hle
  have hreal := (ENNReal.toReal_le_toReal hint htop).2 hle
  simpa [fiberIntegral, Measure.real_def, ENNReal.toReal_mul,
    ENNReal.toReal_natCast] using hreal

#print axioms eq_5_2_proved

end
end CountingOMinimal.CroftonFiniteness

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Lemma 5.8 follows from the upper, point-multiplicity half of Theorem 5.7.
The geometric premise has no constants and no uniformity in `T`; (5.2) supplies
both the projected volumes and the family-independent constants. -/
theorem lemma_5_8_of_pointCrofton {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ))
    (hcrofton : ∀ T : Space m, (H n j).real (fiber Z T) ≤
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        fiberIntegral I (fiber Z T)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  classical
  let P := Finset.powersetCard j (Finset.univ : Finset (Fin n))
  have hchoice : ∀ I : Finset (Fin n), ∃ E : ℝ, I ∈ P → ∀ T : Space m,
      fiberIntegral I (fiber Z T) ≤ E * volume.real (I.restrict '' fiber Z T) := by
    intro I
    by_cases hI : I ∈ P
    · obtain ⟨E, hE⟩ := eq_5_2_proved S Z hZ j hj hbdd hdim I hI
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun h => (hI h).elim⟩
  choose E hE using hchoice
  refine ⟨E, fun T => (hcrofton T).trans ?_⟩
  exact Finset.sum_le_sum fun I hI => hE I hI T

#print axioms lemma_5_8_of_pointCrofton

end
end CountingOMinimal.CroftonFiniteness

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- The upper half of Theorem 5.7, stated for one rectifiable set at a time.
It contains neither a definable family nor a uniform projected-volume constant. -/
def RectifiablePointCroftonUpper : Prop :=
  ∀ {n : ℕ} (j : ℕ) (_hj : 1 ≤ j) (_hjn : j ≤ n) {A : Set (Space n)},
    IsHJRctifiable A j → (H n j).real A ≤
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), fiberIntegral I A

/-- Proper-codimension Lemma 5.8 follows from single-set Theorem 5.7 upper and
fibre rectifiability; all multiplicity/uniformity work is proved here. -/
theorem lemma_5_8_of_rectifiablePointCroftonUpper {m n : ℕ}
    (S : OMinStructure) (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ))
    (hrect : ∀ T : Space m, IsHJRctifiable (fiber Z T) j)
    (hupper : RectifiablePointCroftonUpper) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  apply lemma_5_8_of_pointCrofton S Z hZ j hj hbdd hdim
  intro T
  exact hupper j hj hjn (hrect T)

#print axioms RectifiablePointCroftonUpper
#print axioms lemma_5_8_of_rectifiablePointCroftonUpper

end
end CountingOMinimal.CroftonFiniteness
