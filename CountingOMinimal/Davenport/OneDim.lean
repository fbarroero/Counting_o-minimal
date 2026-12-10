/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
module

public import CountingOMinimal.Davenport.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Davenport's lemma: the one-dimensional case

We introduce the counting measure `Davenport.intCount` of the integers inside `ℝ` and compare it
with the Lebesgue measure on unions of at most `h` bounded intervals:
the two measures differ by at most `h`.

## Implementation notes

Both comparisons between `intCount` and `volume` in dimension one rest on the same two estimates
for an interval with endpoints `a ≤ b`: `Icc a b` contains at most `b - a + 1` integers and
`Ioo a b` contains at least `b - a - 1` of them. The floor/ceiling arithmetic behind these
estimates is isolated once, in `toNat_le_ofReal_add_one` and `ofReal_le_toNat_add_one`, and the
estimates themselves are `intCount_Icc_le` and `ofReal_le_intCount_Ioo`. Everything after that is
measure theory and induction on the number of intervals.
-/

open MeasureTheory Set Function Bornology
open scoped ENNReal

@[expose] public section

namespace Davenport

/-- The counting measure of `ℤ` seen as a measure on `ℝ`. -/
noncomputable def intCount : Measure ℝ := Measure.map ((↑) : ℤ → ℝ) Measure.count

lemma measurableEmbedding_intCast : MeasurableEmbedding ((↑) : ℤ → ℝ) :=
  Int.isClosedEmbedding_coe_real.measurableEmbedding

lemma intCount_apply (S : Set ℝ) : intCount S = (((↑) : ℤ → ℝ) ⁻¹' S).encard := by
  rw [intCount, measurableEmbedding_intCast.map_apply, Measure.count_apply .of_discrete]

instance : SigmaFinite intCount := measurableEmbedding_intCast.sigmaFinite_map

lemma intCount_Icc (a b : ℝ) : intCount (Icc a b) = ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ≥0∞) := by
  rw [intCount_apply, Int.preimage_Icc, ← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard,
    Int.card_Icc]
  rfl

lemma intCount_Ioo (a b : ℝ) : intCount (Ioo a b) = ((⌈b⌉ - ⌊a⌋ - 1).toNat : ℝ≥0∞) := by
  rw [intCount_apply, Int.preimage_Ioo, ← Finset.coe_Ioo, Set.encard_coe_eq_coe_finsetCard,
    Int.card_Ioo]
  rfl

/-! ### The arithmetic core

The estimates of this section are the only places where floors and ceilings appear. -/

/-- `k.toNat` is `k` itself when `k ≥ 0` and `0` otherwise, hence it is at most `c + 1` as soon
as `k ≤ c + 1` and `c ≥ 0`: an interval of length `c` starts at most `c + 1` integers. -/
private lemma toNat_le_ofReal_add_one {k : ℤ} {c : ℝ} (hk : (k : ℝ) ≤ c + 1) (hc : 0 ≤ c) :
    (k.toNat : ℝ≥0∞) ≤ ENNReal.ofReal c + 1 := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hc zero_le_one, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total 0 k with h0 | h0
  · -- then `k.toNat` is `k` itself
    have h1 : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
    linarith
  · -- then `k.toNat = 0 ≤ c + 1`
    have h1 : ((k.toNat : ℕ) : ℝ) = 0 := by exact_mod_cast Int.toNat_of_nonpos h0
    linarith

/-- Conversely `k.toNat ≥ k`, so `c ≤ k + 1` gives `c ≤ k.toNat + 1`: an interval of length `c`
ends at least `c - 1` integers. -/
private lemma ofReal_le_toNat_add_one {k : ℤ} {c : ℝ} (hk : c ≤ (k : ℝ) + 1) :
    ENNReal.ofReal c ≤ (k.toNat : ℝ≥0∞) + 1 := by
  have h : c ≤ ((k.toNat : ℕ) : ℝ) + 1 := by
    have h1 : (k : ℝ) ≤ (k.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat k
    linarith
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) zero_le_one]
  exact ENNReal.ofReal_le_ofReal h

/-- A closed interval contains at most `1` more integers than its length. -/
lemma intCount_Icc_le {a b : ℝ} (hab : a ≤ b) :
    intCount (Icc a b) ≤ ENNReal.ofReal (b - a) + 1 := by
  rw [intCount_Icc]
  refine toNat_le_ofReal_add_one ?_ (by linarith)
  have h1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have h2 : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  push_cast
  linarith

/-- An open interval contains at least `1` fewer integers than its length. -/
lemma ofReal_le_intCount_Ioo (a b : ℝ) :
    ENNReal.ofReal (b - a) ≤ intCount (Ioo a b) + 1 := by
  rw [intCount_Ioo]
  refine ofReal_le_toNat_add_one ?_
  have h1 : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
  have h2 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  push_cast
  linarith

/-- An interval lies between its interior and its closure. -/
private lemma sandwich {I : Set ℝ} (hI : I.OrdConnected) (hb : IsBounded I) (hne : I.Nonempty) :
    sInf I ≤ sSup I ∧ Ioo (sInf I) (sSup I) ⊆ I ∧ I ⊆ Icc (sInf I) (sSup I) := by
  have hbb := hb.bddBelow
  have hba := hb.bddAbove
  exact ⟨Real.sInf_le_sSup I hbb hba,
    IsConnected.Ioo_csInf_csSup_subset ⟨hne, hI.isPreconnected⟩ hbb hba,
    subset_Icc_csInf_csSup hbb hba⟩

/-- An interval contains at most `1` more integers than its length. -/
lemma intCount_le_volume_add_one {I : Set ℝ} (hI : I.OrdConnected) :
    intCount I ≤ volume I + 1 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  by_cases hb : IsBounded I
  · obtain ⟨hab, h₁, h₂⟩ := sandwich hI hb hne
    calc intCount I ≤ intCount (Icc (sInf I) (sSup I)) := measure_mono h₂
      _ ≤ ENNReal.ofReal (sSup I - sInf I) + 1 := intCount_Icc_le hab
      _ = volume (Ioo (sInf I) (sSup I)) + 1 := by rw [Real.volume_Ioo]
      _ ≤ volume I + 1 := by gcongr
  · -- an interval unbounded on one side has infinite volume, and `⊤ + 1 = ⊤`
    have htop : volume I = ⊤ := by
      have h : ¬ BddAbove I ∨ ¬ BddBelow I := by
        rw [isBounded_iff_bddBelow_bddAbove] at hb
        tauto
      obtain ⟨x, hx⟩ := hne
      rcases h with h | h
      · have hsub : Ici x ⊆ I := by
          intro y hy
          obtain ⟨z, hz, hzy⟩ := not_bddAbove_iff.mp h y
          exact hI.out hx hz ⟨hy, hzy.le⟩
        have h2 : volume (Ici x) ≤ volume I := measure_mono hsub
        rw [Real.volume_Ici] at h2
        exact eq_top_iff.mpr h2
      · have hsub : Iic x ⊆ I := by
          intro y hy
          obtain ⟨z, hz, hzy⟩ := not_bddBelow_iff.mp h y
          exact hI.out hz hx ⟨hzy.le, hy⟩
        have h2 : volume (Iic x) ≤ volume I := measure_mono hsub
        rw [Real.volume_Iic] at h2
        exact eq_top_iff.mpr h2
    simp [htop]

/-- The length of a bounded interval is at most `1` more than the number of integers in it.

(Boundedness is not needed for the truth of the statement, but the unbounded case would have to
show that such an interval contains infinitely many integers, i.e. the counting side of
`intCount_le_volume_add_one`; no caller needs it.) -/
lemma volume_le_intCount_add_one {I : Set ℝ} (hI : I.OrdConnected) (hb : IsBounded I) :
    volume I ≤ intCount I + 1 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨-, h₁, h₂⟩ := sandwich hI hb hne
  calc volume I ≤ volume (Icc (sInf I) (sSup I)) := measure_mono h₂
    _ = ENNReal.ofReal (sSup I - sInf I) := Real.volume_Icc
    _ ≤ intCount (Ioo (sInf I) (sSup I)) + 1 := ofReal_le_intCount_Ioo _ _
    _ ≤ intCount I + 1 := by gcongr

/-- The union of two intersecting intervals is an interval. -/
lemma ordConnected_union {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (h : ¬ Disjoint I J) : (I ∪ J).OrdConnected :=
  isPreconnected_iff_ordConnected.mp <|
    IsPreconnected.union' (Set.not_disjoint_iff_nonempty_inter.mp h) hI.isPreconnected
      hJ.isPreconnected

lemma intCount_sUnion_finset (F : Finset (Set ℝ))
    (hF : ∀ I ∈ F, I.OrdConnected ∧ IsBounded I) :
    intCount (⋃₀ (F : Set (Set ℝ))) ≤ volume (⋃₀ (F : Set (Set ℝ))) + F.card ∧
      volume (⋃₀ (F : Set (Set ℝ))) ≤ intCount (⋃₀ (F : Set (Set ℝ))) + F.card := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  subst hn
  by_cases hdisj : (F : Set (Set ℝ)).PairwiseDisjoint id
  · -- the intervals are pairwise disjoint: we sum the inequalities for the single intervals
    have hmeas : ∀ I ∈ F, MeasurableSet (id I) := fun I hI ↦ (hF I hI).1.measurableSet
    simp only [sUnion_eq_biUnion]
    have e₁ := measure_biUnion_finset (μ := intCount) hdisj hmeas
    have e₂ := measure_biUnion_finset (μ := volume) hdisj hmeas
    simp only [id, Finset.mem_coe] at e₁ e₂ ⊢
    rw [e₁, e₂]
    have hcard : (F.card : ℝ≥0∞) = ∑ I ∈ F, 1 := by simp
    rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact ⟨Finset.sum_le_sum fun I hI ↦ intCount_le_volume_add_one (hF I hI).1,
      Finset.sum_le_sum fun I hI ↦ volume_le_intCount_add_one (hF I hI).1 (hF I hI).2⟩
  · -- two of the intervals intersect: we replace them by their union
    simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, onFun, id, not_forall] at hdisj
    obtain ⟨I, hI, J, hJ, hIJ, hnd⟩ := hdisj
    let F' : Finset (Set ℝ) := insert (I ∪ J) ((F.erase I).erase J)
    have hF' : ∀ K ∈ F', K.OrdConnected ∧ IsBounded K := by
      intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hK
      · exact ⟨ordConnected_union (hF I hI).1 (hF J hJ).1 hnd, (hF I hI).2.union (hF J hJ).2⟩
      · exact hF K (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK))
    have hcard : F'.card < F.card := by
      have hJ' : J ∈ F.erase I := Finset.mem_erase.mpr ⟨Ne.symm hIJ, hJ⟩
      calc F'.card ≤ ((F.erase I).erase J).card + 1 := Finset.card_insert_le _ _
        _ = (F.erase I).card := by
          rw [Finset.card_erase_of_mem hJ']
          have h4 : 0 < (F.erase I).card := Finset.card_pos.mpr ⟨J, hJ'⟩
          omega
        _ < F.card := Finset.card_erase_lt_of_mem hI
    have hU : ⋃₀ (F' : Set (Set ℝ)) = ⋃₀ (F : Set (Set ℝ)) := by
      ext x
      simp only [F', mem_sUnion, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨K, rfl | ⟨-, -, hK⟩, hx⟩
        · rcases hx with hx | hx
          exacts [⟨I, hI, hx⟩, ⟨J, hJ, hx⟩]
        · exact ⟨K, hK, hx⟩
      · rintro ⟨K, hK, hx⟩
        by_cases hKI : K = I
        · exact ⟨I ∪ J, .inl rfl, .inl (hKI ▸ hx)⟩
        by_cases hKJ : K = J
        · exact ⟨I ∪ J, .inl rfl, .inr (hKJ ▸ hx)⟩
        · exact ⟨K, .inr ⟨hKJ, hKI, hK⟩, hx⟩
    obtain ⟨ih₁, ih₂⟩ := ih F'.card hcard F' hF' rfl
    rw [hU] at ih₁ ih₂
    have hle : (F'.card : ℝ≥0∞) ≤ F.card := by exact_mod_cast hcard.le
    exact ⟨ih₁.trans (by gcongr), ih₂.trans (by gcongr)⟩

private lemma IsUnionOfIntervals.exists_finset {h : ℕ} {S : Set ℝ} (hS : IsUnionOfIntervals h S)
    (hb : IsBounded S) : ∃ F : Finset (Set ℝ), F.card ≤ h ∧
      (∀ I ∈ F, I.OrdConnected ∧ IsBounded I) ∧ S = ⋃₀ (F : Set (Set ℝ)) := by
  obtain ⟨I, hI, rfl⟩ := hS
  refine ⟨Finset.univ.image I, ?_, ?_, ?_⟩
  · simpa using Finset.card_image_le (s := Finset.univ) (f := I)
  · intro J hJ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hJ
    exact ⟨hI k, hb.subset (subset_iUnion I k)⟩
  · simp [sUnion_range]

/-- **Davenport's lemma in dimension one**, first inequality: a bounded union of at most `h`
intervals contains at most `h` more integers than its Lebesgue measure. -/
theorem IsUnionOfIntervals.intCount_le {h : ℕ} {S : Set ℝ} (hS : IsUnionOfIntervals h S)
    (hb : IsBounded S) : intCount S ≤ volume S + h := by
  obtain ⟨F, hcard, hF, rfl⟩ := hS.exists_finset hb
  have hle : (F.card : ℝ≥0∞) ≤ h := by exact_mod_cast hcard
  exact (intCount_sUnion_finset F hF).1.trans (by gcongr)

/-- **Davenport's lemma in dimension one**, second inequality: the Lebesgue measure of a bounded
union of at most `h` intervals is at most `h` more than the number of integers in it. -/
theorem IsUnionOfIntervals.volume_le {h : ℕ} {S : Set ℝ} (hS : IsUnionOfIntervals h S)
    (hb : IsBounded S) : volume S ≤ intCount S + h := by
  obtain ⟨F, hcard, hF, rfl⟩ := hS.exists_finset hb
  have hle : (F.card : ℝ≥0∞) ≤ h := by exact_mod_cast hcard
  exact (intCount_sUnion_finset F hF).2.trans (by gcongr)

end Davenport
