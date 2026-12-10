/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: a definable set has a Lebesgue-null frontier — Lemma 5.3, and Lemma 5.4's closure clause

* `volume_frontier_eq_zero_of_definable` — for every definable `A ⊆ Space n`, `volume (frontier A) = 0`.
  Proof: take the adapted cell partition of `A` (`theorem36Hypothesis_unconditional`); a full-index
  cell is open and lies entirely in `A` or in its complement, so it contributes no frontier point,
  and the frontier is therefore covered by the finitely many cells of index `< n`, each of which is
  `H^n`-null (`isJRectifiableModuloNull_cell_all` + `higher_measure_eq_zero`) and hence `volume`-null
  by `H_card_eq_volume_proved`.
* `lemma_5_3_proved` — Lemma 5.3 with the boundedness hypothesis unused: definability alone gives
  `volume (frontier A) = 0`, measurability, `volume (interior A) = volume A` and
  `volume A = volume (closure A)`.
* `volume_restrict_image_closure`, `V_eq_V_closure_of_definable` — for a bounded definable `A`, every
  coordinate projection has the same volume as the projection of the closure, hence
  `V n A j = V n (closure A) j`.  (The second inequality here is the one missing from
  `Lemma54Projections.lean`'s `V_le_V_closure`.)
* `lemma_5_4_closure` — **Lemma 5.4 in full**: the projection measurability/finiteness clause (from
  `lemma_5_4_projections`) together with `V n (fiber Z T) j = V n (closure (fiber Z T)) j`.

This discharges the second named input of §6's Proposition 6.1, and Lemma 5.3 as well.
-/import CountingOMinimal.Section5.GeneralDimAssembly
import CountingOMinimal.Section5.MeasureNormalization
import CountingOMinimal.Section5.Lemma54Projections

namespace CountingOMinimal

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal NNReal Topology

noncomputable section

/-- A definable set has Lebesgue-null frontier.  Full-dimensional cells of an
adapted decomposition are open and lie on one side of the set, so the frontier
is covered by the finitely many lower-dimensional cells. -/
theorem volume_frontier_eq_zero_of_definable (S : OMinStructure) {n : ℕ}
    {A : Set (Space n)} (hdef : S.Definable n A) : volume (frontier A) = 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    rcases Set.eq_empty_or_nonempty A with rfl | hA
    · simp
    · have hAuniv : A = Set.univ := Set.eq_univ_of_forall fun x => by
        obtain ⟨y, hy⟩ := hA
        rwa [Subsingleton.elim x y]
      simp [hAuniv]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨D, hDcell, _hDdisj, hDcover, hDadapted⟩ :=
      theorem36Hypothesis_unconditional (S := S) n hnpos A hdef
    let B : Finset (Set (Space n)) := D.filter fun C =>
      ∃ d : ℕ, IsCell S n C d ∧ d < n
    have hfront : frontier A ⊆ ⋃₀ (B : Set (Set (Space n))) := by
      intro x hx
      obtain ⟨C, hCD, hxC⟩ := hDcover x
      obtain ⟨d, hC⟩ := hDcell C hCD
      by_cases hd : d = n
      · have hCopen : IsOpen C := (isCell_isOpen_iff S hC).2 hd
        have hxnot : x ∈ (interior A)ᶜ ∩ (interior Aᶜ)ᶜ := by
          rwa [← frontier_eq_inter_compl_interior]
        rcases hDadapted C hCD with hCA | hCA
        · have hxint : x ∈ interior A := interior_maximal hCA hCopen hxC
          exact (hxnot.1 hxint).elim
        · have hCAc : C ⊆ Aᶜ := fun y hy => Set.disjoint_left.1 hCA hy
          have hxint : x ∈ interior Aᶜ := interior_maximal hCAc hCopen hxC
          exact (hxnot.2 hxint).elim
      · have hdn : d < n := lt_of_le_of_ne hC.index_le hd
        refine ⟨C, ?_, hxC⟩
        change C ∈ B
        simp only [B, Finset.mem_filter]
        exact ⟨hCD, d, hC, hdn⟩
    apply measure_mono_null hfront
    apply (measure_sUnion_null_iff B.countable_toSet).2
    intro C hCB
    have hCB' : C ∈ B := by simpa using hCB
    obtain ⟨hCD, d, hC, hdn⟩ := by simpa only [B, Finset.mem_filter] using hCB'
    have hnull := (isJRectifiableModuloNull_cell_all S hC).higher_measure_eq_zero
      (j := n) hdn
    rwa [H_card_eq_volume_proved] at hnull

/-- Lemma 5.3, with boundedness unused: definability alone gives a null
frontier and hence all four measure identities. -/
theorem lemma_5_3_proved (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (_hbdd : Bornology.IsBounded A) :
    volume (frontier A) = 0 ∧ MeasurableSet A ∧ volume (interior A) = volume A ∧
      volume A = volume (closure A) := by
  have hnull := volume_frontier_eq_zero_of_definable S hdef
  exact ⟨hnull, S.measurableSet_of_definable hdef,
    measure_interior_of_null_frontier hnull, (measure_closure_of_null_frontier hnull).symm⟩


/-- Reindexing preserves Lebesgue measure. -/
theorem volume_restrictReindexEquiv_image {n : ℕ} (s : Finset (Fin n))
    (B : Set (Space s.card)) :
    volume (restrictReindexEquiv s '' B) = volume B := by
  have hpres : MeasurePreserving (restrictReindexEquiv s) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : s => ℝ) s.equivFin.symm
  have h := hpres.measure_preimage_equiv (restrictReindexEquiv s '' B)
  rw [Set.preimage_image_eq _ (restrictReindexEquiv s).injective] at h
  exact h.symm

/-- Closure and reindexing commute. -/
theorem restrictReindexEquiv_image_closure {n : ℕ} (s : Finset (Fin n))
    (B : Set (Space s.card)) :
    restrictReindexEquiv s '' closure B = closure (restrictReindexEquiv s '' B) := by
  exact (Homeomorph.piCongrLeft (Y := fun _ : s => ℝ) s.equivFin.symm).image_closure B

/-- The reindexed form of a coordinate projection. -/
theorem restrictReindexEquiv_image_coordMap {n : ℕ} (s : Finset (Fin n))
    (A : Set (Space n)) :
    restrictReindexEquiv s ''
      (coordMap (fun i => ((s.equivFin.symm i : s) : Fin n)) '' A) = s.restrict '' A := by
  rw [Set.image_image]
  congr 1
  funext x
  exact restrictReindexEquiv_coordMap s x

/-- Taking the closure does not change the Lebesgue measure of a bounded
definable coordinate projection. -/
theorem volume_restrict_image_closure (S : OMinStructure) {n : ℕ}
    {A : Set (Space n)} (hdef : S.Definable n A) (hbdd : Bornology.IsBounded A)
    (s : Finset (Fin n)) :
    volume (s.restrict '' A) = volume (s.restrict '' closure A) := by
  let e : Fin s.card → Fin n := fun i => ((s.equivFin.symm i : s) : Fin n)
  let B : Set (Space s.card) := coordMap e '' A
  have hBdef : S.Definable s.card B := definable_coordMap_image S e hdef
  have himage : restrictReindexEquiv s '' B = s.restrict '' A := by
    exact restrictReindexEquiv_image_coordMap s A
  have hsource : volume B = volume (closure B) :=
    (measure_closure_of_null_frontier (volume_frontier_eq_zero_of_definable S hBdef)).symm
  calc
    volume (s.restrict '' A) = volume (restrictReindexEquiv s '' B) := by rw [himage]
    _ = volume B := volume_restrictReindexEquiv_image s B
    _ = volume (closure B) := hsource
    _ = volume (restrictReindexEquiv s '' closure B) :=
      (volume_restrictReindexEquiv_image s (closure B)).symm
    _ = volume (closure (restrictReindexEquiv s '' B)) := by
      rw [restrictReindexEquiv_image_closure]
    _ = volume (closure (s.restrict '' A)) := by rw [himage]
    _ = volume (s.restrict '' closure A) := by rw [restrict_image_closure hbdd]

/-- Closure invariance of every finite sum of coordinate-projection volumes. -/
theorem V_eq_V_closure_of_definable (S : OMinStructure) {n : ℕ}
    {A : Set (Space n)} (hdef : S.Definable n A) (hbdd : Bornology.IsBounded A)
    (j : ℕ) : V n A j = V n (closure A) j := by
  rw [V, V]
  split_ifs with hj
  · rfl
  · rw [Davenport.projVolume, Davenport.projVolume]
    apply Finset.sum_congr rfl
    intro s _hs
    simp only [Measure.real_def]
    rw [volume_restrict_image_closure S hdef hbdd s]


/-- Lemma 5.4, including both the projection clause and closure invariance. -/
theorem lemma_5_4_closure (S : OMinStructure) {m n j : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    (∀ T : Space m, ∀ s : Finset (Fin n), s.card = j →
        MeasurableSet (s.restrict '' fiber Z T) ∧ volume (s.restrict '' fiber Z T) < ⊤) ∧
      ∀ T : Space m, V n (fiber Z T) j = V n (closure (fiber Z T)) j := by
  constructor
  · intro T s _hs
    exact lemma_5_4_projections S hZ hb T s
  · intro T
    exact V_eq_V_closure_of_definable S (lemma_3_1_vi_proof S hZ T) (hb T) j

end
end CountingOMinimal

#print axioms CountingOMinimal.volume_frontier_eq_zero_of_definable
#print axioms CountingOMinimal.lemma_5_3_proved
#print axioms CountingOMinimal.volume_restrictReindexEquiv_image
#print axioms CountingOMinimal.volume_restrict_image_closure
#print axioms CountingOMinimal.V_eq_V_closure_of_definable
#print axioms CountingOMinimal.lemma_5_4_closure
