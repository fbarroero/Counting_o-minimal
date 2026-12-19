/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.DefinableMeasurable
import CountingOMinimal.Section3.MapCalculus

/-!
# §5: the projection clause of Lemma 5.4

Lemma 5.4 says that, for a definable family with bounded fibres, every coordinate projection of
every fibre is measurable with finite volume, and that `V_j(Z_T) = V_j(cl Z_T)`.

This file proves the first clause, without the paper's `s.card = j` and `1 ≤ j ≤ n - 1`
restrictions (so it covers every coordinate projection), from the definability of the fibres:

* `lemma_5_4_projections` — `MeasurableSet (s.restrict '' fiber Z T) ∧ volume (⋯) < ⊤`;
* `measurableSet_restrict_image_of_definable`, `volume_restrict_image_lt_top`,
  `definable_coordMap_image` — the reusable pieces (definability of coordinate-selection images,
  measurability of `Finset.restrict` projections, finiteness from the compact projected closure);
* `restrict_image_closure` — for bounded `A`, `s.restrict '' closure A = closure (s.restrict '' A)`;
* `V_mono` — monotonicity on subsets of a bounded set, used here for closures
  and in §7 for frontiers.

`Section5.FrontierNull` proves equality under closure for bounded definable sets
by applying Lemma 5.3 to their coordinate projections.
-/

namespace CountingOMinimal

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal NNReal Topology

noncomputable section

/-- Images of definable sets under coordinate-selection maps are definable. -/
theorem definable_coordMap_image (S : OMinStructure) {n k : ℕ}
    (e : Fin k → Fin n) {A : Set (Space n)} (hA : S.Definable n A) :
    S.Definable k (coordMap e '' A) := by
  classical
  have hH : S.Definable (n + k)
      {p : Space (n + k) | snd (m := n) (n := k) p =
        coordMap e (fst (m := n) (n := k) p)} := by
    have hset : {p : Space (n + k) | snd (m := n) (n := k) p =
          coordMap e (fst (m := n) (n := k) p)} =
        ⋂ i ∈ (Finset.univ : Finset (Fin k)),
          {p : Space (n + k) | p (Fin.natAdd n i) = p (Fin.castAdd k (e i))} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_univ, true_implies]
      constructor
      · intro hp i
        exact congr_fun hp i
      · intro hp
        funext i
        exact hp i
    rw [hset]
    exact definable_coordEqs S Finset.univ _ _
  have hφ : DMapOn S (Set.univ : Set (Space n)) (coordMap e) := by
    convert hH using 1
    ext p
    simp
  have himage := definableMap_image S (D := (Set.univ : Set (Space n))) hA hφ
  simpa using himage

/-- Reindex coordinates from `Fin s.card` to the subtype of a finite coordinate set. -/
def restrictReindexEquiv {n : ℕ} (s : Finset (Fin n)) :
    Space s.card ≃ᵐ (s → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) s.equivFin.symm

@[simp] theorem restrictReindexEquiv_coordMap {n : ℕ} (s : Finset (Fin n))
    (x : Space n) :
    restrictReindexEquiv s
      (coordMap (fun i => ((s.equivFin.symm i : s) : Fin n)) x) = s.restrict x := by
  funext i
  simp [restrictReindexEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
    Equiv.piCongrLeft', coordMap, Finset.restrict]

/-- Every coordinate projection of a definable set is Borel measurable. -/
theorem measurableSet_restrict_image_of_definable (S : OMinStructure)
    {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A) (s : Finset (Fin n)) :
    MeasurableSet (s.restrict '' A) := by
  let e : Fin s.card → Fin n := fun i => ((s.equivFin.symm i : s) : Fin n)
  have hdef : S.Definable s.card (coordMap e '' A) := definable_coordMap_image S e hA
  have hmeas : MeasurableSet (restrictReindexEquiv s '' (coordMap e '' A)) :=
    (restrictReindexEquiv s).measurableSet_image.2 (S.measurableSet_of_definable hdef)
  have heq : restrictReindexEquiv s '' (coordMap e '' A) = s.restrict '' A := by
    rw [Set.image_image]
    congr 1
    funext x
    exact restrictReindexEquiv_coordMap s x
  rwa [heq] at hmeas

/-- Every coordinate projection of a bounded set has finite Lebesgue measure. -/
theorem volume_restrict_image_lt_top {n : ℕ} {A : Set (Space n)}
    (hA : Bornology.IsBounded A) (s : Finset (Fin n)) :
    volume (s.restrict '' A) < ⊤ := by
  have hcompact : IsCompact (s.restrict '' closure A) :=
    hA.isCompact_closure.image (Finset.continuous_restrict s)
  exact lt_of_le_of_lt (measure_mono (Set.image_mono subset_closure)) hcompact.measure_lt_top

/-- Continuous projection commutes with closure on bounded sets. -/
theorem restrict_image_closure {n : ℕ} {A : Set (Space n)}
    (hA : Bornology.IsBounded A) (s : Finset (Fin n)) :
    s.restrict '' closure A = closure (s.restrict '' A) := by
  have hcompact : IsCompact (s.restrict '' closure A) :=
    hA.isCompact_closure.image (Finset.continuous_restrict s)
  apply Subset.antisymm
  · exact image_closure_subset_closure_image (Finset.continuous_restrict s)
  · exact closure_minimal (Set.image_mono subset_closure) hcompact.isClosed

/-- Projection volumes are monotone on subsets of a bounded set. Boundedness
ensures the real-valued measures of the larger projections are finite. -/
lemma V_mono {n : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B)
    (hB : Bornology.IsBounded B) (j : ℕ) : V n A j ≤ V n B j := by
  unfold V
  split
  · exact le_rfl
  · unfold Davenport.projVolume
    exact Finset.sum_le_sum fun s _ =>
      measureReal_mono (image_mono hAB) (volume_restrict_image_lt_top hB s).ne

/-- Monotonicity of the projected-volume sum under taking closures of bounded sets. -/
theorem V_le_V_closure {n : ℕ} {A : Set (Space n)} (hA : Bornology.IsBounded A) (j : ℕ) :
    V n A j ≤ V n (closure A) j :=
  V_mono subset_closure hA.closure j

/-- The projection clause of Lemma 5.4, without the irrelevant index restrictions. -/
theorem lemma_5_4_projections (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) :
    ∀ T : Space m, ∀ s : Finset (Fin n),
      MeasurableSet (s.restrict '' fiber Z T) ∧ volume (s.restrict '' fiber Z T) < ⊤ := by
  intro T s
  have hdef : S.Definable n (fiber Z T) := lemma_3_1_vi_proof S hZ T
  exact ⟨measurableSet_restrict_image_of_definable S hdef s,
    volume_restrict_image_lt_top (hb T) s⟩

end
end CountingOMinimal

#print axioms CountingOMinimal.definable_coordMap_image
#print axioms CountingOMinimal.restrictReindexEquiv_coordMap
#print axioms CountingOMinimal.measurableSet_restrict_image_of_definable
#print axioms CountingOMinimal.volume_restrict_image_lt_top
#print axioms CountingOMinimal.restrict_image_closure
#print axioms CountingOMinimal.V_le_V_closure
#print axioms CountingOMinimal.lemma_5_4_projections
