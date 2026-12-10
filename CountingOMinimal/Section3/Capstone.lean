/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The downstream capstone: uniform finiteness at every base dimension ⇒ `h313` ⇒ Lemma 4.1

The swarm's `dense_goodFiberLocus` (general base dimension `m`) supplies, at every `m`,
uniform finiteness of the fibres of a definable family over `Space m`.  This file records what
that gives *downstream*: Theorem 3.6 in the form `Theorem36Hypothesis`, hence the hypothesis
`h313` of `CountingOMinimal/Section4/Reduction.lean`, hence the paper's Lemma 4.1.

The whole §3 assembly `h313_of_theorem36`, `lemma_4_1_of_theorem36` is already in
`CountingOMinimal/Section3/Corollary313.lean`; the only thing missing was the general-`m`
induction producing `Theorem36Hypothesis` from uniform finiteness at every dimension, and that
induction step is `cellDecomposition_succ_of_uniformFiniteness_all`
(`CountingOMinimal/Section3/CellDecomp3.lean:1895`):

  `RefinedBase m → UF_m → CD_{m+1}`  for every definable `A ⊆ ℝ^{m+1}`.

So `(∀ m, UF_m)` together with `(∀ m, RefinedBase m)` gives Theorem 3.6 in every dimension.  The
second input is **not** disposable: `RefinedBase m` is `CD_m` in its family-adapted form together
with piecewise continuity `PC_m` (`refinedBase_of_cdFam_pc`), and the single-set `CD_m` that the
induction produces is strictly weaker than the family form
(`CountingOMinimal/Section3/CellDecomp3.lean`, docstring of `CellDecompositionFam`).  Everything
here is unconditional in `RefinedBase`-free form only at `m = 1`, where `refinedBase_one` holds.

No `sorry`, no `axiom`, no `native_decide`.
-/
import CountingOMinimal.Section3.CellDecomp3
import CountingOMinimal.Section3.Corollary313
import CountingOMinimal.Section3.BaseCase36
import CountingOMinimal.Section3.UniformFiniteness
import CountingOMinimal.Section3.Theorem36Induction
import CountingOMinimal.Section3.OpenContinuity
import CountingOMinimal.Section3.LevelStep

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. `Theorem36Hypothesis` from uniform finiteness and the refined base decomposition -/

/-- **Theorem 3.6 in every dimension** from uniform finiteness at every base dimension and the
refined base decomposition at every dimension.  The induction is entirely carried by
`cellDecomposition_succ_of_uniformFiniteness_all`; no bookkeeping beyond `n = m + 1`. -/
theorem theorem36Hypothesis_of_uniformFiniteness (hUF : ∀ m : ℕ, HasUniformFiniteness S m)
    (hRB : ∀ m : ℕ, RefinedBase S (m + 1)) : Theorem36Hypothesis S := by
  intro n hn A hA
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | h2
  · subst h1
    exact theorem36_one (S := S) hA
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact cellDecomposition_succ_of_uniformFiniteness_all (S := S) (m := m + 1) (hRB m)
      (hUF (m + 1)) hA

/-- The same with the two inputs of `RefinedBase m` exposed: family-adapted cell decomposition and
piecewise continuity at every dimension. -/
theorem theorem36Hypothesis_of_uniformFiniteness_cdFam_pc
    (hUF : ∀ m : ℕ, HasUniformFiniteness S m)
    (hfam : ∀ m : ℕ, CellDecompositionFam S (m + 1))
    (hpc : ∀ m : ℕ, PiecewiseContinuity S (m + 1)) : Theorem36Hypothesis S :=
  theorem36Hypothesis_of_uniformFiniteness (S := S) hUF
    (fun m => refinedBase_of_cdFam_pc (S := S) (hfam m) (hpc m))

/-! ## 2. `h313` and Lemma 4.1 -/

/-- **`h313` of `CountingOMinimal/Section4/Reduction.lean`**, from uniform finiteness at every base
dimension and the refined base decomposition at every dimension. -/
theorem h313_of_uniformFiniteness (hUF : ∀ m : ℕ, HasUniformFiniteness S m)
    (hRB : ∀ m : ℕ, RefinedBase S (m + 1)) :
    ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M :=
  h313_of_theorem36 (S := S) (theorem36Hypothesis_of_uniformFiniteness (S := S) hUF hRB)

/-- **Lemma 4.1** (Barroero--Widmer, §4), from uniform finiteness at every base dimension and the
refined base decomposition at every dimension. -/
theorem lemma_4_1_of_uniformFiniteness {m n : ℕ} (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hUF : ∀ k : ℕ, HasUniformFiniteness S k)
    (hRB : ∀ k : ℕ, RefinedBase S (k + 1)) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_of_theorem36 S Z hZ (theorem36Hypothesis_of_uniformFiniteness (S := S) hUF hRB)

/-- `h313` from the two primitive inputs (`CD_m` family form and `PC_m` at every dimension). -/
theorem h313_of_uniformFiniteness_cdFam_pc (hUF : ∀ m : ℕ, HasUniformFiniteness S m)
    (hfam : ∀ m : ℕ, CellDecompositionFam S (m + 1))
    (hpc : ∀ m : ℕ, PiecewiseContinuity S (m + 1)) :
    ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M :=
  h313_of_theorem36 (S := S)
    (theorem36Hypothesis_of_uniformFiniteness_cdFam_pc (S := S) hUF hfam hpc)

/-! ## 3. What is unconditional already: `UF_1`, and `UF_0`

The `m = 1` instance of `UF` is the tree's `U1` (`u1_target`), so the hypothesis `hUF` of the
capstone is not vacuous in its first two values; `UF_0` is `hasUniformFiniteness_zero`. -/

/-- `UF_1` in the `HasUniformFiniteness` form, from the tree's `u1_target`. -/
theorem hasUniformFiniteness_one : HasUniformFiniteness S 1 :=
  hasUniformFiniteness_one_of_vfibBound (S := S) (u1_target S)

/-- `UF` holds at `0` and `1` unconditionally. -/
theorem hasUniformFiniteness_zero_one :
    HasUniformFiniteness S 0 ∧ HasUniformFiniteness S 1 :=
  ⟨hasUniformFiniteness_zero (S := S), hasUniformFiniteness_one (S := S)⟩

/-! ## 4. `RefinedCD` and `RefinedBase` are the same missing hypothesis

`CountingOMinimal/Section3/LevelStep.lean:346` (`RefinedCD S K`) and
`CountingOMinimal/Section3/CellDecomp3.lean:226` (`RefinedBase S m`) are two spellings of one
statement: a cell decomposition of the base adapted to a finite family of definable sets and to a
target set, on whose cells a finite family of definable functions is continuous.  The first is
indexed by `Type`-families and carries the continuity region `P` of the reference's
`HasRecursivePiecewiseContinuity`; the second is indexed by `Finset`s and folds the target set into
`IsCellPartitionAdapted`.  They are interderivable, so the two halves of the port (my capstone,
which consumes `RefinedBase`, and the consumer assembly `.ultramath/smxd8mulu/m4`, which consumes
`RefinedCD`) share one named gap rather than two. -/

/-- `RefinedCD K → RefinedBase K`. -/
theorem refinedBase_of_refinedCD {m : ℕ} (h : RefinedCD S m) : RefinedBase S m := by
  classical
  intro As fs T hAs hfs hT
  letI : Fintype {A : Set (Space m) // A ∈ insert T As} :=
    Fintype.ofFinset (insert T As) (fun a => Iff.rfl)
  letI : Fintype {f : Space m → ℝ // f ∈ fs} := Fintype.ofFinset fs (fun f => Iff.rfl)
  have hgraph : ∀ i : {f : Space m → ℝ // f ∈ fs},
      S.IsDefinableMap (fun x : Space m => (fun _ : Fin 1 => (i : Space m → ℝ) x)) := by
    intro i
    have hg : graphOn (i : Space m → ℝ) =
        graphOf (fun x : Space m => (fun _ : Fin 1 => (i : Space m → ℝ) x)) := by
      rw [graphOn, graphOf_space_one_eq]
      ext p
      exact eq_comm
    simpa only [OMinStructure.IsDefinableMap, hg] using hfs i.1 i.2
  obtain ⟨D, hcell, hdisj, hcov, hadapt, hcont⟩ :=
    h {A : Set (Space m) // A ∈ insert T As} (fun i => i.1)
      (fun i => by
        rcases Finset.mem_insert.mp i.2 with h | h
        · exact h.symm ▸ hT
        · exact hAs i.1 h)
      {f : Space m → ℝ // f ∈ fs} (fun i => i.1) hgraph (univ : Set (Space m))
      (definable_univ S m)
  refine ⟨D, ⟨hcell, hdisj, hcov, fun C hC => hadapt ⟨T, Finset.mem_insert_self T As⟩ C hC⟩,
    fun A hA => hadapt ⟨A, Finset.mem_insert_of_mem hA⟩, ?_⟩
  intro C hC f hf
  exact hcont ⟨f, hf⟩ C hC (Set.subset_univ C)

/-- `RefinedBase K → RefinedCD K`. -/
theorem refinedCD_of_refinedBase {K : ℕ} (h : RefinedBase S K) : RefinedCD S K := by
  classical
  intro ι _ F hF κ _ g hg P hP
  have hAs : ∀ A ∈ Finset.univ.image F, S.Definable K A := by
    intro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    exact hF i
  have hfs : ∀ f ∈ Finset.univ.image g, S.Definable (K + 1) (graphOn f) := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    have hgi := hg i
    have heq : graphOf (fun x : Space K => (fun _ : Fin 1 => g i x)) = graphOn (g i) := by
      rw [graphOn, graphOf_space_one_eq]
      ext p
      exact eq_comm
    simpa only [OMinStructure.IsDefinableMap, heq] using hgi
  obtain ⟨D, hD, hpart, hcont⟩ := h _ _ P hAs hfs hP
  obtain ⟨hcell, hdisj, hcov, -⟩ := hD
  refine ⟨D, hcell, hdisj, hcov, ?_, ?_⟩
  · intro i C hC
    exact hpart (F i) (Finset.mem_image_of_mem F (Finset.mem_univ i)) C hC
  · intro i C hC _
    exact hcont C hC (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i))

/-- **The capstone in the `RefinedCD` spelling** (the shape the consumer assembly at
`.ultramath/smxd8mulu/m4` uses): `UF` at every base dimension plus `RefinedCD` at every dimension
gives Theorem 3.6. -/
theorem theorem36Hypothesis_of_uniformFiniteness_refinedCD
    (hUF : ∀ m : ℕ, HasUniformFiniteness S m) (hR : ∀ m : ℕ, RefinedCD S (m + 1)) :
    Theorem36Hypothesis S :=
  theorem36Hypothesis_of_uniformFiniteness (S := S) hUF
    (fun m => refinedBase_of_refinedCD (S := S) (hR m))

/-- `h313` from `UF` and `RefinedCD` at every base dimension. -/
theorem h313_of_uniformFiniteness_refinedCD (hUF : ∀ m : ℕ, HasUniformFiniteness S m)
    (hR : ∀ m : ℕ, RefinedCD S (m + 1)) :
    ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M :=
  h313_of_theorem36 (S := S) (theorem36Hypothesis_of_uniformFiniteness_refinedCD (S := S) hUF hR)

/-- **Lemma 4.1** from `UF` and `RefinedCD` at every base dimension. -/
theorem lemma_4_1_of_uniformFiniteness_refinedCD {m n : ℕ} (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hUF : ∀ k : ℕ, HasUniformFiniteness S k)
    (hR : ∀ k : ℕ, RefinedCD S (k + 1)) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_of_theorem36 S Z hZ
    (theorem36Hypothesis_of_uniformFiniteness_refinedCD (S := S) hUF hR)

/-! ## 4. The second route: `h313` from the fibre-decomposition gap

`CountingOMinimal/Section3/Theorem36Induction.lean` reduces Theorem 3.6 to the single named gap
`FibreDecompositionGap S` (a fibre description over each cell of an adapted base partition).
Composing it with the §3 assembly gives `h313` and Lemma 4.1 from that gap alone, i.e. without
passing through `UF_m` or `RefinedBase m` at all.  The two routes are independent; whichever is
closed first gives the paper's Lemma 4.1. -/

/-- Theorem 3.6 from the fibre-decomposition gap. -/
theorem theorem36Hypothesis_of_fibreGap (hgap : FibreDecompositionGap S) :
    Theorem36Hypothesis S :=
  theorem36_of_fibreGap S hgap

/-- `h313` from the fibre-decomposition gap. -/
theorem h313_of_fibreGap (hgap : FibreDecompositionGap S) :
    ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M :=
  h313_of_theorem36 (S := S) (theorem36_of_fibreGap S hgap)

/-- **Lemma 4.1** from the fibre-decomposition gap. -/
theorem lemma_4_1_of_fibreGap {m n : ℕ} (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hgap : FibreDecompositionGap S) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_of_theorem36 S Z hZ (theorem36_of_fibreGap S hgap)

/-! ## 5. Vocabulary bridge

`CountingOMinimal/Section3/OpenContinuity.lean` and `CountingOMinimal/Section3/CellDecomp3.lean`
introduce the same two Chapter-2 statements under different names (`…OC` and plain).  The
definitions are syntactically the same statement, so the two vocabularies agree definitionally;
this is recorded here so that the `OC`-vocabulary lemmas (`OpenSubsetContinuityOC`,
`HasVerticalEndpointsOC`, `definable_…`) can be cited against the `CellDecomp3` interface. -/

/-- `HasUniformFinitenessOC` and `HasUniformFiniteness` are the same statement. -/
theorem hasUniformFinitenessOC_iff (m : ℕ) :
    HasUniformFinitenessOC S m ↔ HasUniformFiniteness S m := Iff.rfl

/-- `CellDecompositionOC` and `CellDecomposition` are the same statement. -/
theorem cellDecompositionOC_iff (m : ℕ) :
    CellDecompositionOC S m ↔ CellDecomposition S m := Iff.rfl

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.theorem36Hypothesis_of_uniformFiniteness
#print axioms CountingOMinimal.theorem36Hypothesis_of_uniformFiniteness_cdFam_pc
#print axioms CountingOMinimal.h313_of_uniformFiniteness
#print axioms CountingOMinimal.lemma_4_1_of_uniformFiniteness
#print axioms CountingOMinimal.h313_of_uniformFiniteness_cdFam_pc
#print axioms CountingOMinimal.hasUniformFiniteness_one
#print axioms CountingOMinimal.hasUniformFiniteness_zero_one
#print axioms CountingOMinimal.refinedBase_of_refinedCD
#print axioms CountingOMinimal.refinedCD_of_refinedBase
#print axioms CountingOMinimal.theorem36Hypothesis_of_uniformFiniteness_refinedCD
#print axioms CountingOMinimal.h313_of_uniformFiniteness_refinedCD
#print axioms CountingOMinimal.lemma_4_1_of_uniformFiniteness_refinedCD
#print axioms CountingOMinimal.theorem36Hypothesis_of_fibreGap
#print axioms CountingOMinimal.h313_of_fibreGap
#print axioms CountingOMinimal.lemma_4_1_of_fibreGap
#print axioms CountingOMinimal.hasUniformFinitenessOC_iff
#print axioms CountingOMinimal.cellDecompositionOC_iff
