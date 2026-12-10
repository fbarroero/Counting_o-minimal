/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

The `m = 2` fibre-count assembly.

Swarm `smxd6bnni`, member `m4`, direction `d9`.

`A` is a definable family of *finite real fibres* over `Space 2`.  The file reduces the uniform
bound on the fibre count to three named inputs, and proves the part of the reduction that needs
no chart:

* `uf_zero` — uniform finiteness over the `0`-dimensional base `Space 0` (trivial).
* `ncard_eq_of_locConst` — **on a preconnected base cell on which the fibre count is locally
  constant at every point, the count is constant** (the point of `IsCell.isPreconnected`).
* `countBound_of_chartedGoodLocus` — if the good locus `D` (a definable dense set of base points
  with locally constant fibre count) is adapted to a cell partition and every cell *off* `D` is
  the image of a definable map from a **strictly lower** dimension, then the count is uniformly
  bounded.

Together with `CellGeom.IsCell.isOpen_of_index_eq` and
`CellGeom.IsCell.index_lt_of_interior_eq_empty` (a full-index cell is open, so a cell that avoids
the dense set `D` is *not* full-dimensional) this sharpens the chart requirement: only cells of
index `≤ 1`, i.e. **curves and points of `Space 2`**, need a parametrization — cells of full index
never do.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer.
-/
import CountingOMinimal.Section3.MapCalculus
import CountingOMinimal.Section3.UniformFiniteness
import CountingOMinimal.Section3.DimCell
import CountingOMinimal.Section3.Param
import CountingOMinimal.Section3.Cells

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 0. Cell geometry (repeated from `CellGeom.lean` so this file stands alone) -/

theorem continuous_init2 {n : ℕ} : Continuous (init : Space (n + 1) → Space n) := by
  refine continuous_pi (fun i => ?_)
  exact continuous_apply (Fin.castSucc i)

theorem continuous_lastCoord_ereal2 {n : ℕ} :
    Continuous (fun p : Space (n + 1) => (lastCoord p : EReal)) :=
  continuous_coe_real_ereal.comp (continuous_apply (Fin.last n))

theorem isOpen_ivlRegion2 {n : ℕ} {X : Set (Space n)} (hXo : IsOpen X) {f g : Space n → EReal}
    (hf : ContinuousOn f X) (hg : ContinuousOn g X) :
    IsOpen {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hpX, h1, h2⟩
  have hfAt : ContinuousAt (fun q : Space (n + 1) => f (init q)) p :=
    (hf.continuousAt (hXo.mem_nhds hpX)).comp continuous_init2.continuousAt
  have hgAt : ContinuousAt (fun q : Space (n + 1) => g (init q)) p :=
    (hg.continuousAt (hXo.mem_nhds hpX)).comp continuous_init2.continuousAt
  have hL : ContinuousAt (fun q : Space (n + 1) => (lastCoord q : EReal)) p :=
    continuous_lastCoord_ereal2.continuousAt
  have hUX : {q : Space (n + 1) | init q ∈ X} ∈ 𝓝 p :=
    (hXo.preimage continuous_init2).mem_nhds hpX
  refine Filter.mem_of_superset
    (Filter.inter_mem (Filter.inter_mem hUX (hfAt.eventually_lt hL h1))
      (hL.eventually_lt hgAt h2)) ?_
  rintro q ⟨⟨hqX, hq1⟩, hq2⟩
  exact ⟨hqX, hq1, hq2⟩

/-- **A cell whose index is the ambient dimension is open.** -/
theorem IsCell.isOpen_of_index_eq :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → d = n → IsOpen C
  | 1, 0, _, .point r, hd => absurd hd (by omega)
  | 1, 1, _, .interval a b hab, _ =>
      isOpen_Ioo.preimage (continuous_coe_real_ereal.comp (continuous_apply (0 : Fin 1)))
  | n + 1, d, _, .graph hX hf hdef, hd => absurd hd (by
      have := IsCell.index_le hX
      omega)
  | n + 1, d + 1, _, .ivl hX hf hg hfd hgd hfg, hd =>
      isOpen_ivlRegion2 (IsCell.isOpen_of_index_eq hX (by omega)) hf hg

/-- **A cell with empty interior is not full-dimensional.** -/
theorem IsCell.index_lt_of_interior_eq_empty {n d : ℕ} {C : Set (Space n)}
    (h : IsCell S n C d) (hint : interior C = ∅) : d < n := by
  rcases lt_or_eq_of_le (IsCell.index_le h) with hlt | heq
  · exact hlt
  · exfalso
    have ho : IsOpen C := IsCell.isOpen_of_index_eq h heq
    rw [ho.interior_eq] at hint
    obtain ⟨x, hx⟩ := IsCell.nonempty h
    rw [hint] at hx
    exact hx

/-! ## 1. The fibre notation of `MapCalculus` against `vfib` -/

theorem preFibR_eq_vfib {A : Set (Space 2)} (x : Space 1) : preFibR A x = vfib A x := by
  ext y
  rw [mem_vfib]
  rfl

/-! ## 2. Uniform finiteness over the zero-dimensional base -/

/-- **`U₀`**: over `Space 0` every family is constant, so its fibre count is bounded by itself. -/
theorem uf_zero (B : Set (Space (0 + 1))) :
    ∃ k : ℕ, ∀ p : Space 0, (preFibR B p).ncard ≤ k := by
  refine ⟨(preFibR B (fun i => Fin.elim0 i)).ncard, fun p => ?_⟩
  have hp : p = (fun i : Fin 0 => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
  rw [hp]

/-! ## 3. Local constancy of the fibre count -/

/-- The fibre count of `A` is locally constant at `x`, in the "equal to its own value" form. -/
def LocConstCount2 (A : Set (Space 3)) (x : Space 2) : Prop :=
  ∀ᶠ x' in 𝓝 x, (preFibR A x').ncard = (preFibR A x).ncard

/-- **The fibre count is constant on a preconnected set of points at which it is locally
constant.**  The locus `U` where the count equals its value at `x`, and its complement `V` in
`C`, are closed in `C`; a point of `C ∩ closure U ∩ closure V` would contradict local constancy
at that point.  Preconnectedness of `C` then forces `C ⊆ closure U` (the other alternative is
impossible at `x`), and local constancy at `y` finishes. -/
theorem ncard_eq_of_locConst {A : Set (Space 3)} {C : Set (Space 2)}
    (hpre : IsPreconnected C) (hlc : ∀ x ∈ C, LocConstCount2 A x)
    {x y : Space 2} (hx : x ∈ C) (hy : y ∈ C) :
    (preFibR A x).ncard = (preFibR A y).ncard := by
  classical
  set U : Set (Space 2) := {z | z ∈ C ∧ (preFibR A z).ncard = (preFibR A x).ncard} with hU
  set V : Set (Space 2) := {z | z ∈ C ∧ (preFibR A z).ncard ≠ (preFibR A x).ncard} with hV
  have hfU : ∀ z ∈ U, (preFibR A z).ncard = (preFibR A x).ncard := fun z hz => hz.2
  have hfV : ∀ z ∈ V, (preFibR A z).ncard ≠ (preFibR A x).ncard := fun z hz => hz.2
  have hcov : C ⊆ U ∪ V := fun z hz => by
    by_cases h : (preFibR A z).ncard = (preFibR A x).ncard
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hmem : ∀ z ∈ C, ∀ᶠ z' in 𝓝 z, (preFibR A z').ncard = (preFibR A z).ncard :=
    fun z hz => hlc z hz
  have hdisj : C ∩ (closure U ∩ closure V) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzC, hzU, hzV⟩
    obtain ⟨a, haU, ha⟩ := ((mem_closure_iff_frequently.mp hzU).and_eventually (hmem z hzC)).exists
    obtain ⟨b, hbV, hb⟩ := ((mem_closure_iff_frequently.mp hzV).and_eventually (hmem z hzC)).exists
    exact hfV b hbV ((hb.trans ha.symm).trans (hfU a haU))
  have hsub : C ⊆ closure U ∪ closure V := by
    intro z hz
    rcases hcov hz with h | h
    · exact Or.inl (subset_closure h)
    · exact Or.inr (subset_closure h)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre (closure U) (closure V)
    isClosed_closure isClosed_closure hsub hdisj with hcl | hcl
  · obtain ⟨a, haU, ha⟩ := ((mem_closure_iff_frequently.mp (hcl hy)).and_eventually (hmem y hy)).exists
    exact (hfU a haU).symm.trans ha
  · obtain ⟨b, hbV, hb⟩ := ((mem_closure_iff_frequently.mp (hcl hx)).and_eventually (hmem x hx)).exists
    exact (hfV b hbV hb).elim

/-- The "there is a locally constant value" form implies the "equal to its own value" form. -/
theorem locConstCount2_of_eventually_eq {A : Set (Space 3)} {x : Space 2} {k : ℕ}
    (h : ∀ᶠ x' in 𝓝 x, (preFibR A x').ncard = k) : LocConstCount2 A x := by
  have hx : (preFibR A x).ncard = k := h.self_of_nhds
  filter_upwards [h] with x' hx'
  rw [hx', hx]

/-- **A continuous definable fan of level functions through a base point makes the fibre count
locally constant there** — the `m = 2` analogue of `Section3/GoodDense.locConstCount_of_fan`, and
the interface a window-locus or `β`/neighbour construction has to hit.  Neither continuity nor
definability of the `t i` is needed: only that they enumerate the fibre injectively near `x`. -/
theorem locConstCount2_of_fan {A : Set (Space 3)} {x : Space 2} {k : ℕ}
    {t : Fin k → Space 2 → ℝ} {U : Set (Space 2)} (hU : U ∈ 𝓝 x)
    (hfib : ∀ x' ∈ U, preFibR A x' = Set.range (fun i => t i x'))
    (hinj : ∀ x' ∈ U, Function.Injective (fun i => t i x')) :
    LocConstCount2 A x := by
  refine locConstCount2_of_eventually_eq (k := k) ?_
  refine Filter.mem_of_superset hU ?_
  intro x' hx'
  show (preFibR A x').ncard = k
  rw [hfib x' hx', Set.ncard_range_of_injective (hinj x' hx'), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-! ## 4. A cell disjoint from a dense set is not full-dimensional -/

/-- **A cell disjoint from a dense definable set has index at most `n - 1`**: it has empty
interior (`Dense.interior_compl`), and a full-index cell is open. -/
theorem IsCell.index_le_one_of_disjoint_dense {n d : ℕ} {C D : Set (Space n)}
    (hD : Dense D) (hdisj : Disjoint C D) (hC : IsCell S n C d) (hn : n = 2) : d ≤ 1 := by
  subst hn
  have hsub : C ⊆ Dᶜ := fun x hx => Set.disjoint_left.mp hdisj hx
  have hint : interior C = ∅ := by
    have h1 : interior C ⊆ interior Dᶜ := interior_mono hsub
    rw [hD.interior_compl] at h1
    exact Set.subset_empty_iff.mp h1
  have := IsCell.index_lt_of_interior_eq_empty hC hint
  omega

/-! ## 5. The assembly: a charted dense good locus bounds the fibre count -/

/-- **Uniform finiteness at `m = 2` from a charted dense good locus.**

The hypotheses are exactly the three inputs of the induction at the first non-trivial ambient
dimension:

* `hlc` — at every point of the good locus `D` the fibre count is locally constant (this is
  `Good`/`LocConstCount` of `Section3/GoodDense.lean`, and its *definability* is the single
  remaining gap of the `m = 2` step);
* `hpart` — a cell partition of `Space 2` adapted to `D` (Theorem 3.6 at `n = 2` for the set
  `D`, i.e. the general base decomposition);
* `hchart` — **every cell of index `≤ 1`** of that partition is the image of a definable map from
  `Space e` with `e < 2`.  This is where density enters: a cell that avoids `D` has empty
  interior, hence index `≤ 1` (`IsCell.index_le_one_of_disjoint_dense`), so a chart is needed
  **only for curves and points, never for a two-dimensional cell.**

The conclusion is the uniform fibre bound `UF₂` in the `preFibR` spelling. -/
theorem countBound_of_chartedGoodLocus {A : Set (Space 3)}
    (hA : S.Definable 3 A) (hfin : ∀ x : Space 2, (preFibR A x).Finite)
    {D : Set (Space 2)} {Dc : Finset (Set (Space 2))}
    (hdense : Dense D) (hlc : ∀ x ∈ D, LocConstCount2 A x)
    (hpart : IsCellPartitionAdapted S 2 Dc D)
    (hchart : ∀ C ∈ Dc, ∀ d : ℕ, IsCell S 2 C d → d ≤ 1 →
      ∃ (e : ℕ) (φ : Space e → Space 2), e < 2 ∧
        DMapOn S univ φ ∧ (∀ x : Space e, φ x ∈ C) ∧ (∀ y ∈ C, ∃ x : Space e, φ x = y)) :
    ∃ M : ℕ, ∀ x : Space 2, (preFibR A x).ncard ≤ M := by
  classical
  obtain ⟨hcell, -, hcov, hpartD⟩ := hpart
  -- uniform finiteness in every lower base dimension
  have hlower : ∀ d, d < 2 → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) →
      ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k := by
    intro d hd B hB hfinB
    interval_cases d
    · exact uf_zero B
    · obtain ⟨M, hM⟩ := u1_target S B hB (fun x => by
        rw [← preFibR_eq_vfib]; exact hfinB x)
      refine ⟨M, fun x => ?_⟩
      rw [preFibR_eq_vfib]
      exact hM x
  -- a bound on each cell of the partition
  have hb : ∀ c ∈ Dc, ∃ k : ℕ, ∀ x ∈ c, (preFibR A x).ncard ≤ k := by
    intro c hc
    rcases hpartD c hc with hsub | hdisj
    · -- the cell lies in the good locus: the count is constant on it
      obtain ⟨d, hcellc⟩ := hcell c hc
      obtain ⟨x₀, hx₀⟩ := IsCell.nonempty hcellc
      refine ⟨(preFibR A x₀).ncard, fun x hx => ?_⟩
      rw [ncard_eq_of_locConst (IsCell.isPreconnected hcellc)
        (fun z hz => hlc z (hsub hz)) hx hx₀]
    · -- the cell avoids the dense good locus, so it is a curve or a point, and its chart is a
      -- lower-dimensional definable surjection: pull the family back along it
      obtain ⟨d, hcellc⟩ := hcell c hc
      have hdle : d ≤ 1 := IsCell.index_le_one_of_disjoint_dense hdense hdisj hcellc rfl
      obtain ⟨e, φ, he, hφ, hmap, hsurj⟩ := hchart c hc d hcellc hdle
      exact exists_uniformBound_of_definableSurjection S (m := 2) hlower hA he hφ hmap hsurj
        (fun y _ => hfin y)
  exact exists_uniformBound_of_finite_cover Dc hcov hb





/-! ## 6. Curve charts: the graph of a definable function over a cell of `Space 1` -/

/-- Block coordinates of a point of `Space (1 + 2)`. -/
theorem fst_three (q : Space 3) : fst (m := 1) (n := 2) q = fun _ : Fin 1 => q 0 := by
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [fst]

theorem init_snd_three (q : Space 3) :
    init (snd (m := 1) (n := 2) q) = fun _ : Fin 1 => q 1 := by
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [init, snd]

theorem lastCoord_snd_three (q : Space 3) : lastCoord (snd (m := 1) (n := 2) q) = q 2 := by
  simp [lastCoord, snd]

/-- Block coordinates of a point of `Space (2 + 1)`. -/
theorem snd_three21 (q : Space 3) : snd (m := 2) (n := 1) q = fun _ : Fin 1 => q 2 := by
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [snd]

theorem fst_three21_zero (q : Space 3) : (fst (m := 2) (n := 1) q) 0 = q 0 := by
  simp [fst]

theorem lastCoord_three (q : Space 3) : lastCoord q = q 2 := by
  simp [lastCoord]

/-- **The graph of `t ↦ (t, f t)` over a cell `X` of `Space 1` is definable**, from the
definability of the graph of `f` over `X`: the `DMapOn` form that pulls a real-fibre family back
along a curve. -/
theorem dMapOn_graph_snocPt {X : Set (Space 1)} {f : Space 1 → ℝ}
    (hG : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)}) :
    DMapOn S X (fun t : Space 1 => snocPt t (f t)) := by
  -- the graph of the first-coordinate projection `Space 2 → Space 1`
  have hφgraph : S.Definable 3 (graphOf (fun u : Space 2 => fun _ : Fin 1 => u 0)) := by
    have hset : graphOf (fun u : Space 2 => fun _ : Fin 1 => u 0) = {q : Space 3 | q 0 = q 2} := by
      ext q
      simp only [graphOf, mem_ofPred_eq, snd_three21]
      exact ⟨fun h => congrFun h 0, fun h => by funext j; exact h⟩
    rw [hset]
    exact S.definable_eq 3 0 2
  have hsub := definable_substitution (S := S) (d := 2) (n := 1)
    (G := {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)}) hG
    (φ := fun u : Space 2 => fun _ : Fin 1 => u 0) hφgraph
  have h1 : S.Definable 3 {q : Space 3 | q 1 = q 0} := S.definable_eq 3 1 0
  have h := lemma_3_1_i_proof S hsub h1
  -- characterise `snd q = (fst q, f (fst q))` in coordinates
  have hstep : ∀ q : Space 3,
      (snd (m := 1) (n := 2) q = snocPt (fst (m := 1) (n := 2) q)
        (f (fst (m := 1) (n := 2) q)))
        ↔ ((fun _ : Fin 1 => q 1) = (fun _ : Fin 1 => q 0) ∧ q 2 = f (fun _ : Fin 1 => q 0)) := by
    intro q
    constructor
    · intro hq
      have h1' : init (snd (m := 1) (n := 2) q) = fst (m := 1) (n := 2) q := by
        rw [hq, init_snocPt]
      have h2' : lastCoord (snd (m := 1) (n := 2) q) = f (fst (m := 1) (n := 2) q) := by
        rw [hq, lastCoord_snocPt]
      rw [init_snd_three, fst_three] at h1'
      rw [lastCoord_snd_three, fst_three] at h2'
      exact ⟨h1', h2'⟩
    · rintro ⟨h1', h2'⟩
      have hsnoc : snd (m := 1) (n := 2) q
          = snocPt (init (snd (m := 1) (n := 2) q))
              (lastCoord (snd (m := 1) (n := 2) q)) := (snocPt_init_last _).symm
      rw [hsnoc, init_snd_three, lastCoord_snd_three, fst_three, h1', h2']
  -- the two membership descriptions agree
  have hiff : ∀ q : Space 3,
      (fst (m := 1) (n := 2) q ∈ X ∧
        snd (m := 1) (n := 2) q
          = snocPt (fst (m := 1) (n := 2) q) (f (fst (m := 1) (n := 2) q)))
      ↔ (snocPt ((fun u : Space 2 => fun _ : Fin 1 => u 0) (fst (m := 2) (n := 1) q))
            (lastCoord q) ∈ {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} ∧ q 1 = q 0) := by
    intro q
    rw [hstep q]
    constructor
    · rintro ⟨hX, heq, h2⟩
      refine ⟨⟨?_, ?_⟩, congrFun heq 0⟩
      · simp only [init_snocPt]
        simpa [fst_three, fst_three21_zero] using hX
      · simp only [lastCoord_snocPt]
        simpa [lastCoord_three, fst_three21_zero] using h2
    · rintro ⟨⟨hX, h2⟩, h10⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [init_snocPt] at hX
        simpa [fst_three, fst_three21_zero] using hX
      · funext i
        rw [h10]
      · simp only [lastCoord_snocPt] at h2
        simpa [lastCoord_three, fst_three21_zero] using h2
  have hgoal : ({q : Space 3 | fst (m := 1) (n := 2) q ∈ X ∧
      snd (m := 1) (n := 2) q
        = snocPt (fst (m := 1) (n := 2) q) (f (fst (m := 1) (n := 2) q))})
      = ({p : Space 3 | snocPt ((fun u : Space 2 => fun _ : Fin 1 => u 0)
            (fst (m := 2) (n := 1) p)) (lastCoord p) ∈
              {q : Space 2 | init q ∈ X ∧ lastCoord q = f (init q)}} ∩ {q : Space 3 | q 1 = q 0}) := by
    ext q
    exact hiff q
  show S.Definable (1 + 2) {q : Space (1 + 2) | fst q ∈ X ∧
    snd q = snocPt (fst q) (f (fst q))}
  rw [hgoal]
  exact h

/-! ## 7. The bound over a graph cell, and over a vertical interval over a point -/

/-- **The fibre count is uniformly bounded on the graph of a definable function over a cell of
`Space 1`** — the pullback along the curve plus `u₁`. -/
theorem exists_bound_of_graphCell {X : Set (Space 1)} {f : Space 1 → ℝ}
    (hG : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)})
    {A : Set (Space 3)} (hA : S.Definable 3 A) (hfin : ∀ x : Space 2, (preFibR A x).Finite) :
    ∃ k : ℕ, ∀ x ∈ {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)},
      (preFibR A x).ncard ≤ k := by
  classical
  set ψ : Space 1 → Space 2 := fun t => snocPt t (f t) with hψ
  have hφ : DMapOn S X ψ := by
    rw [hψ]
    exact dMapOn_graph_snocPt hG
  have hA' : S.Definable 2 (baseFiberPreimage X ψ A) := definable_baseFiberPreimage S hφ hA
  have hfin' : ∀ t : Space 1, (preFibR (baseFiberPreimage X ψ A) t).Finite :=
    finite_baseFiberPreimage (D := X) (φ := ψ) (fun x _ => hfin (ψ x))
  obtain ⟨M, hM⟩ := u1_target S (baseFiberPreimage X ψ A) hA'
    (fun t => by rw [← preFibR_eq_vfib]; exact hfin' t)
  refine ⟨M, fun x hx => ?_⟩
  have hxX : init x ∈ X := hx.1
  have hxe : ψ (init x) = x := by
    rw [hψ]
    show snocPt (init x) (f (init x)) = x
    rw [← hx.2, snocPt_init_last]
  have h1 : (preFibR (baseFiberPreimage X ψ A) (init x)).ncard
      = (preFibR A (ψ (init x))).ncard :=
    ncard_baseFiberPreimage (D := X) (φ := ψ) hxX
  have hkey : (preFibR A x).ncard
      = (preFibR (baseFiberPreimage X ψ A) (init x)).ncard := by
    rw [h1, hxe]
  rw [hkey, preFibR_eq_vfib]
  exact hM (init x)

/-- A coordinate hyperplane `{q : Space N | q i = c}` is definable. -/
theorem definable_coord_eq_const {N : ℕ} (i : Fin N) (c : ℝ) :
    S.Definable N {q : Space N | q i = c} := by
  have he : coordMap (fun _ : Fin 1 => i) ⁻¹' {x : Space 1 | x 0 = c} = {q : Space N | q i = c} := by
    ext q
    simp [coordMap]
  rw [← he]
  exact definable_coordMap_preimage S (fun _ : Fin 1 => i) (S.definable_point c)

/-- The graph of `t ↦ (r, t 0)`: a definable chart of a vertical line. -/
theorem dMapOn_const_snocPt (r : ℝ) :
    DMapOn S univ (fun t : Space 1 => snocPt (fun _ : Fin 1 => r) (t 0)) := by
  have h1 : S.Definable 3 {q : Space 3 | q 1 = r} := definable_coord_eq_const 1 r
  have h2 : S.Definable 3 {q : Space 3 | q 2 = q 0} := S.definable_eq 3 2 0
  have h := lemma_3_1_i_proof S h1 h2
  have hstep : ∀ q : Space 3,
      (snd (m := 1) (n := 2) q
        = snocPt (fun _ : Fin 1 => r) ((fst (m := 1) (n := 2) q) 0))
        ↔ (q 1 = r ∧ q 2 = q 0) := by
    intro q
    constructor
    · intro hq
      have h1' : init (snd (m := 1) (n := 2) q) = (fun _ : Fin 1 => r) := by
        rw [hq, init_snocPt]
      have h2' : lastCoord (snd (m := 1) (n := 2) q) = (fst (m := 1) (n := 2) q) 0 := by
        rw [hq, lastCoord_snocPt]
      rw [init_snd_three] at h1'
      rw [lastCoord_snd_three, fst_three] at h2'
      exact ⟨congrFun h1' 0, h2'⟩
    · rintro ⟨h1', h2'⟩
      have hsnoc : snd (m := 1) (n := 2) q
          = snocPt (init (snd (m := 1) (n := 2) q))
              (lastCoord (snd (m := 1) (n := 2) q)) := (snocPt_init_last _).symm
      rw [hsnoc, init_snd_three, lastCoord_snd_three, fst_three, h1', h2']
  have hgoal : {q : Space 3 | fst (m := 1) (n := 2) q ∈ (univ : Set (Space 1)) ∧
      snd (m := 1) (n := 2) q
        = snocPt (fun _ : Fin 1 => r) ((fst (m := 1) (n := 2) q) 0)}
      = ({q : Space 3 | q 1 = r} ∩ {q : Space 3 | q 2 = q 0}) := by
    ext q
    simp only [mem_ofPred_eq, mem_univ, true_and]
    exact hstep q
  show S.Definable (1 + 2) {q : Space (1 + 2) | fst q ∈ (univ : Set (Space 1)) ∧
    snd q = snocPt (fun _ : Fin 1 => r) ((fst q) 0)}
  rw [hgoal]
  exact h

/-- **The fibre count is uniformly bounded over a vertical interval over a point cell.** -/
theorem exists_bound_of_ivlPointCell {A : Set (Space 3)} (hA : S.Definable 3 A)
    (hfin : ∀ x : Space 2, (preFibR A x).Finite) (r : ℝ) {f g : Space 1 → EReal} :
    ∃ k : ℕ, ∀ x ∈ {p : Space 2 | init p ∈ {y : Space 1 | y 0 = r} ∧
      f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
      (preFibR A x).ncard ≤ k := by
  classical
  set ψ : Space 1 → Space 2 := fun t => snocPt (fun _ : Fin 1 => r) (t 0) with hψ
  have hφ : DMapOn S univ ψ := by
    rw [hψ]
    exact dMapOn_const_snocPt r
  have hA' : S.Definable 2 (baseFiberPreimage univ ψ A) := definable_baseFiberPreimage S hφ hA
  have hfin' : ∀ t : Space 1, (preFibR (baseFiberPreimage univ ψ A) t).Finite :=
    finite_baseFiberPreimage (D := univ) (φ := ψ) (fun x _ => hfin (ψ x))
  obtain ⟨M, hM⟩ := u1_target S (baseFiberPreimage univ ψ A) hA'
    (fun t => by rw [← preFibR_eq_vfib]; exact hfin' t)
  refine ⟨M, fun x hx => ?_⟩
  have hr : init x = (fun _ : Fin 1 => r) := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact hx.1
  have hxe : ψ (fun _ : Fin 1 => lastCoord x) = x := by
    rw [hψ]
    show snocPt (fun _ : Fin 1 => r) (lastCoord x) = x
    rw [← hr, snocPt_init_last]
  have h1 : (preFibR (baseFiberPreimage univ ψ A) (fun _ : Fin 1 => lastCoord x)).ncard
      = (preFibR A (ψ (fun _ : Fin 1 => lastCoord x))).ncard :=
    ncard_baseFiberPreimage (D := univ) (φ := ψ) (mem_univ _)
  have hkey : (preFibR A x).ncard
      = (preFibR (baseFiberPreimage univ ψ A) (fun _ : Fin 1 => lastCoord x)).ncard := by
    rw [h1, hxe]
  rw [hkey, preFibR_eq_vfib]
  exact hM _

/-! ## 8. Every cell of index `≤ 1` in `Space 2` carries a bound -/

/-- **The fibre count is uniformly bounded on every cell of `Space 2` of index at most one.**

`graph` cells over a cell of `Space 1` are handled by the curve pullback of §7; an `ivl` cell of
index `≤ 1` necessarily sits over a *point* cell, so it is a vertical interval over a point (a
`DMapOn` chart of the vertical line, again by §7).  No parametrization of a two-dimensional cell
is used anywhere. -/
theorem exists_bound_of_isCell_index_le_one {A : Set (Space 3)} (hA : S.Definable 3 A)
    (hfin : ∀ x : Space 2, (preFibR A x).Finite) :
    ∀ {C : Set (Space 2)} {d : ℕ}, IsCell S 2 C d → d ≤ 1 →
      ∃ k : ℕ, ∀ x ∈ C, (preFibR A x).ncard ≤ k
  | _, _, .graph hX hf hG, _ => exists_bound_of_graphCell hG hA hfin
  | _, _, .ivl hX hf hg hfd hgd hfg, hd => by
      cases hX with
      | point r => exact exists_bound_of_ivlPointCell hA hfin r
      | interval a b hab => exact absurd hd (by omega)
      | graph hX' _ _ => exact (isCell_zero_false hX').elim
      | ivl hX' _ _ _ _ _ => exact (isCell_zero_false hX').elim

/-! ## 9. `UF₂` from a dense good locus and a cell partition adapted to it -/

/-- **Uniform finiteness over the two-dimensional base.**

If `D ⊆ Space 2` is dense and the fibre count of `A` is locally constant at every point of `D`,
and some cell partition of `Space 2` is adapted to `D`, then the fibre count is uniformly bounded.
*No chart, no definable parametrization of any cell and no `2`-dimensional parametrization is
used*: cells inside `D` have constant count, cells off `D` are curves or points (density plus
`IsCell.index_le_one_of_disjoint_dense`) and the bound on them is §8. -/
theorem countBound_of_goodLocus {A : Set (Space 3)}
    (hA : S.Definable 3 A) (hfin : ∀ x : Space 2, (preFibR A x).Finite)
    {D : Set (Space 2)} {Dc : Finset (Set (Space 2))}
    (hdense : Dense D) (hlc : ∀ x ∈ D, LocConstCount2 A x)
    (hpart : IsCellPartitionAdapted S 2 Dc D) :
    ∃ M : ℕ, ∀ x : Space 2, (preFibR A x).ncard ≤ M := by
  classical
  obtain ⟨hcell, -, hcov, hpartD⟩ := hpart
  have hb : ∀ c ∈ Dc, ∃ k : ℕ, ∀ x ∈ c, (preFibR A x).ncard ≤ k := by
    intro c hc
    rcases hpartD c hc with hsub | hdisj
    · obtain ⟨d, hcellc⟩ := hcell c hc
      obtain ⟨x₀, hx₀⟩ := IsCell.nonempty hcellc
      refine ⟨(preFibR A x₀).ncard, fun x hx => ?_⟩
      rw [ncard_eq_of_locConst (IsCell.isPreconnected hcellc)
        (fun z hz => hlc z (hsub hz)) hx hx₀]
    · obtain ⟨d, hcellc⟩ := hcell c hc
      have hdle : d ≤ 1 := IsCell.index_le_one_of_disjoint_dense hdense hdisj hcellc rfl
      exact exists_bound_of_isCell_index_le_one hA hfin hcellc hdle
  exact exists_uniformBound_of_finite_cover Dc hcov hb

/-- The same statement in the `U1`-style shape, as the `m = 2` uniform-finiteness statement. -/
theorem uf_two_of_goodLocus
    (h : ∀ (A : Set (Space 3)), S.Definable 3 A → (∀ x : Space 2, (preFibR A x).Finite) →
      ∃ (D : Set (Space 2)) (Dc : Finset (Set (Space 2))), Dense D ∧
        (∀ x ∈ D, LocConstCount2 A x) ∧ IsCellPartitionAdapted S 2 Dc D)
    (A : Set (Space 3)) (hA : S.Definable 3 A)
    (hfin : ∀ x : Space 2, (preFibR A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 2, (preFibR A x).ncard ≤ M := by
  obtain ⟨D, Dc, hdense, hlc, hpart⟩ := h A hA hfin
  exact countBound_of_goodLocus hA hfin hdense hlc hpart

/-! ## 10. The two named inputs, and `UF₂` from them -/

/-- **Input (i): the good locus is definable, dense, and has locally constant fibre count.**
This is Lê Loi's Claim 1 / the reference's `definableGoodFiberLocus` at `m = 2`; it is the single
definability input of the `m = 2` step.  In the tree the density half is unconditional at `m = 1`
(`Section3/GoodDense.dense_good`) and only its `m = 2` analogue is missing. -/
def GoodLocusDefinable2 (S : OMinStructure) : Prop :=
  ∀ (A : Set (Space 3)), S.Definable 3 A → (∀ x : Space 2, (preFibR A x).Finite) →
    ∃ D : Set (Space 2), S.Definable 2 D ∧ Dense D ∧ ∀ x ∈ D, LocConstCount2 A x

/-- **Input (ii): Theorem 3.6 at `n = 2` for an arbitrary definable set.**  The tree has this only
for sets with finite vertical fibres (`Planar.theorem36_two_of_fibre_bound`,
`UniformFiniteness.theorem36_two_unconditional`); the general case is the tree's named gap
`Theorem36Induction.FibreDecompositionGap` at `n = 1`. -/
def CD2Adapted (S : OMinStructure) : Prop :=
  ∀ D : Set (Space 2), S.Definable 2 D →
    ∃ Dc : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 Dc D

/-- **Uniform finiteness over the two-dimensional base, from the two named inputs.** -/
theorem uf_two_of_inputs (h1 : GoodLocusDefinable2 S) (h2 : CD2Adapted S)
    (A : Set (Space 3)) (hA : S.Definable 3 A)
    (hfin : ∀ x : Space 2, (preFibR A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 2, (preFibR A x).ncard ≤ M := by
  obtain ⟨D, hD, hdense, hlc⟩ := h1 A hA hfin
  obtain ⟨Dc, hpart⟩ := h2 D hD
  exact countBound_of_goodLocus hA hfin hdense hlc hpart

end
end CountingOMinimal

#print axioms CountingOMinimal.dMapOn_graph_snocPt
#print axioms CountingOMinimal.exists_bound_of_graphCell
#print axioms CountingOMinimal.dMapOn_const_snocPt
#print axioms CountingOMinimal.exists_bound_of_ivlPointCell
#print axioms CountingOMinimal.exists_bound_of_isCell_index_le_one
#print axioms CountingOMinimal.countBound_of_goodLocus
#print axioms CountingOMinimal.uf_two_of_goodLocus
#print axioms CountingOMinimal.IsCell.isOpen_of_index_eq
#print axioms CountingOMinimal.IsCell.index_lt_of_interior_eq_empty
#print axioms CountingOMinimal.IsCell.index_le_one_of_disjoint_dense
#print axioms CountingOMinimal.ncard_eq_of_locConst
#print axioms CountingOMinimal.uf_zero
#print axioms CountingOMinimal.uf_two_of_inputs
#print axioms CountingOMinimal.locConstCount2_of_fan
