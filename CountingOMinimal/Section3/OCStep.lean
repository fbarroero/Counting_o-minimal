/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The open-subset-continuity step `OC_m → CD_{m+1} → OC_{m+1}`, chart-free

Member of swarm `smxdajm59`.  Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code
was written for this repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.Capstone
import CountingOMinimal.Section3.LevelZero
import CountingOMinimal.Section3.CellDecomp3
import CountingOMinimal.Section3.CellProd
import CountingOMinimal.Section3.CellsDefinable
import CountingOMinimal.Section3.ChartFree
import CountingOMinimal.Section3.Corollary313
import CountingOMinimal.Section3.Lemma315
import CountingOMinimal.Section3.OpenContinuity
import CountingOMinimal.Section3.VerticalEndpoints

open Set Function Filter Topology

namespace CountingOMinimal

noncomputable section

variable {S : OMinStructure} {m : ℕ}

/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Ingredients of the `m -> m+1` step of `OpenSubsetContinuity`, in our vocabulary

Swarm `smxd8mulu`, member `m1`, direction `d4`.

The reference proves `OpenSubsetContinuity (m+1)` from `OpenSubsetContinuity m` and the cell
decomposition at `m+1` (`LeanOMIN/Chapter2/OpenBoxContinuity.lean`,
`OMinStructure.openSubsetContinuity_step_of_verticalEndpoints`).  Its ingredients are

1. `HasVerticalEndpoints m` — **already unconditional in the tree**:
   `Section3/VerticalEndpoints.lean`, `hasVerticalEndpoints (S) (m) : HasVerticalEndpointsOC S m`;
2. `OMinStructure.exists_openBall_lowerBound` (`UniformRadius.lean`) — OC is applied to the
   definable endpoint function to get a uniform lower bound for it on a ball: proved here as
   `exists_ball_lowerBound`;
3. `continuousOn_of_continuous_monotone_slices` (`MonotoneSliceContinuity.lean`) — a topological
   lemma, no o-minimality: continuity of all horizontal slices plus continuity and monotonicity of
   each vertical slice gives joint continuity on the box.  Proved here (`monotone slices`)
   and in the `slab`/`snocPt` vocabulary (`continuousOn_slab_of_monotone_slices`);
4. `OMinStructure.definableHorizontalContinuityLocus` (`ParametricContinuity.lean`) — the set of
   points at which the horizontal slice is continuous is definable.  **This is the one ingredient
   the tree does not have** (there is no definability-of-a-continuity-locus lemma anywhere in
   `CountingOMinimal/`; the block calculus it would be built on, `Lemma315.lean`'s
   `definable_forallBlock`/`clBody`, is present).  Nothing here claims it; the `m -> m+1` step of
   `OpenSubsetContinuity` is therefore blocked on it, not on the topology.

5. `OpenSubsetContinuity 0` (the other base case next to `OpenSubsetContinuity 1`, which the tree
   has twice: `openSubsetContinuity_one'` and `openSubsetContinuityOC_one_via_refinedCD`): proved
   here as `openSubsetContinuityOC_zero`.

No `sorry`, no `axiom`, no `native_decide`.
-/





/-! ## 1. The base case `m = 0` -/

/-! ## 2. A uniform lower bound for a definable function on a ball (the reference's
`exists_openBall_lowerBound`) -/

/-- **A definable function strictly above `a` on a nonempty open definable set stays uniformly
above some `r > a` on a ball inside the set.**  The reference's
`OMinStructure.exists_openBall_lowerBound`; it consumes exactly one `OpenSubsetContinuity`. -/
theorem exists_ball_lowerBound {m : ℕ} (hpc : OpenSubsetContinuityOC S m)
    {U : Set (Space m)} {f : Space m → ℝ} {a : ℝ}
    (hU : S.Definable m U) (hf : DRealOn S m U f) (hUo : IsOpen U) (hUne : U.Nonempty)
    (hlt : ∀ x ∈ U, a < f x) :
    ∃ (x : Space m) (δ r : ℝ), x ∈ U ∧ 0 < δ ∧ a < r ∧ Metric.ball x δ ⊆ U ∧
      ∀ y ∈ Metric.ball x δ, r < f y := by
  -- one application of open-subset continuity: `f` is continuous on a nonempty open `V ⊆ U`
  obtain ⟨V, hVU, -, hVo, ⟨x, hxV⟩, hfV⟩ := hpc hU hf hUo hUne
  have hax : a < f x := hlt x (hVU hxV)
  -- halfway between `a` and `f x`, the strict bound survives on a neighbourhood of `x` inside `V`
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ V ∧ (a + f x) / 2 < f y :=
    (show ∀ᶠ y in 𝓝 x, y ∈ V from hVo.mem_nhds hxV).and
      ((hfV.continuousAt (hVo.mem_nhds hxV)).eventually (lt_mem_nhds (by linarith)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  exact ⟨x, δ, (a + f x) / 2, hVU hxV, hδ, by linarith, fun y hy => hVU (hball y hy).1,
    fun y hy => (hball y hy).2⟩

/-! ## 3. Monotone slices give joint continuity (the reference's
`continuousOn_of_continuous_monotone_slices`) -/

/-- **Continuous horizontal slices plus continuous monotone vertical slices give joint
continuity on the box.**  Pure topology, no o-minimality: this is the reference's
`continuousOn_of_continuous_monotone_slices` (`LeanOMIN/Chapter2/MonotoneSliceContinuity.lean`),
transcribed. -/
theorem continuousOn_of_continuous_monotone_slices
    {X : Type*} [TopologicalSpace X] {U : Set X} {a b : ℝ} {f : X × ℝ → ℝ}
    (hHorizontal : ∀ t ∈ Ioo a b, ContinuousOn (fun x => f (x, t)) U)
    (hVertical : ∀ x ∈ U, ContinuousOn (fun t => f (x, t)) (Ioo a b))
    (hOrder : ∀ x ∈ U, MonotoneOn (fun t => f (x, t)) (Ioo a b) ∨
      AntitoneOn (fun t => f (x, t)) (Ioo a b)) :
    ContinuousOn f (U ×ˢ Ioo a b) := by
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ha, hb⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  -- two heights `t₁ < t₀ < t₂` in `(a, b)` at which the vertical slice through `x₀` is
  -- `ε/2`-close to its value at `t₀`
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    ((hVertical x₀ hx₀).continuousAt (Ioo_mem_nhds ha hb)) (ε / 2) (half_pos hε)
  set t₁ := max (t₀ - δ / 2) ((a + t₀) / 2)
  set t₂ := min (t₀ + δ / 2) ((t₀ + b) / 2)
  have h₁a : a < t₁ := lt_max_of_lt_right (by linarith)
  have h₁t : t₁ < t₀ := max_lt (by linarith) (by linarith)
  have h₁δ : t₀ - δ / 2 ≤ t₁ := le_max_left _ _
  have h₂b : t₂ < b := min_lt_of_right_lt (by linarith)
  have h₂t : t₀ < t₂ := lt_min (by linarith) (by linarith)
  have h₂δ : t₂ ≤ t₀ + δ / 2 := min_le_left _ _
  have ht₁ : t₁ ∈ Ioo a b := ⟨h₁a, h₁t.trans hb⟩
  have ht₂ : t₂ ∈ Ioo a b := ⟨ha.trans h₂t, h₂b⟩
  have hv₁ : dist (f (x₀, t₁)) (f (x₀, t₀)) < ε / 2 :=
    hclose (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hv₂ : dist (f (x₀, t₂)) (f (x₀, t₀)) < ε / 2 :=
    hclose (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  -- the horizontal slices at `t₁` and `t₂` stay `ε/2`-close near `x₀`
  have hh₁ := Metric.tendsto_nhds.mp (hHorizontal t₁ ht₁ x₀ hx₀) (ε / 2) (half_pos hε)
  have hh₂ := Metric.tendsto_nhds.mp (hHorizontal t₂ ht₂ x₀ hx₀) (ε / 2) (half_pos hε)
  rw [nhdsWithin_prod_eq]
  have hwin : ∀ᶠ t in 𝓝[Ioo a b] t₀, t ∈ Ioo t₁ t₂ :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h₁t h₂t)
  filter_upwards [((hh₁.and hh₂).and eventually_mem_nhdsWithin).prod_mk
    (hwin.and eventually_mem_nhdsWithin)]
  rintro ⟨x, t⟩ ⟨⟨⟨hx₁, hx₂⟩, hxU⟩, ⟨htl, htr⟩, ht⟩
  simp only at hx₁ hx₂ htl htr ht hxU
  rw [Real.dist_eq] at hx₁ hx₂ hv₁ hv₂ ⊢
  rw [abs_lt] at hx₁ hx₂ hv₁ hv₂ ⊢
  -- the vertical slice through `x` is monotone, so `f (x, t)` lies between its values at `t₁`, `t₂`
  rcases hOrder x hxU with hmono | hanti
  · have hlo : f (x, t₁) ≤ f (x, t) := hmono ht₁ ht htl.le
    have hhi : f (x, t) ≤ f (x, t₂) := hmono ht ht₂ htr.le
    constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2, hv₁.1, hv₁.2, hv₂.1, hv₂.2]
  · have hhi : f (x, t) ≤ f (x, t₁) := hanti ht₁ ht htl.le
    have hlo : f (x, t₂) ≤ f (x, t) := hanti ht ht₂ htr.le
    constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2, hv₁.1, hv₁.2, hv₂.1, hv₂.2]

/-- The `slab`/`snocPt` form of `continuousOn_of_continuous_monotone_slices`: the same statement
for a function on `Space (m+1)`, whose box is `slab U (Ioo a b)`. -/
theorem continuousOn_slab_of_monotone_slices {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space (m + 1) → ℝ}
    (hHorizontal : ∀ t ∈ Ioo a b, ContinuousOn (fun y : Space m => f (snocPt y t)) U)
    (hVertical : ∀ x ∈ U, ContinuousOn (fun t : ℝ => f (snocPt x t)) (Ioo a b))
    (hOrder : ∀ x ∈ U, MonotoneOn (fun t : ℝ => f (snocPt x t)) (Ioo a b) ∨
      AntitoneOn (fun t : ℝ => f (snocPt x t)) (Ioo a b)) :
    ContinuousOn f (slab U (Ioo a b)) := by
  have hg : ContinuousOn (fun q : Space m × ℝ => f (snocPt q.1 q.2)) (U ×ˢ Ioo a b) :=
    continuousOn_of_continuous_monotone_slices (X := Space m) (U := U) (a := a) (b := b)
      (f := fun q : Space m × ℝ => f (snocPt q.1 q.2))
      (fun t ht => hHorizontal t ht) (fun x hx => hVertical x hx) (fun x hx => hOrder x hx)
  have hinit : Continuous (init : Space (m + 1) -> Space m) :=
    continuous_pi fun i => continuous_apply (Fin.castSucc i)
  have hlast : Continuous (lastCoord : Space (m + 1) -> Real) :=
    continuous_apply (Fin.last m)
  have hcomp : ContinuousOn (fun p : Space (m + 1) => (init p, lastCoord p)) (slab U (Ioo a b)) :=
    (hinit.prodMk hlast).continuousOn
  have hmaps : MapsTo (fun p : Space (m + 1) => (init p, lastCoord p)) (slab U (Ioo a b))
      (U ×ˢ Ioo a b) := fun p hp => hp
  have := hg.comp hcomp hmaps
  refine this.congr fun p _ => ?_
  show f p = f (snocPt (init p) (lastCoord p))
  rw [snocPt_init_lastCoord]

/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Slice definability: `y ↦ f (y, t)` for a definable `f` on a definable set

Swarm `smxd8mulu`, member `m1`, direction `d4`.

The reference's `m -> m+1` step of `OpenSubsetContinuity`
(`LeanOMIN/Chapter2/OpenBoxContinuity.lean`) applies `OpenSubsetContinuity m` to the horizontal
slice `y ↦ f (y, t)` of a definable `f` on `U × (a,b)`, at a parameter `t` that is the last
coordinate of the point under consideration.  That slice is definable, and the reference obtains
it from its `DefinableMap`-composition calculus; in our interface it is a case of
`Section3/CellsDefinable.lean`'s `definable_substitution`, with the constant-coordinate embedding
`y ↦ snocPt y t` as the substitution.

No `sorry`, no `axiom`, no `native_decide`.
-/





/-- The index map of the pair `(p (castAdd i), p (natAdd (castSucc i)))`. -/
def sliceIdxL (m : ℕ) (i : Fin m) : Fin 2 → Fin (m + (m + 1)) :=
  fun j => if j = 0 then Fin.castAdd (m + 1) i else Fin.natAdd m (Fin.castSucc i)

/-- **The graph of `y ↦ snocPt y t` is definable**: the coordinate equalities
`p (castAdd i) = p (natAdd (castSucc i))` together with the point `p (natAdd (last)) = t`. -/
theorem definable_graph_snocPt_const (t : ℝ) :
    S.Definable (m + (m + 1)) (graphOf (fun y : Space m => snocPt y t)) := by
  classical
  have hpair : ∀ i : Fin m, S.Definable (m + (m + 1))
      {p : Space (m + (m + 1)) | p (Fin.castAdd (m + 1) i) = p (Fin.natAdd m (Fin.castSucc i))} := by
    intro i
    have h := definable_coordMap_preimage S (sliceIdxL m i) (S.definable_eq 2 0 1)
    have hset : {p : Space (m + (m + 1)) |
        coordMap (sliceIdxL m i) p ∈ {z : Space 2 | z 0 = z 1}}
        = {p : Space (m + (m + 1)) |
          p (Fin.castAdd (m + 1) i) = p (Fin.natAdd m (Fin.castSucc i))} := by
      ext p
      simp [coordMap, sliceIdxL]
    rwa [hset] at h
  have hlast : S.Definable (m + (m + 1))
      {p : Space (m + (m + 1)) | p (Fin.natAdd m (Fin.last m)) = t} := by
    have h := definable_coordMap_preimage S (fun _ : Fin 1 => Fin.natAdd m (Fin.last m))
      (S.definable_point t)
    have hset : {p : Space (m + (m + 1)) |
        coordMap (fun _ : Fin 1 => Fin.natAdd m (Fin.last m)) p ∈ {z : Space 1 | z 0 = t}}
        = {p : Space (m + (m + 1)) | p (Fin.natAdd m (Fin.last m)) = t} := by
      ext p
      simp [coordMap]
    rwa [hset] at h
  have hinter : S.Definable (m + (m + 1))
      ((⋂ i ∈ (Finset.univ : Finset (Fin m)),
          {p : Space (m + (m + 1)) |
            p (Fin.castAdd (m + 1) i) = p (Fin.natAdd m (Fin.castSucc i))})
        ∩ {p : Space (m + (m + 1)) | p (Fin.natAdd m (Fin.last m)) = t}) :=
    lemma_3_1_i_proof S
      (definable_biInter S (Finset.univ : Finset (Fin m))
        (fun i => {p : Space (m + (m + 1)) |
          p (Fin.castAdd (m + 1) i) = p (Fin.natAdd m (Fin.castSucc i))})
        (fun i _ => hpair i)) hlast
  have hset : graphOf (fun y : Space m => snocPt y t)
      = (⋂ i ∈ (Finset.univ : Finset (Fin m)),
          {p : Space (m + (m + 1)) |
            p (Fin.castAdd (m + 1) i) = p (Fin.natAdd m (Fin.castSucc i))})
        ∩ {p : Space (m + (m + 1)) | p (Fin.natAdd m (Fin.last m)) = t} := by
    ext p
    simp only [graphOf, mem_ofPred_eq, mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
      true_implies]
    constructor
    · intro hp
      refine ⟨fun i => ?_, ?_⟩
      · have h := congrFun hp (Fin.castSucc i)
        show p (Fin.castAdd (m + 1) i) = p (Fin.natAdd m (Fin.castSucc i))
        simpa [snocPt, fst, snd] using h
      · have h := congrFun hp (Fin.last m)
        show p (Fin.natAdd m (Fin.last m)) = t
        simpa [snocPt, fst, snd] using h.symm
    · rintro ⟨h1, h2⟩
      funext j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | hlast'
      · have hev : snocPt (fst p) t (Fin.castSucc i) = fst p i :=
          snocPt_apply_castAdd (fst p) t i
        rw [hev]
        have h := h1 i
        simpa [fst, snd] using h
      · subst hlast'
        rw [show snocPt (fst p) t (Fin.last m) = t from lastCoord_snocPt (fst p) t]
        have h := h2
        simpa [snd] using h.symm
  rw [← hset] at hinter
  exact hinter

/-- **Slice definability.**  A function definable on `A ⊆ Space (m+1)` slices to a function
definable on the section `{y | snocPt y t ∈ A}`, for every height `t`. -/
theorem dRealOn_slice {A : Set (Space (m + 1))} {f : Space (m + 1) → ℝ}
    (hf : DRealOn S (m + 1) A f) (t : ℝ) :
    DRealOn S m {y : Space m | snocPt y t ∈ A} (fun y => f (snocPt y t)) := by
  have hG : S.Definable ((m + 1) + 1)
      {p : Space ((m + 1) + 1) | init p ∈ A ∧ f (init p) = lastCoord p} := hf
  have hsub := definable_substitution (S := S) (d := m) (n := m + 1) (G :=
    {p : Space ((m + 1) + 1) | init p ∈ A ∧ f (init p) = lastCoord p})
    (φ := fun y : Space m => snocPt y t) hG (definable_graph_snocPt_const (S := S) t)
  have hset : {q : Space (m + 1) |
      snocPt ((fun y : Space m => snocPt y t) (fst q)) (lastCoord q) ∈
        {p : Space ((m + 1) + 1) | init p ∈ A ∧ f (init p) = lastCoord p}}
      = {q : Space (m + 1) | init q ∈ {y : Space m | snocPt y t ∈ A}
          ∧ f (snocPt (init q) t) = lastCoord q} := by
    ext q
    have h3 : fst q = init q := rfl
    have h1 : init (snocPt (snocPt (init q) t) (lastCoord q)) = snocPt (init q) t :=
      init_snocPt (snocPt (init q) t) (lastCoord q)
    have h2 : lastCoord (snocPt (snocPt (init q) t) (lastCoord q)) = lastCoord q :=
      lastCoord_snocPt (snocPt (init q) t) (lastCoord q)
    simp only [mem_ofPred_eq, h3, h1, h2]
  rwa [hset] at hsub

/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The `Space (m+1)` box plumbing for the OC `m → m+1` step

Swarm `smxd8mulu`, member `m1`, direction `d4`.

`LeanOMIN/Chapter2/OpenBoxContinuity.lean` starts by replacing its open set by a box
`Metric.ball x r ×ˢ Ioo a b`, and later puts such a box inside a full-dimensional cell.  In our
`slab` vocabulary the box is `slab (Metric.ball x r) (Ioo c d)`, and the facts needed are

* `isOpen_slab`,
* `exists_slab_subset_of_isOpen`: an open `W ∋ p` contains `slab (ball (init p) r) (Ioo (t-r) (t+r))`,
* `definable_ball`: `Metric.ball x r` is definable.

None of them is in `Section3` (swarm member m2's direction d9 owns the general box toolkit; these
are the `m+1`-specific instances, with the proof that the two halves of a `Space (m+1)`-ball are a
base ball and a height interval under the sup metric).

No `sorry`, no `axiom`, no `native_decide`.
-/





/-! ## 1. Continuity of `p ↦ (init p, lastCoord p)` -/

theorem continuous_init_lastCoord :
    Continuous (fun p : Space (m + 1) => (init p, lastCoord p)) := by
  have hinit : Continuous (init : Space (m + 1) → Space m) :=
    continuous_pi fun i => continuous_apply (Fin.castSucc i)
  have hlast : Continuous (lastCoord : Space (m + 1) → ℝ) :=
    continuous_apply (Fin.last m)
  exact hinit.prodMk hlast

/-- `slab U J` is open when `U` and `J` are. -/
theorem isOpen_slab {U : Set (Space m)} {J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J) :
    IsOpen (slab U J) := by
  have h : slab U J = (fun p : Space (m + 1) => (init p, lastCoord p)) ⁻¹' (U ×ˢ J) := by
    ext p
    exact Iff.rfl
  rw [h]
  exact (hU.prod hJ).preimage continuous_init_lastCoord

/-! ## 2. An open set contains a slab -/

/-- **An open set containing `p` contains a slab** `ball (init p) r × Ioo (t-r) (t+r)`. -/
theorem exists_slab_subset_of_isOpen {W : Set (Space (m + 1))} (hW : IsOpen W) {p : Space (m + 1)}
    (hp : p ∈ W) :
    ∃ r : ℝ, 0 < r ∧ slab (Metric.ball (init p) r)
      (Ioo (lastCoord p - r) (lastCoord p + r)) ⊆ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW p hp
  refine ⟨ε, hε, fun q hq => hball ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_pi_lt_iff hε]
  intro i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | hlast
  · have hle : dist ((init p) j) ((init q) j) ≤ dist (init p) (init q) :=
      dist_le_pi_dist (init p) (init q) j
    have hlt : dist (init q) (init p) < ε := hq.1
    rw [dist_comm (init p) (init q)] at hle
    exact lt_of_le_of_lt hle hlt
  · subst hlast
    have h1 : q (Fin.last m) = lastCoord q := rfl
    have h2 : p (Fin.last m) = lastCoord p := rfl
    rw [h1, h2, Real.dist_eq, abs_sub_comm]
    exact abs_lt.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩

/-! ## 3. Base balls are definable -/

/-- **A base ball is definable**: `dist y x < r` is the finite conjunction
`(y i - x i)^2 < r^2`. -/
theorem definable_ball (x : Space m) {r : ℝ} (hr : 0 < r) :
    S.Definable m (Metric.ball x r) := by
  classical
  have hset : Metric.ball x r = {y : Space m | ∀ i : Fin m, (y i - x i) ^ 2 < r ^ 2} := by
    ext y
    rw [Metric.mem_ball, dist_comm, dist_pi_lt_iff hr]
    refine forall_congr' fun i => ?_
    rw [Real.dist_eq, abs_sq_lt_sq hr]
    constructor <;> intro h <;> simpa [sub_sq_comm] using h
  rw [hset]
  have hb : S.Definable m {y : Space m | ∀ i : Fin m, (y i - x i) ^ 2 < r ^ 2} := by
    have hEq : {y : Space m | ∀ i : Fin m, (y i - x i) ^ 2 < r ^ 2}
        = ⋂ i ∈ (Finset.univ : Finset (Fin m)),
            {y : Space m | (y i - x i) ^ 2 < r ^ 2} := by
      ext y
      simp
    rw [hEq]
    refine definable_biInter S _ _ (fun i _ => ?_)
    -- `(y i - x i)^2 < r^2` is semialgebraic in `y`
    have hc : S.Definable m {y : Space m | (y i - x i) ^ 2 < r ^ 2} := by
      have h := S.semialgebraic m (IsSemialgebraic.lt (n := m)
        ((MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2 -
          MvPolynomial.C (r ^ 2) : MvPolynomial (Fin m) ℝ))
      have hset2 : {y : Space m | MvPolynomial.eval y
          ((MvPolynomial.X i - MvPolynomial.C (x i)) ^ 2 - MvPolynomial.C (r ^ 2)) < 0}
          = {y : Space m | (y i - x i) ^ 2 < r ^ 2} := by
        ext y
        simp
      rwa [hset2] at h
    exact hc
  exact hb

/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Definability of the horizontal continuity locus

Swarm `smxd8mulu`, member `m1`, direction `d4`.

The reference proves `OMinStructure.definableHorizontalContinuityLocus`
(`LeanOMIN/Chapter2/ParametricContinuity.lean`): for a definable `f` on a definable
`A ⊆ R^m × R`, the set of points `p ∈ A` at which the horizontal slice `y ↦ f (y, p.2)` is
continuous at `p.1` within the section is definable.  This is the one ingredient of the
reference's `m -> m+1` step of `OpenSubsetContinuity` that the tree does not have (see
`OCStep.lean`).

The idea is the reference's: continuity at `p` is the finite quantifier prefix

  `∀ e > 0, ∃ d > 0, ∀ y,  (y, t) ∈ A -> dist y x < d -> |f (y, t) - f (x, t)| < e`,

which, negated once, is `∃ e > 0, ∀ d > 0, ∃ y, …`; each quantifier is over the *last* block of
a nesting of `Space`s, so it is removed by `definable_projLast` (existential) or
`definable_forallBlock` (universal), and the matrix is semialgebraic or a coordinate preimage.
The only subtlety is the function symbol: the graph relation is used instead, with the two values
`f (y,t)`, `f (x,t)` carried as two extra coordinates of the matrix.

No `sorry`, no `axiom`, no `native_decide`.
-/





/-! ## 1. The metric form of a small sup-norm ball -/

/-- On `Space m` (the sup metric) a ball is described by the coordinate inequalities
`(y i - x i)^2 < δ^2`. -/
theorem dist_lt_iff_sq {y x : Space m} {δ : ℝ} (hδ : 0 < δ) :
    dist y x < δ ↔ ∀ i : Fin m, (y i - x i) ^ 2 < δ ^ 2 := by
  rw [dist_pi_lt_iff hδ]
  refine forall_congr' fun i => ?_
  rw [Real.dist_eq]
  exact ⟨fun h => (abs_sq_lt_sq hδ).1 h, fun h => (abs_sq_lt_sq hδ).2 h⟩

/-- `ContinuousWithinAt` for a real-valued function, with the radius and the ball written in
coordinates. -/
theorem continuousWithinAt_iff_coord {f : Space m → ℝ} {s : Set (Space m)} {x : Space m} :
    ContinuousWithinAt f s x ↔ ∀ e : Space 1, 0 < e 0 → ∃ d : Space 1, 0 < d 0 ∧
      ∀ y : Space m, y ∈ s → (∀ i : Fin m, (y i - x i) ^ 2 < (d 0) ^ 2) →
        |f y - f x| < e 0 := by
  rw [Metric.continuousWithinAt_iff]
  constructor
  · intro h e he
    obtain ⟨d, hd, h⟩ := h (e 0) he
    exact ⟨fun _ => d, hd, fun y hy hdist => by
      have := h hy ((dist_lt_iff_sq hd).2 hdist)
      rwa [Real.dist_eq] at this⟩
  · intro h ε hε
    obtain ⟨d, hd, h⟩ := h (fun _ => ε) hε
    exact ⟨d 0, hd, fun y hy hdist => by
      have := h y hy ((dist_lt_iff_sq hd).1 hdist)
      rwa [Real.dist_eq]⟩

/-! ## 2. The ambient space of the matrix and its coordinate maps -/

/-- The ambient space of the matrix: `(((p, e), d), y, w)` with `p` the base point, `e` the
radius, `d` the small radius, `y` the probe base point and `w = (v₁, v₂)` the two candidate
values of `G` at the probe and at `p`. -/
abbrev ContSp (m : ℕ) : Type := Space ((((m + 1) + 1) + 1) + m + 2)

/-- The `p`-block. -/
def hIdxP (m : ℕ) (i : Fin (m + 1)) : Fin ((((m + 1) + 1) + 1) + m + 2) :=
  Fin.castAdd 2 (Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1 i)))

/-- The `e`-coordinate. -/
def hIdxE (m : ℕ) : Fin ((((m + 1) + 1) + 1) + m + 2) :=
  Fin.castAdd 2 (Fin.castAdd m (Fin.castAdd 1 (Fin.natAdd (m + 1) (0 : Fin 1))))

/-- The `d`-coordinate. -/
def hIdxD (m : ℕ) : Fin ((((m + 1) + 1) + 1) + m + 2) :=
  Fin.castAdd 2 (Fin.castAdd m (Fin.natAdd ((m + 1) + 1) (0 : Fin 1)))

/-- The `y`-block. -/
def hIdxY (m : ℕ) (i : Fin m) : Fin ((((m + 1) + 1) + 1) + m + 2) :=
  Fin.castAdd 2 (Fin.natAdd (((m + 1) + 1) + 1) i)

/-- The two value coordinates `w = (v₁, v₂)`. -/
def hIdxV (m : ℕ) (j : Fin 2) : Fin ((((m + 1) + 1) + 1) + m + 2) :=
  Fin.natAdd ((((m + 1) + 1) + 1) + m) j

@[simp] theorem eval_hIdxP (p : Space (m + 1)) (e d : Space 1) (y : Space m) (w : Space 2)
    (i : Fin (m + 1)) :
    (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxP m i) = p i := by
  simp [hIdxP]

@[simp] theorem eval_hIdxE (p : Space (m + 1)) (e d : Space 1) (y : Space m) (w : Space 2) :
    (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxE m) = e 0 := by
  simp [hIdxE]

@[simp] theorem eval_hIdxD (p : Space (m + 1)) (e d : Space 1) (y : Space m) (w : Space 2) :
    (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxD m) = d 0 := by
  simp [hIdxD]

@[simp] theorem eval_hIdxY (p : Space (m + 1)) (e d : Space 1) (y : Space m) (w : Space 2)
    (i : Fin m) :
    (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxY m i) = y i := by
  simp [hIdxY]

@[simp] theorem eval_hIdxV (p : Space (m + 1)) (e d : Space 1) (y : Space m) (w : Space 2)
    (j : Fin 2) :
    (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxV m j) = w j := by
  simp [hIdxV]

/-! ## 3. The matrix of the formula -/

/-- The probe point `(y, lastCoord p)` as a coordinate map of the ambient space. -/
def hIdxProbe (m : ℕ) : Fin (m + 1) → Fin ((((m + 1) + 1) + 1) + m + 2) :=
  Fin.append (hIdxY m) (fun _ : Fin 1 => hIdxP m (Fin.last m))

/-- The condition on the two value coordinates: `v₁ = G (y,t)`, `v₂ = G p` and
`|v₁ - v₂| < e`. -/
def hValSet (G : Space (m + 1) → ℝ) : Set (ContSp m) :=
  {q | pair (coordMap (hIdxProbe m) q) (coordMap (fun _ : Fin 1 => hIdxV m 0) q) ∈ graphOn G} ∩
    ({q | pair (coordMap (hIdxP m) q) (coordMap (fun _ : Fin 1 => hIdxV m 1) q) ∈ graphOn G} ∩
      {q | (coordMap (fun _ : Fin 1 => hIdxV m 0) q 0
          - coordMap (fun _ : Fin 1 => hIdxV m 1) q 0) ^ 2
        < (coordMap (fun _ : Fin 1 => hIdxE m) q 0) ^ 2})

/-- **The matrix**: `p ∈ A`, the probe `(y, lastCoord p)` lies in `A`, the probe is within `d` of
`p` in the base coordinates, and the value condition of `hValSet` *fails*.  So a point of the
matrix is a probe witnessing that `d` is not a modulus for `e`, for the two candidate values
`w`. -/
def hBody (A : Set (Space (m + 1))) (G : Space (m + 1) → ℝ) : Set (ContSp m) :=
  {q | coordMap (hIdxP m) q ∈ A} ∩
    ({q | coordMap (hIdxProbe m) q ∈ A} ∩
      ({q | ∀ i : Fin m, (coordMap (hIdxY m) q i
            - coordMap (hIdxP m) q (Fin.castSucc i)) ^ 2
          < (coordMap (fun _ : Fin 1 => hIdxD m) q 0) ^ 2} ∩ (hValSet G)ᶜ))

/-- Membership in the matrix, read in the coordinates of the nesting. -/
theorem mem_hBody_iff {A : Set (Space (m + 1))} {G : Space (m + 1) → ℝ}
    {p : Space (m + 1)} {e d : Space 1} {y : Space m} {w : Space 2} :
    (pair (pair (pair (pair p e) d) y) w : ContSp m) ∈ hBody A G ↔
      p ∈ A ∧ snocPt y (lastCoord p) ∈ A
        ∧ (∀ i : Fin m, (y i - p (Fin.castSucc i)) ^ 2 < (d 0) ^ 2)
        ∧ ¬ (pair (snocPt y (lastCoord p)) (fun _ : Fin 1 => w 0) ∈ graphOn G
            ∧ pair p (fun _ : Fin 1 => w 1) ∈ graphOn G ∧ (w 0 - w 1) ^ 2 < (e 0) ^ 2) := by
  have hprobe : coordMap (hIdxProbe m) (pair (pair (pair (pair p e) d) y) w : ContSp m)
      = snocPt y (lastCoord p) := by
    have h1 : coordMap (hIdxY m) (pair (pair (pair (pair p e) d) y) w : ContSp m) = y := by
      funext i
      show (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxY m i) = y i
      exact eval_hIdxY p e d y w i
    have h2 : coordMap (fun _ : Fin 1 => hIdxP m (Fin.last m))
        (pair (pair (pair (pair p e) d) y) w : ContSp m)
        = (fun _ : Fin 1 => lastCoord p) := by
      funext j
      show (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxP m (Fin.last m))
        = lastCoord p
      exact eval_hIdxP p e d y w (Fin.last m)
    rw [hIdxProbe, coordMap_append, h1, h2, pair_eq_snocPt]
  have hP : coordMap (hIdxP m) (pair (pair (pair (pair p e) d) y) w : ContSp m) = p := by
    funext i
    show (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxP m i) = p i
    exact eval_hIdxP p e d y w i
  have hY : coordMap (hIdxY m) (pair (pair (pair (pair p e) d) y) w : ContSp m) = y := by
    funext i
    show (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxY m i) = y i
    exact eval_hIdxY p e d y w i
  have hD : coordMap (fun _ : Fin 1 => hIdxD m)
      (pair (pair (pair (pair p e) d) y) w : ContSp m) = d := by
    funext j
    show (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxD m) = d j
    rw [show j = 0 from Subsingleton.elim j 0]
    exact eval_hIdxD p e d y w
  have hE : coordMap (fun _ : Fin 1 => hIdxE m)
      (pair (pair (pair (pair p e) d) y) w : ContSp m) = e := by
    funext j
    show (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxE m) = e j
    rw [show j = 0 from Subsingleton.elim j 0]
    exact eval_hIdxE p e d y w
  have hV0 : coordMap (fun _ : Fin 1 => hIdxV m 0)
      (pair (pair (pair (pair p e) d) y) w : ContSp m) = (fun _ : Fin 1 => w 0) := by
    funext j
    show (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxV m 0) = w 0
    exact eval_hIdxV p e d y w 0
  have hV1 : coordMap (fun _ : Fin 1 => hIdxV m 1)
      (pair (pair (pair (pair p e) d) y) w : ContSp m) = (fun _ : Fin 1 => w 1) := by
    funext j
    show (pair (pair (pair (pair p e) d) y) w : ContSp m) (hIdxV m 1) = w 1
    exact eval_hIdxV p e d y w 1
  simp only [hBody, hValSet, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
    hprobe, hP, hY, hD, hE, hV0, hV1]

/-- **The value matrix is definable.** -/
theorem definable_hValSet {G : Space (m + 1) → ℝ}
    (hG : S.Definable ((m + 1) + 1) (graphOn G)) :
    S.Definable ((((m + 1) + 1) + 1) + m + 2) (hValSet G) := by
  classical
  have h4 : S.Definable ((((m + 1) + 1) + 1) + m + 2)
      {q : ContSp m | pair (coordMap (hIdxProbe m) q)
        (coordMap (fun _ : Fin 1 => hIdxV m 0) q) ∈ graphOn G} := by
    have h := definable_coordMap_preimage S
      (Fin.append (hIdxProbe m) (fun _ : Fin 1 => hIdxV m 0)) hG
    have hset : {q : ContSp m | coordMap (Fin.append (hIdxProbe m)
          (fun _ : Fin 1 => hIdxV m 0)) q ∈ graphOn G}
        = {q : ContSp m | pair (coordMap (hIdxProbe m) q)
          (coordMap (fun _ : Fin 1 => hIdxV m 0) q) ∈ graphOn G} := by
      ext q
      simp only [mem_ofPred_eq, coordMap_append]
    rwa [hset] at h
  have h5 : S.Definable ((((m + 1) + 1) + 1) + m + 2)
      {q : ContSp m | pair (coordMap (hIdxP m) q)
        (coordMap (fun _ : Fin 1 => hIdxV m 1) q) ∈ graphOn G} := by
    have h := definable_coordMap_preimage S
      (Fin.append (hIdxP m) (fun _ : Fin 1 => hIdxV m 1)) hG
    have hset : {q : ContSp m | coordMap (Fin.append (hIdxP m)
          (fun _ : Fin 1 => hIdxV m 1)) q ∈ graphOn G}
        = {q : ContSp m | pair (coordMap (hIdxP m) q)
          (coordMap (fun _ : Fin 1 => hIdxV m 1) q) ∈ graphOn G} := by
      ext q
      simp only [mem_ofPred_eq, coordMap_append]
    rwa [hset] at h
  have h6 : S.Definable ((((m + 1) + 1) + 1) + m + 2)
      {q : ContSp m | (coordMap (fun _ : Fin 1 => hIdxV m 0) q 0
          - coordMap (fun _ : Fin 1 => hIdxV m 1) q 0) ^ 2
        < (coordMap (fun _ : Fin 1 => hIdxE m) q 0) ^ 2} := by
    refine S.semialgebraic _ ?_
    have hp := IsSemialgebraic.lt (n := ((((m + 1) + 1) + 1) + m + 2))
      ((MvPolynomial.X (hIdxV m 0) - MvPolynomial.X (hIdxV m 1)) ^ 2 -
        MvPolynomial.X (hIdxE m) ^ 2 : MvPolynomial _ ℝ)
    have hset2 : {q : ContSp m |
        MvPolynomial.eval q ((MvPolynomial.X (hIdxV m 0)
            - MvPolynomial.X (hIdxV m 1)) ^ 2 - MvPolynomial.X (hIdxE m) ^ 2) < 0}
        = {q : ContSp m | (coordMap (fun _ : Fin 1 => hIdxV m 0) q 0
            - coordMap (fun _ : Fin 1 => hIdxV m 1) q 0) ^ 2
            < (coordMap (fun _ : Fin 1 => hIdxE m) q 0) ^ 2} := by
      ext q
      simp [coordMap]
    rwa [hset2] at hp
  have h45 := lemma_3_1_i_proof S h4 h5
  have h456 := lemma_3_1_i_proof S h45 h6
  have hset : hValSet G = ({q : ContSp m | pair (coordMap (hIdxProbe m) q)
        (coordMap (fun _ : Fin 1 => hIdxV m 0) q) ∈ graphOn G} ∩
      {q : ContSp m | pair (coordMap (hIdxP m) q)
        (coordMap (fun _ : Fin 1 => hIdxV m 1) q) ∈ graphOn G}) ∩
      {q : ContSp m | (coordMap (fun _ : Fin 1 => hIdxV m 0) q 0
          - coordMap (fun _ : Fin 1 => hIdxV m 1) q 0) ^ 2
        < (coordMap (fun _ : Fin 1 => hIdxE m) q 0) ^ 2} := by
    ext q
    simp only [hValSet, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [hset]
  exact h456

/-- **The matrix is definable.** -/
theorem definable_hBody {A : Set (Space (m + 1))} {G : Space (m + 1) → ℝ}
    (hA : S.Definable (m + 1) A) (hG : S.Definable ((m + 1) + 1) (graphOn G)) :
    S.Definable ((((m + 1) + 1) + 1) + m + 2) (hBody A G) := by
  classical
  have h1 : S.Definable ((((m + 1) + 1) + 1) + m + 2)
      {q : ContSp m | coordMap (hIdxP m) q ∈ A} :=
    definable_coordMap_preimage S (hIdxP m) hA
  have h2 : S.Definable ((((m + 1) + 1) + 1) + m + 2)
      {q : ContSp m | coordMap (hIdxProbe m) q ∈ A} :=
    definable_coordMap_preimage S (hIdxProbe m) hA
  have h3 : S.Definable ((((m + 1) + 1) + 1) + m + 2)
      {q : ContSp m | ∀ i : Fin m, (coordMap (hIdxY m) q i
          - coordMap (hIdxP m) q (Fin.castSucc i)) ^ 2
        < (coordMap (fun _ : Fin 1 => hIdxD m) q 0) ^ 2} := by
    have hset : {q : ContSp m | ∀ i : Fin m, (coordMap (hIdxY m) q i
          - coordMap (hIdxP m) q (Fin.castSucc i)) ^ 2
        < (coordMap (fun _ : Fin 1 => hIdxD m) q 0) ^ 2}
        = ⋂ i ∈ (Finset.univ : Finset (Fin m)),
            {q : ContSp m | (coordMap (hIdxY m) q i
              - coordMap (hIdxP m) q (Fin.castSucc i)) ^ 2
              < (coordMap (fun _ : Fin 1 => hIdxD m) q 0) ^ 2} := by
      ext q
      simp
    rw [hset]
    refine definable_biInter S _ _ (fun i _ => ?_)
    refine S.semialgebraic _ ?_
    have hp := IsSemialgebraic.lt (n := ((((m + 1) + 1) + 1) + m + 2))
      ((MvPolynomial.X (hIdxY m i) - MvPolynomial.X (hIdxP m (Fin.castSucc i))) ^ 2 -
        MvPolynomial.X (hIdxD m) ^ 2 : MvPolynomial _ ℝ)
    have hset2 : {q : ContSp m |
        MvPolynomial.eval q ((MvPolynomial.X (hIdxY m i)
            - MvPolynomial.X (hIdxP m (Fin.castSucc i))) ^ 2 -
          MvPolynomial.X (hIdxD m) ^ 2) < 0}
        = {q : ContSp m | (coordMap (hIdxY m) q i
              - coordMap (hIdxP m) q (Fin.castSucc i)) ^ 2
              < (coordMap (fun _ : Fin 1 => hIdxD m) q 0) ^ 2} := by
      ext q
      simp [coordMap]
    rwa [hset2] at hp
  have hV : S.Definable ((((m + 1) + 1) + 1) + m + 2) ((hValSet G)ᶜ) :=
    S.definable_compl _ (definable_hValSet (S := S) hG)
  have hset : hBody A G = ({q : ContSp m | coordMap (hIdxP m) q ∈ A} ∩
      ({q : ContSp m | coordMap (hIdxProbe m) q ∈ A} ∩
        ({q : ContSp m | ∀ i : Fin m, (coordMap (hIdxY m) q i
            - coordMap (hIdxP m) q (Fin.castSucc i)) ^ 2
          < (coordMap (fun _ : Fin 1 => hIdxD m) q 0) ^ 2} ∩ (hValSet G)ᶜ))) := rfl
  rw [hset]
  exact lemma_3_1_i_proof S h1 (lemma_3_1_i_proof S h2 (lemma_3_1_i_proof S h3 hV))

/-! ## 4. Eliminating the quantifiers: bad set, good radius, failure set -/

/-- `((p,e),d,y)` such that every pair of candidate values `w` satisfies the matrix. -/
def hAllSet (A : Set (Space (m + 1))) (G : Space (m + 1) → ℝ) :
    Set (Space ((((m + 1) + 1) + 1) + m)) :=
  {u | ∀ w : Space 2, pair u w ∈ hBody A G}

theorem definable_hAllSet {A : Set (Space (m + 1))} {G : Space (m + 1) → ℝ}
    (hA : S.Definable (m + 1) A) (hG : S.Definable ((m + 1) + 1) (graphOn G)) :
    S.Definable ((((m + 1) + 1) + 1) + m) (hAllSet A G) :=
  definable_forallBlock S 2 (definable_hBody (S := S) hA hG)

/-- `(p, e, d)` for which some probe witnesses that `d` is not a modulus for `e` at `p`. -/
def hBadSet (A : Set (Space (m + 1))) (G : Space (m + 1) → ℝ) :
    Set (Space (((m + 1) + 1) + 1)) :=
  {u | ∃ y : Space m, pair u y ∈ hAllSet A G}

theorem definable_hBadSet {A : Set (Space (m + 1))} {G : Space (m + 1) → ℝ}
    (hA : S.Definable (m + 1) A) (hG : S.Definable ((m + 1) + 1) (graphOn G)) :
    S.Definable (((m + 1) + 1) + 1) (hBadSet A G) :=
  definable_projLast S m (definable_hAllSet (S := S) hA hG)

/-- `(p, e)` for which `e` is a modulus of continuity at `p`. -/
def hGoodRad (A : Set (Space (m + 1))) (G : Space (m + 1) → ℝ) : Set (Space ((m + 1) + 1)) :=
  {v | ∃ d : Space 1, 0 < d 0 ∧ pair v d ∉ hBadSet A G}

theorem definable_hGoodRad {A : Set (Space (m + 1))} {G : Space (m + 1) → ℝ}
    (hA : S.Definable (m + 1) A) (hG : S.Definable ((m + 1) + 1) (graphOn G)) :
    S.Definable ((m + 1) + 1) (hGoodRad A G) := by
  classical
  have hpos : S.Definable (((m + 1) + 1) + 1)
      {u : Space (((m + 1) + 1) + 1) | 0 < lastCoord u} := by
    have h := definable_lt_coord_const (S := S) 0 (Fin.last ((m + 1) + 1))
    have hset : {q : Space (((m + 1) + 1) + 1) | 0 < q (Fin.last ((m + 1) + 1))}
        = {u : Space (((m + 1) + 1) + 1) | 0 < lastCoord u} := by
      ext u
      simp [lastCoord]
    rwa [hset] at h
  have hnot : S.Definable (((m + 1) + 1) + 1)
      {u : Space (((m + 1) + 1) + 1) | u ∉ hBadSet A G} :=
    S.definable_compl _ (definable_hBadSet (S := S) hA hG)
  have h := lemma_3_1_i_proof S hpos hnot
  have hproj := definable_projLast S 1 h
  have hset2 : {v : Space ((m + 1) + 1) |
      ∃ d : Space 1, pair v d ∈ ({u : Space (((m + 1) + 1) + 1) | 0 < lastCoord u}
        ∩ {u : Space (((m + 1) + 1) + 1) | u ∉ hBadSet A G})} = hGoodRad A G := by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, hGoodRad, lastCoord_pair_one]
  rwa [hset2] at hproj

/-- `p` at which the horizontal slice is *not* continuous: some `e` has no modulus. -/
def hFail (A : Set (Space (m + 1))) (G : Space (m + 1) → ℝ) : Set (Space (m + 1)) :=
  {p | ∃ e : Space 1, 0 < e 0 ∧ pair p e ∉ hGoodRad A G}

theorem definable_hFail {A : Set (Space (m + 1))} {G : Space (m + 1) → ℝ}
    (hA : S.Definable (m + 1) A) (hG : S.Definable ((m + 1) + 1) (graphOn G)) :
    S.Definable (m + 1) (hFail A G) := by
  classical
  have hpos : S.Definable ((m + 1) + 1) {u : Space ((m + 1) + 1) | 0 < lastCoord u} := by
    have h := definable_lt_coord_const (S := S) 0 (Fin.last (m + 1))
    have hset : {q : Space ((m + 1) + 1) | 0 < q (Fin.last (m + 1))}
        = {u : Space ((m + 1) + 1) | 0 < lastCoord u} := by
      ext u
      simp [lastCoord]
    rwa [hset] at h
  have hnot : S.Definable ((m + 1) + 1) {u : Space ((m + 1) + 1) | u ∉ hGoodRad A G} :=
    S.definable_compl _ (definable_hGoodRad (S := S) hA hG)
  have h := lemma_3_1_i_proof S hpos hnot
  have hproj := definable_projLast S 1 h
  have hset2 : {p : Space (m + 1) |
      ∃ e : Space 1, pair p e ∈ ({u : Space ((m + 1) + 1) | 0 < lastCoord u}
        ∩ {u : Space ((m + 1) + 1) | u ∉ hGoodRad A G})} = hFail A G := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, hFail, lastCoord_pair_one]
  rwa [hset2] at hproj

/-! ## 5. The two value coordinates and the graph relation -/

/-- Membership in the graph of `G` at a pair. -/
theorem graphOn_pair_iff {G : Space (m + 1) → ℝ} (q : Space (m + 1)) (v : Space 1) :
    pair q v ∈ graphOn G ↔ v 0 = G q := by
  have h1 : init (pair q v) = q := init_pair_one q v
  have h2 : lastCoord (pair q v) = v 0 := lastCoord_pair_one q v
  rw [graphOn, mem_ofPred_eq, h1, h2]
  exact eq_comm

/-- A pair of candidate values satisfying the value matrix gives the inequality. -/
theorem val_imp {G : Space (m + 1) → ℝ} {q p : Space (m + 1)} {e : Space 1}
    (he : 0 < e 0) {w : Space 2}
    (h1 : pair q (fun _ : Fin 1 => w 0) ∈ graphOn G)
    (h2 : pair p (fun _ : Fin 1 => w 1) ∈ graphOn G)
    (h3 : (w 0 - w 1) ^ 2 < (e 0) ^ 2) : |G q - G p| < e 0 := by
  rw [graphOn_pair_iff] at h1 h2
  rw [abs_sq_lt_sq he, ← h1, ← h2]
  exact h3

/-- From the inequality one gets a pair of candidate values. -/
theorem exists_val_of_lt {G : Space (m + 1) → ℝ} {q p : Space (m + 1)} {e : Space 1}
    (he : 0 < e 0) (h : |G q - G p| < e 0) :
    ∃ w : Space 2, pair q (fun _ : Fin 1 => w 0) ∈ graphOn G
      ∧ pair p (fun _ : Fin 1 => w 1) ∈ graphOn G ∧ (w 0 - w 1) ^ 2 < (e 0) ^ 2 := by
  refine ⟨pair (fun _ : Fin 1 => G q) (fun _ : Fin 1 => G p), ?_, ?_, ?_⟩
  · rw [graphOn_pair_iff]
    simp
  · rw [graphOn_pair_iff]
    simp
  · rw [abs_sq_lt_sq he] at h
    simpa using h

/-! ## 6. The failure set is the complement of the continuity locus -/

/-- For a point `p ∈ A` and radii `e, d > 0`, `(p,e,d)` is not a violation of continuity iff every
probe within `d` satisfies the inequality with `e`. -/
theorem not_mem_hBadSet_iff {A : Set (Space (m + 1))} {G : Space (m + 1) → ℝ}
    {p : Space (m + 1)} (hpA : p ∈ A) {e d : Space 1} (he : 0 < e 0) (hd : 0 < d 0) :
    pair (pair p e) d ∉ hBadSet A G
      ↔ ∀ y : Space m, snocPt y (lastCoord p) ∈ A → dist y (init p) < d 0 →
          |G (snocPt y (lastCoord p)) - G p| < e 0 := by
  have key : ∀ y : Space m,
      (¬ ∀ w : Space 2, (pair (pair (pair (pair p e) d) y) w : ContSp m) ∈ hBody A G)
        ↔ (snocPt y (lastCoord p) ∈ A → dist y (init p) < d 0 →
            |G (snocPt y (lastCoord p)) - G p| < e 0) := by
    intro y
    constructor
    · intro h hq hdist
      by_contra hcon
      refine h fun w => (mem_hBody_iff).2 ⟨hpA, hq, fun i => ?_, fun hV => hcon ?_⟩
      · have h1 := (dist_lt_iff_sq hd).1 hdist i
        simpa [init] using h1
      · exact val_imp he hV.1 hV.2.1 hV.2.2
    · intro h hall
      obtain ⟨-, hq, hD, -⟩ := (mem_hBody_iff).1 (hall (fun _ : Fin 2 => 0))
      have hdist : dist y (init p) < d 0 := (dist_lt_iff_sq hd).2 (fun i => by
        have h1 := hD i
        simpa [init] using h1)
      obtain ⟨w, h1, h2, h3⟩ := exists_val_of_lt he (h hq hdist)
      obtain ⟨-, -, -, hnotV⟩ := (mem_hBody_iff).1 (hall w)
      exact hnotV ⟨h1, h2, h3⟩
  have hset : pair (pair p e) d ∉ hBadSet A G
      ↔ ∀ y : Space m, ¬ ∀ w : Space 2,
          (pair (pair (pair (pair p e) d) y) w : ContSp m) ∈ hBody A G := by
    simp only [hBadSet, hAllSet, mem_ofPred_eq, not_exists]
  rw [hset]
  exact forall_congr' key

/-- **`p` is not a failure point iff the horizontal slice is continuous at `p`.** -/
theorem not_mem_hFail_iff {A : Set (Space (m + 1))} {G : Space (m + 1) → ℝ}
    {p : Space (m + 1)} (hpA : p ∈ A) :
    p ∉ hFail A G ↔ ContinuousWithinAt (fun y : Space m => G (snocPt y (lastCoord p)))
      {y : Space m | snocPt y (lastCoord p) ∈ A} (init p) := by
  rw [continuousWithinAt_iff_coord]
  have hpx : snocPt (init p) (lastCoord p) = p := snocPt_init_lastCoord p
  simp only [hpx]
  have hfail : p ∉ hFail A G ↔ ∀ e : Space 1, 0 < e 0 → ∃ d : Space 1,
      0 < d 0 ∧ pair (pair p e) d ∉ hBadSet A G := by
    simp only [hFail, hGoodRad, mem_ofPred_eq]
    constructor
    · intro h e he
      by_contra hcon
      exact h ⟨e, he, hcon⟩
    · rintro h ⟨e, he, hcon⟩
      exact hcon (h e he)
  rw [hfail]
  constructor
  · rintro h e he
    obtain ⟨d, hd, hbad⟩ := h e he
    exact ⟨d, hd, fun y hy hdist =>
      (not_mem_hBadSet_iff hpA he hd).1 hbad y hy ((dist_lt_iff_sq hd).2 hdist)⟩
  · intro h e he
    obtain ⟨d, hd, hcont⟩ := h e he
    exact ⟨d, hd, (not_mem_hBadSet_iff hpA he hd).2 (fun y hy hdist =>
      hcont y hy ((dist_lt_iff_sq hd).1 hdist))⟩

/-! ## 7. The horizontal continuity locus is definable -/

/-- The horizontal continuity locus: at `p ∈ A` the slice `y ↦ G (y, lastCoord p)` is continuous
at `init p` within the section. -/
def horizCont (A : Set (Space (m + 1))) (G : Space (m + 1) → ℝ) : Set (Space (m + 1)) :=
  {p | p ∈ A ∧ ContinuousWithinAt (fun y : Space m => G (snocPt y (lastCoord p)))
    {y : Space m | snocPt y (lastCoord p) ∈ A} (init p)}

/-- **The horizontal continuity locus of a definable function is definable.**  This is the
reference's `OMinStructure.definableHorizontalContinuityLocus`
(`LeanOMIN/Chapter2/ParametricContinuity.lean`), in our vocabulary: the missing ingredient of the
`m -> m+1` step of `OpenSubsetContinuity` (see `OCStep.lean`). -/
theorem definable_horizCont {A : Set (Space (m + 1))} {G : Space (m + 1) → ℝ}
    (hA : S.Definable (m + 1) A) (hG : S.Definable ((m + 1) + 1) (graphOn G)) :
    S.Definable (m + 1) (horizCont A G) := by
  have hfail := definable_hFail (S := S) hA hG
  have hset : horizCont A G = A ∩ (hFail A G)ᶜ := by
    ext p
    simp only [horizCont, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun hcon => (not_mem_hFail_iff h1).2 h2 hcon⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (not_mem_hFail_iff h1).1 h2⟩
  rw [hset]
  exact lemma_3_1_i_proof S hA (S.definable_compl (m + 1) hfail)

/-! ## 8. The form used by the `m -> m+1` step of `OpenSubsetContinuity`

The OC step (`LeanOMIN/Chapter2/OpenBoxContinuity.lean`) applies the continuity-locus
definability to `A = U × (a,b)` and the set

  `H = {p ∈ A | ContinuousWithinAt (fun y => f (y, p.2)) U p.1}`,

where the section `{y | (y, p.2) ∈ A}` is `U` because `p.2 ∈ (a,b)`.  The two corollaries below
are that statement, first for `f` given on `A` (`DRealOn`), then in the `slab` form. -/

/-- The continuity locus with the `0`-extension of `f`, which is globally definable. -/
theorem definable_horizCont_extendReal {A : Set (Space (m + 1))} {f : Space (m + 1) → ℝ}
    (hA : S.Definable (m + 1) A) (hf : DRealOn S (m + 1) A f) :
    S.Definable (m + 1) (horizCont A (extendReal A f)) :=
  definable_horizCont (S := S) hA (definable_graphOn_extendReal hA hf)

/-- **The continuity locus of the reference's open-box argument**, in `slab` form: the set of
`p ∈ slab U (Ioo a b)` at which the horizontal slice of `f` is continuous on `U` at `init p`. -/
theorem definable_horizCont_slab {U : Set (Space m)} {a b : ℝ} {f : Space (m + 1) → ℝ}
    (hU : S.Definable m U) (hf : DRealOn S (m + 1) (slab U (Ioo a b)) f) :
    S.Definable (m + 1) {p : Space (m + 1) | p ∈ slab U (Ioo a b) ∧
      ContinuousWithinAt (fun y : Space m => f (snocPt y (lastCoord p))) U (init p)} := by
  classical
  have hA : S.Definable (m + 1) (slab U (Ioo a b)) := by
    have hIoo : S.Definable 1 {t : Space 1 | t 0 ∈ Ioo a b} := by
      have h : S.Definable 1 {t : Space 1 | a < t 0 ∧ t 0 < b} :=
        lemma_3_1_i_proof S (definable_lt_coord_const (S := S) a 0)
          (definable_lt_const_coord (S := S) b 0)
      have hset : {t : Space 1 | a < t 0 ∧ t 0 < b} = {t : Space 1 | t 0 ∈ Ioo a b} := by
        ext t
        exact Iff.rfl
      rwa [hset] at h
    exact slab_definable hU hIoo
  have hmain := definable_horizCont_extendReal (S := S) (A := slab U (Ioo a b)) (f := f) hA hf
  have hset : {p : Space (m + 1) | p ∈ slab U (Ioo a b) ∧
      ContinuousWithinAt (fun y : Space m => f (snocPt y (lastCoord p))) U (init p)}
      = {p : Space (m + 1) | p ∈ slab U (Ioo a b) ∧
        ContinuousWithinAt (fun y : Space m => extendReal (slab U (Ioo a b)) f
          (snocPt y (lastCoord p))) {y : Space m | snocPt y (lastCoord p) ∈ slab U (Ioo a b)}
          (init p)} := by
    ext p
    constructor
    · rintro ⟨hpA, hcont⟩
      obtain ⟨hpU, hpt⟩ := mem_slab.1 hpA
      have hsec : {y : Space m | snocPt y (lastCoord p) ∈ slab U (Ioo a b)} = U := by
        ext y
        show snocPt y (lastCoord p) ∈ slab U (Ioo a b) ↔ y ∈ U
        rw [snocPt_mem_slab]
        exact ⟨fun h => h.1, fun h => ⟨h, hpt⟩⟩
      refine ⟨hpA, ?_⟩
      rw [hsec]
      refine hcont.congr (fun y hy => extendReal_of_mem (f := f) (A := slab U (Ioo a b))
        (x := snocPt y (lastCoord p))
        ((snocPt_mem_slab y (lastCoord p)).2 ⟨hy, hpt⟩)) ?_
      rw [snocPt_init_lastCoord]
      exact extendReal_of_mem (f := f) (A := slab U (Ioo a b)) (x := p) hpA
    · rintro ⟨hpA, hcont⟩
      obtain ⟨hpU, hpt⟩ := mem_slab.1 hpA
      have hsec : {y : Space m | snocPt y (lastCoord p) ∈ slab U (Ioo a b)} = U := by
        ext y
        show snocPt y (lastCoord p) ∈ slab U (Ioo a b) ↔ y ∈ U
        rw [snocPt_mem_slab]
        exact ⟨fun h => h.1, fun h => ⟨h, hpt⟩⟩
      rw [hsec] at hcont
      refine ⟨hpA, hcont.congr (fun y hy => (extendReal_of_mem (f := f) (A := slab U (Ioo a b))
        (x := snocPt y (lastCoord p))
        ((snocPt_mem_slab y (lastCoord p)).2 ⟨hy, hpt⟩)).symm) ?_⟩
      rw [snocPt_init_lastCoord]
      exact (extendReal_of_mem (f := f) (A := slab U (Ioo a b)) (x := p) hpA).symm
  rw [hset]
  exact hmain

/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The `m -> m+1` step of Coste's open-subset continuity, chart-free

Swarm `smxdajm59`, member `m4`, direction `d4` (S2).  Everything from `## 1` on is new; the four
sections before `## 2` (`OCStep`-style, `Slice`, `BoxPlumbing`, `HorizContDefinable` material) are
verbatim ports of the previous swarm's `m1/` files, concatenated here so that the file is
self-contained and imports only `CountingOMinimal.*`.

## What is proved

`openSubsetContinuityOC_succ`:
`OpenSubsetContinuityOC S m` + the **single-set** adapted cell decomposition at `m+1`
(`CellDecomposition S (m+1)`) ⟹ `OpenSubsetContinuityOC S (m+1)`.

This is the reference's `OMinStructure.openSubsetContinuity_step_of_verticalEndpoints`, whose
hypothesis is the cell decomposition at `m+1` adapted to the *family* `{slab U (a,b), H}` (`H` the
horizontal-continuity locus).  That family form is not available in this tree (`IsCell` has no
charts, and an intersection of two cells need not be a cell), and it is not needed.  The chart-free
substitute:

* `H` is by construction a subset of the slab (`H ⊆ slab Z (a,c) ⊆ slab U (a,b)` in the proof), so
  a single decomposition adapted to `H` alone already gives a cell `C ⊆ H ⊆ A`;
* locating such a cell costs one *extra* use of the lower-dimensional hypothesis: density of the
  full-dimensional cells gives a cell `C` meeting the nonempty open box `slab V (a,c)` (`V` a piece
  of the base on which one slice is continuous, from `hpc`), and, since a full-dimensional cell is
  open, a second application of `hpc` to the slice at the height of a point of a box inside `C`
  produces a point of `C ∩ H`, forcing `C ⊆ H` by adaptedness;
* a box inside `C` then has every horizontal slice continuous and every vertical slice continuous
  and monotone, so `continuousOn_of_continuous_monotone_slices` gives joint continuity.

Consequences also proved below: the family form as a corollary
(`openSubsetContinuityOC_succ_of_cdFam`), the level-local form from the tree's own hypotheses
(`openSubsetContinuityOC_succ_of_uniformFiniteness`: `RefinedBase S m` and
`HasUniformFiniteness S m` instead of a decomposition), the quantifier block
`openSubsetContinuityOC_succ_all` (the `s2` field of a `Chapter2Steps`-style assembly), and
**`OpenSubsetContinuityOC S 2` unconditionally** (`openSubsetContinuityOC_two`), the first level
beyond the tree's own `m = 1` results.

`not_cellDecomposition_zero` records why the "all levels" statements are phrased at `m+1`: `Space 0`
has no cells at all (`isCell_zero_false`), so `CellDecomposition S 0` — hence
`∀ m, CellDecomposition S m`, `∀ m, RefinedBase S m` — is unsatisfiable.

No `sorry`, no `axiom`, no `native_decide`.
-/





/-! ## 1. `Ioo` is definable in `Space 1` -/

/-- The interval `(a,b)`, as a definable subset of `Space 1`. -/
theorem m4_definable_Ioo1 (a b : ℝ) : S.Definable 1 {t : Space 1 | t 0 ∈ Ioo a b} := by
  have h : S.Definable 1 {t : Space 1 | a < t 0 ∧ t 0 < b} :=
    lemma_3_1_i_proof S (definable_lt_coord_const (S := S) a 0)
      (definable_lt_const_coord (S := S) b 0)
  have hset : {t : Space 1 | a < t 0 ∧ t 0 < b} = {t : Space 1 | t 0 ∈ Ioo a b} := by
    ext t
    exact Iff.rfl
  rwa [hset] at h

/-! ## 2. The step -/

/-- **Coste's Exercise 2.13, the `m -> m+1` step**: open-subset continuity at `m`, plus the
single-set adapted cell decomposition at `m+1`, gives open-subset continuity at `m+1`.

The reference's `OMinStructure.openSubsetContinuity_step_of_verticalEndpoints`, with the
family-adapted decomposition of `{slab, horizontal-continuity-locus}` replaced by the tree's
single-set form (see the module docstring). -/
theorem openSubsetContinuityOC_succ (hpc : OpenSubsetContinuityOC S m)
    (hCD : ∀ A : Set (Space (m + 1)), S.Definable (m + 1) A →
      ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A) :
    OpenSubsetContinuityOC S (m + 1) := by
  intro A f hAdef hf hAopen hAne
  obtain ⟨z, hz⟩ := hAne
  -- a box around `z` inside the open set `A`
  obtain ⟨r, hr, hboxr⟩ := exists_slab_subset_of_isOpen hAopen hz
  set U0 : Set (Space m) := Metric.ball (init z) r with hU0
  set a0 : ℝ := lastCoord z - r with ha0
  set b0 : ℝ := lastCoord z + r with hb0
  have hab : a0 < b0 := by rw [ha0, hb0]; linarith
  have hU0def : S.Definable m U0 := definable_ball (S := S) (init z) hr
  have hU0open : IsOpen U0 := Metric.isOpen_ball
  have hU0ne : U0.Nonempty := ⟨init z, Metric.mem_ball_self hr⟩
  have hBdef : S.Definable (m + 1) (slab U0 (Ioo a0 b0)) :=
    slab_definable (S := S) hU0def (m4_definable_Ioo1 (S := S) a0 b0)
  have hBA : slab U0 (Ioo a0 b0) ⊆ A := fun p hp => hboxr hp
  have hfB : DRealOn S (m + 1) (slab U0 (Ioo a0 b0)) f := hf.restrict hBdef hBA
  -- vertical endpoints of `f` over the box
  obtain ⟨e, hedef, hend⟩ := hasVerticalEndpoints S m hU0def hab hfB
  -- a ball inside `U0` on which the endpoint is uniformly below some `c < b0`
  obtain ⟨y, δ, c, hyU, hδ, hac, hZsub, hc⟩ :=
    exists_ball_lowerBound (S := S) hpc hU0def hedef hU0open hU0ne
      (fun x hx => (hend x hx).1)
  have hZball : Metric.ball y δ ⊆ U0 := hZsub
  have hcb : c < b0 :=
    (hc y (Metric.mem_ball_self hδ)).trans_le
      ((hend y (hZball (Metric.mem_ball_self hδ))).2.1)
  have hZdef : S.Definable m (Metric.ball y δ) := definable_ball (S := S) y hδ
  have hZopen : IsOpen (Metric.ball y δ) := Metric.isOpen_ball
  have hZne : (Metric.ball y δ).Nonempty := ⟨y, Metric.mem_ball_self hδ⟩
  have hZCsub : slab (Metric.ball y δ) (Ioo a0 c) ⊆ slab U0 (Ioo a0 b0) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_slab.1 hp
    exact mem_slab.2 ⟨hZball h1, ⟨h2.1, h2.2.trans hcb⟩⟩
  have hZCdef : S.Definable (m + 1) (slab (Metric.ball y δ) (Ioo a0 c)) :=
    slab_definable (S := S) hZdef (m4_definable_Ioo1 (S := S) a0 c)
  have hfZC : DRealOn S (m + 1) (slab (Metric.ball y δ) (Ioo a0 c)) f :=
    hfB.restrict hZCdef hZCsub
  -- the horizontal-continuity locus
  set H : Set (Space (m + 1)) := {p : Space (m + 1) | p ∈ slab (Metric.ball y δ) (Ioo a0 c) ∧
    ContinuousWithinAt (fun y' : Space m => f (snocPt y' (lastCoord p))) (Metric.ball y δ)
      (init p)} with hH
  have hHdef : S.Definable (m + 1) H := by
    rw [hH]
    exact definable_horizCont_slab (S := S) (U := Metric.ball y δ) (a := a0) (b := c)
      (f := f) hZdef hfZC
  -- the decomposition adapted to `H`
  obtain ⟨D, hcellD, hdisjD, hcovD, hpartD⟩ := hCD H hHdef
  -- a height at which a slice is continuous on a nonempty open piece of the base
  obtain ⟨s0, ha0s0, hs0c⟩ := exists_between hac
  have hslice0 : DRealOn S m (Metric.ball y δ) (fun y' => f (snocPt y' s0)) := by
    have h := dRealOn_slice (S := S) hfZC s0
    have hset : {y' : Space m | snocPt y' s0 ∈ slab (Metric.ball y δ) (Ioo a0 c)}
        = Metric.ball y δ := by
      ext y'
      simp only [mem_ofPred_eq, snocPt_mem_slab]
      exact ⟨fun h => h.1, fun h => ⟨h, ⟨ha0s0, hs0c⟩⟩⟩
    rwa [hset] at h
  obtain ⟨V, hVZ, -, hVopen, hVne, hVcont⟩ := hpc hZdef hslice0 hZopen hZne
  have hOopen : IsOpen (slab V (Ioo a0 c)) := isOpen_slab hVopen isOpen_Ioo
  have hOne : (slab V (Ioo a0 c)).Nonempty := by
    obtain ⟨v, hv⟩ := hVne
    exact ⟨snocPt v s0, (snocPt_mem_slab v s0).2 ⟨hv, ⟨ha0s0, hs0c⟩⟩⟩
  -- a full-dimensional cell meeting the open box over `V`
  obtain ⟨p1, hp1O, C, hCDmem, hp1C, d, hCd, hdn, hCopen⟩ :=
    exists_mem_open_of_fullCellSet (S := S) D hcellD hcovD hOopen hOne
  obtain ⟨hp1V, hp1J⟩ := mem_slab.1 hp1O
  -- a box inside `C` around `p1`, with the base ball kept inside `ball y δ`
  obtain ⟨ρ₀, hρ₀, hboxC⟩ := exists_slab_subset_of_isOpen hCopen hp1C
  obtain ⟨ε, hε, hεZ⟩ := Metric.isOpen_iff.mp hZopen (init p1) (hVZ hp1V)
  set ρ : ℝ := min ρ₀ ε with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hε
  have hρle : ρ ≤ ρ₀ := min_le_left _ _
  have hρe : ρ ≤ ε := min_le_right _ _
  have hρZ : Metric.ball (init p1) ρ ⊆ Metric.ball y δ :=
    (Metric.ball_subset_ball hρe).trans hεZ
  have hs2 : lastCoord p1 ∈ Ioo (lastCoord p1 - ρ) (lastCoord p1 + ρ) :=
    ⟨by linarith, by linarith⟩
  have hboxC' : slab (Metric.ball (init p1) ρ)
      (Ioo (lastCoord p1 - ρ) (lastCoord p1 + ρ)) ⊆ C := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_slab.1 hq
    exact hboxC (mem_slab.2 ⟨Metric.ball_subset_ball hρle h1, ⟨by linarith [h2.1],
      by linarith [h2.2]⟩⟩)
  -- the slice at the height of `p1` is continuous on a nonempty open piece of the small ball
  have hslice2 : DRealOn S m (Metric.ball (init p1) ρ)
      (fun y' => f (snocPt y' (lastCoord p1))) := by
    have h := dRealOn_slice (S := S) hfZC (lastCoord p1)
    have hset : {y' : Space m | snocPt y' (lastCoord p1) ∈ slab (Metric.ball y δ) (Ioo a0 c)}
        = Metric.ball y δ := by
      ext y'
      simp only [mem_ofPred_eq, snocPt_mem_slab]
      exact ⟨fun h => h.1, fun h => ⟨h, hp1J⟩⟩
    rw [hset] at h
    exact h.restrict (definable_ball (S := S) (init p1) hρ) hρZ
  obtain ⟨V2, hV2, -, hV2open, ⟨v1, hv1⟩, hV2cont⟩ :=
    hpc (definable_ball (S := S) (init p1) hρ) hslice2 Metric.isOpen_ball
      ⟨init p1, Metric.mem_ball_self hρ⟩
  have hmemC2 : snocPt v1 (lastCoord p1) ∈ C :=
    hboxC' ((snocPt_mem_slab v1 (lastCoord p1)).2 ⟨hV2 hv1, hs2⟩)
  have hmemH2 : snocPt v1 (lastCoord p1) ∈ H := by
    rw [hH]
    refine ⟨(snocPt_mem_slab v1 (lastCoord p1)).2 ⟨hρZ (hV2 hv1), hp1J⟩, ?_⟩
    have hlast : lastCoord (snocPt v1 (lastCoord p1)) = lastCoord p1 := lastCoord_snocPt _ _
    have hinit : init (snocPt v1 (lastCoord p1)) = v1 := init_snocPt _ _
    rw [hlast, hinit]
    exact ((hV2cont v1 hv1).continuousAt (hV2open.mem_nhds hv1)).continuousWithinAt
  -- the cell is inside `H`
  have hCH : C ⊆ H := by
    rcases hpartD C hCDmem with h | h
    · exact h
    · exact absurd (Set.disjoint_left.mp h hmemC2 hmemH2) (not_false)
  -- a box inside the cell
  obtain ⟨p, hpC⟩ := IsCell.nonempty (S := S) hCd
  obtain ⟨ρ₁, hρ₁, hboxC1⟩ := exists_slab_subset_of_isOpen hCopen hpC
  have hItriv : lastCoord p ∈ Ioo (lastCoord p - ρ₁) (lastCoord p + ρ₁) :=
    ⟨by linarith, by linarith⟩
  have hboxInC : slab (Metric.ball (init p) ρ₁)
      (Ioo (lastCoord p - ρ₁) (lastCoord p + ρ₁)) ⊆ C := hboxC1
  have hRZ : Metric.ball (init p) ρ₁ ⊆ Metric.ball y δ := by
    intro q hq
    have hq' : snocPt q (lastCoord p) ∈ slab (Metric.ball (init p) ρ₁)
        (Ioo (lastCoord p - ρ₁) (lastCoord p + ρ₁)) :=
      (snocPt_mem_slab q (lastCoord p)).2 ⟨hq, hItriv⟩
    have hHq := hCH (hboxInC hq')
    rw [hH] at hHq
    simp only [mem_ofPred_eq] at hHq
    exact ((snocPt_mem_slab q (lastCoord p)).1 hHq.1).1
  have hIac : Ioo (lastCoord p - ρ₁) (lastCoord p + ρ₁) ⊆ Ioo a0 c := by
    intro s hs
    have hs' : snocPt (init p) s ∈ slab (Metric.ball (init p) ρ₁)
        (Ioo (lastCoord p - ρ₁) (lastCoord p + ρ₁)) :=
      (snocPt_mem_slab (init p) s).2 ⟨Metric.mem_ball_self hρ₁, hs⟩
    have hHp := hCH (hboxInC hs')
    rw [hH] at hHp
    simp only [mem_ofPred_eq] at hHp
    exact ((snocPt_mem_slab (init p) s).1 hHp.1).2
  refine ⟨slab (Metric.ball (init p) ρ₁)
    (Ioo (lastCoord p - ρ₁) (lastCoord p + ρ₁)), ?_, ?_, ?_, ?_, ?_⟩
  · -- inside `A`
    intro q hq
    have hqH := hCH (hboxInC hq)
    rw [hH] at hqH
    simp only [mem_ofPred_eq] at hqH
    exact hBA (hZCsub hqH.1)
  · -- definable
    exact slab_definable (S := S) (definable_ball (S := S) (init p) hρ₁)
      (m4_definable_Ioo1 (S := S) _ _)
  · -- open
    exact isOpen_slab Metric.isOpen_ball isOpen_Ioo
  · -- nonempty
    refine ⟨snocPt (init p) (lastCoord p), ?_⟩
    rw [snocPt_init_lastCoord]
    exact mem_slab.2 ⟨Metric.mem_ball_self hρ₁, hItriv⟩
  · -- continuous
    have hvert : ∀ q ∈ Metric.ball (init p) ρ₁,
        ContinuousOn (fun t : ℝ => f (snocPt q t)) (Ioo a0 c) ∧
          (MonotoneOn (fun t : ℝ => f (snocPt q t)) (Ioo a0 c) ∨
            AntitoneOn (fun t : ℝ => f (snocPt q t)) (Ioo a0 c)) :=
      fun q hq => (hend q (hZball (hRZ hq))).2.2 c ⟨hac, hc q (hRZ hq)⟩
    refine continuousOn_slab_of_monotone_slices (m := m) ?_ ?_ ?_
    · intro s hs q hq
      have hqs : snocPt q s ∈ slab (Metric.ball (init p) ρ₁)
          (Ioo (lastCoord p - ρ₁) (lastCoord p + ρ₁)) :=
        (snocPt_mem_slab q s).2 ⟨hq, hs⟩
      have hHq := hCH (hboxInC hqs)
      rw [hH] at hHq
      simp only [mem_ofPred_eq] at hHq
      have hlast : lastCoord (snocPt q s) = s := lastCoord_snocPt q s
      have hinit : init (snocPt q s) = q := init_snocPt q s
      rw [hlast, hinit] at hHq
      exact (hHq.2).mono hRZ
    · intro q hq
      exact ((hvert q hq).1).mono hIac
    · intro q hq
      exact (hvert q hq).2.imp (fun h => h.mono hIac) (fun h => h.mono hIac)


/-! ## 3. Consequences: the tree's own hypotheses instantiate the step -/

/-- **The family-adapted form of the step** (the reference's hypothesis shape): the tree's
`CellDecompositionFam` at `m+1` implies the single-set hypothesis, so the reference's step is a
corollary of `openSubsetContinuityOC_succ`. -/
theorem openSubsetContinuityOC_succ_of_cdFam (hpc : OpenSubsetContinuityOC S m)
    (hcd : CellDecompositionFam S (m + 1)) : OpenSubsetContinuityOC S (m + 1) :=
  openSubsetContinuityOC_succ (S := S) (m := m) hpc (cd_of_cdFam (S := S) (m := m + 1) hcd)

/-- **The step in the tree's own vocabulary**: `CellDecomposition S (m+1)` is *literally* the
hypothesis of `openSubsetContinuityOC_succ` (both unfold to "every definable set has an adapted cell
partition"), so this is the form a `Chapter2Steps`-style assembly consumes. -/
theorem openSubsetContinuityOC_succ_cd (hpc : OpenSubsetContinuityOC S m)
    (hCD : CellDecomposition S (m + 1)) : OpenSubsetContinuityOC S (m + 1) :=
  openSubsetContinuityOC_succ (S := S) (m := m) hpc hCD

/-- **The step as a single quantifier block**, i.e. literally the `s2` field of a
`Chapter2Steps`-style assembly: such an assembly fills the field with
`openSubsetContinuityOC_succ_all S`. -/
theorem openSubsetContinuityOC_succ_all (S : OMinStructure) :
    ∀ m, OpenSubsetContinuityOC S m → CellDecomposition S (m + 1) →
      OpenSubsetContinuityOC S (m + 1) :=
  fun m => openSubsetContinuityOC_succ_cd (S := S) (m := m)

/-- **The step at the tree's own interface**: open-subset continuity at `m`, a refined base at `m`
and uniform finiteness at `m` give open-subset continuity at `m+1`.

This is the form in which the simultaneous induction consumes the step: the cell decomposition at
`m+1` is supplied by the tree's `cellDecomposition_succ_of_uniformFiniteness_all`, so no family
adaptation is needed anywhere. -/
theorem openSubsetContinuityOC_succ_of_uniformFiniteness (hpc : OpenSubsetContinuityOC S m)
    (hbase : RefinedBase S m) (hUF : HasUniformFiniteness S m) :
    OpenSubsetContinuityOC S (m + 1) :=
  openSubsetContinuityOC_succ (S := S) (m := m) hpc
    (fun _ hA => cellDecomposition_succ_of_uniformFiniteness_all (S := S) (m := m) hbase hUF hA)

/-- **Regression at `m = 0`**: the step, the tree's unconditional `OC_0` and the tree's
unconditional `CD_1` reproduce `OC_1`, which the tree also proves unconditionally.  So the
hypothesis of the step is satisfiable at the lowest level. -/
theorem openSubsetContinuityOC_one_via_step (S : OMinStructure) : OpenSubsetContinuityOC S 1 :=
  openSubsetContinuityOC_succ (S := S) (m := 0) (openSubsetContinuityOC_zero S)
    (cd_of_cdFam (S := S) (m := 1) (cellDecompositionFam_one (S := S)))

/-! ## 5. Unconditional low levels

The tree's `RefinedBase S 1` and `HasUniformFiniteness S 1` are unconditional
(`refinedBase_one`, `hasUniformFiniteness_one`), so the tree's step theorem gives the cell
decomposition at `2` unconditionally, and then the step above gives Coste's open-subset continuity
at `2` unconditionally — one level beyond the tree's own `m = 1` results.  Neither
`CellDecomposition S 2` nor `OpenSubsetContinuityOC S 2` occurs anywhere in
`CountingOMinimal/Section3/` before this file. -/

/-- The cell decomposition at `2` (Theorem 3.6 at `n = 2`), unconditionally. -/
theorem m4_cellDecomposition_two : CellDecomposition S 2 :=
  fun _ hA => cellDecomposition_succ_of_uniformFiniteness_all (S := S) (m := 1)
    (refinedBase_one (S := S)) (hasUniformFiniteness_one (S := S)) hA

/-- **`OpenSubsetContinuityOC S 2`, unconditionally**: Coste's Exercise 2.13 at `m = 2`. -/
theorem openSubsetContinuityOC_two : OpenSubsetContinuityOC S 2 :=
  openSubsetContinuityOC_succ_cd (S := S) (m := 1) (openSubsetContinuityOC_one_via_step S)
    (m4_cellDecomposition_two (S := S))

/-- **The next level, from level 2**: `UF_2` and `RefinedBase S 2` (the missing hypotheses of the
tree's Theorem 3.6 at `n = 3`) give `OpenSubsetContinuityOC S 3`. -/
theorem openSubsetContinuityOC_three_of_level_two (hUF : HasUniformFiniteness S 2)
    (hbase : RefinedBase S 2) : OpenSubsetContinuityOC S 3 :=
  openSubsetContinuityOC_succ_of_uniformFiniteness (S := S) (m := 2)
    (openSubsetContinuityOC_two (S := S)) hbase hUF

/-- **`OC` at every positive level from a single-set cell decomposition at every positive level.**
Induction on `m` with `openSubsetContinuityOC_one_via_step` as the base case and the step above.

The hypothesis is stated at the levels `m+1` because `CellDecomposition S 0` is *false*
(`not_cellDecomposition_zero`): no family of cells covers `Space 0`.  Family-adapted decompositions
occur nowhere in this file. -/
theorem openSubsetContinuityOC_pos_of_cellDecomposition
    (hCD : ∀ m, CellDecomposition S (m + 1)) : ∀ m, OpenSubsetContinuityOC S (m + 1) := by
  intro m
  induction m with
  | zero => exact openSubsetContinuityOC_one_via_step S
  | succ k ih => exact openSubsetContinuityOC_succ_cd (S := S) (m := k + 1) ih (hCD (k + 1))

/-- **`OC` at every positive level from `UF` and `RefinedBase` at every positive level.**  The cell
decomposition at `m+1` is supplied by the tree's
`cellDecomposition_succ_of_uniformFiniteness_all`, so this is the shape in which the simultaneous
induction gets every `OpenSubsetContinuityOC` statement out of the two hypotheses it is already
proving.  (Same level shift as above: level `0` admits no cell decomposition.) -/
theorem openSubsetContinuityOC_pos_of_uniformFiniteness
    (hUF : ∀ m, HasUniformFiniteness S (m + 1)) (hRB : ∀ m, RefinedBase S (m + 1)) :
    ∀ m, OpenSubsetContinuityOC S (m + 1) := by
  intro m
  induction m with
  | zero => exact openSubsetContinuityOC_one_via_step S
  | succ k ih =>
    exact openSubsetContinuityOC_succ_of_uniformFiniteness (S := S) (m := k + 1) ih (hRB k) (hUF k)

end

end CountingOMinimal

#print axioms CountingOMinimal.m4_definable_Ioo1
#print axioms CountingOMinimal.openSubsetContinuityOC_succ
#print axioms CountingOMinimal.openSubsetContinuityOC_succ_cd
#print axioms CountingOMinimal.openSubsetContinuityOC_succ_all
#print axioms CountingOMinimal.openSubsetContinuityOC_succ_of_cdFam
#print axioms CountingOMinimal.m4_cellDecomposition_two
#print axioms CountingOMinimal.openSubsetContinuityOC_two
#print axioms CountingOMinimal.openSubsetContinuityOC_three_of_level_two
#print axioms CountingOMinimal.openSubsetContinuityOC_succ_of_uniformFiniteness
#print axioms CountingOMinimal.openSubsetContinuityOC_one_via_step
#print axioms CountingOMinimal.not_cellDecomposition_zero
#print axioms CountingOMinimal.openSubsetContinuityOC_pos_of_cellDecomposition
#print axioms CountingOMinimal.openSubsetContinuityOC_pos_of_uniformFiniteness
