/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Lemma 3.4 of Barroero--Widmer: every o-minimal cell is connected

Barroero--Widmer, *Counting Lattice Points and O-Minimal Structures*, IMRN 2014,
Lemma 3.4 (p. 4942): every cell of an o-minimal structure (Definition 3.3) is connected.

This file proves the general form stated by the paper's interface: the `ivl` constructor
allows arbitrary `ContinuousOn` functions `f < g : Space n → EReal`, not only real-valued
functions or the constant functions `±∞`.  The general case is TRUE (see
`isPreconnected_region` below); the connectivity proof needs no structure theorem about
`f` and `g` beyond

* every vertical fibre `{t : ℝ | f x < ↑t < g x}` is an interval of `ℝ`
  (`isPreconnected_fiber_EReal`), and
* `EReal` carries the order topology, so an interior height of a fibre survives in
  nearby fibres.

The other three constructors are images of connected sets under continuous maps:

* `point`:             the cell is a singleton;
* `interval`:          the cell is the image of the fibre `{t : ℝ | a < ↑t < b}` under
                       `t ↦ (fun _ => t)`;
* `graph`:             the cell is the image of `X` under `x ↦ snocPt x (f x)`;
* `ivl`:               the cell is the image of the region over `X` under `(x,t) ↦ snocPt x t`.

No `sorry`, no axioms beyond Lean's own.
-/
import Mathlib
import CountingOMinimal.Basic

open Set Filter Topology

namespace CountingOMinimal

/-! ## The vertical fibres and the region between two `EReal`-valued functions -/

/-- The vertical fibre of the region between `a` and `b` is an interval of `ℝ`, hence
preconnected.  (It is empty when `b ≤ a`.) -/
theorem isPreconnected_fiber_EReal (a b : EReal) :
    IsPreconnected {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} := by
  have h : {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b}
      = ((↑) : ℝ → EReal) ⁻¹' Ioo a b := rfl
  rw [h]
  exact (ordConnected_Ioo (a := a) (b := b)).preimage_mono EReal.coe_strictMono.monotone
    |>.isPreconnected

/-- `ℝ` is dense in `EReal`, so a nonempty interval of `EReal` meets `ℝ`. -/
theorem nonempty_fiber_EReal {a b : EReal} (h : a < b) :
    {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b}.Nonempty :=
  EReal.exists_between_coe_real h

/-- **The region between two `EReal`-valued continuous functions over a preconnected set
is preconnected.**

This is the content of the `ivl` case of Lemma 3.4, in the generality of the interface
(continuous `EReal`-valued `f < g`, not just real-valued or identically infinite ones).

Proof sketch.  Let `R` be the region and let `R ∩ (u ∩ v) = ∅` with `R ⊆ u ∪ v`, `u`, `v`
closed.  Each fibre `R_x = {t : f x < ↑t < g x}` is a nonempty interval, so it lies
entirely in `u` or entirely in `v`; colour `x` accordingly.  The two colour classes are
both closed in `X`: if `x₀` is a limit point of the `u`-coloured points and `t₀` is in the
interior of the fibre at `x₀`, pick `s < t₀ < r` in the fibre; by continuity of `f`, `g`
at `x₀` (in the order topology of `EReal`) every `y` close enough to `x₀` has `s, r` in
its fibre, hence `t₀` in its fibre; taking `y` both `u`-coloured and close to `x₀` shows
`(x₀, t₀) ∈ closure u = u`.  Since `X` is preconnected and the two colour classes are
disjoint closed sets covering it, one of them is empty, so `R ⊆ u` or `R ⊆ v`. -/
theorem isPreconnected_region {α : Type*} [TopologicalSpace α]
    {X : Set α} {f g : α → EReal} (hX : IsPreconnected X)
    (hf : ContinuousOn f X) (hg : ContinuousOn g X) (hfg : ∀ x ∈ X, f x < g x) :
    IsPreconnected {p : α × ℝ | p.1 ∈ X ∧ f p.1 < (p.2 : EReal) ∧ (p.2 : EReal) < g p.1} := by
  classical
  set R : Set (α × ℝ) :=
    {p | p.1 ∈ X ∧ f p.1 < (p.2 : EReal) ∧ (p.2 : EReal) < g p.1} with hR
  have hgoal : IsPreconnected R := by
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro u v hu hv huv huvd
    -- a point `x` of `X` is `u`-coloured if its whole fibre lies in `u`, and likewise for `v`
    set A : Set α := {x | x ∈ X ∧ ∀ t : ℝ, f x < (t : EReal) → (t : EReal) < g x → (x, t) ∈ u}
      with hA
    set B : Set α := {x | x ∈ X ∧ ∀ t : ℝ, f x < (t : EReal) → (t : EReal) < g x → (x, t) ∈ v}
      with hB
    -- Step 1: every fibre is monochromatic, since fibres are preconnected and nonempty.
    have hcov : ∀ x ∈ X, x ∈ A ∨ x ∈ B := by
      intro x hx
      have hsub : {t : ℝ | f x < (t : EReal) ∧ (t : EReal) < g x} ⊆
          {t : ℝ | (x, t) ∈ u} ∪ {t : ℝ | (x, t) ∈ v} := by
        rintro t ⟨h1, h2⟩
        rcases huv (show (x, t) ∈ R from ⟨hx, h1, h2⟩) with h | h
        exacts [Or.inl h, Or.inr h]
      have hdisj : {t : ℝ | f x < (t : EReal) ∧ (t : EReal) < g x} ∩
          ({t : ℝ | (x, t) ∈ u} ∩ {t : ℝ | (x, t) ∈ v}) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro t ⟨⟨h1, h2⟩, htu, htv⟩
        have hmem : (x, t) ∈ R ∩ (u ∩ v) := ⟨⟨hx, h1, h2⟩, htu, htv⟩
        rw [huvd] at hmem
        exact hmem
      have hcont : Continuous fun t : ℝ => (x, t) := continuous_const.prodMk continuous_id
      rcases isPreconnected_iff_subset_of_disjoint_closed.1
          (isPreconnected_fiber_EReal (f x) (g x)) _ _
          (IsClosed.preimage hcont hu) (IsClosed.preimage hcont hv) hsub hdisj with h | h
      · exact Or.inl ⟨hx, fun t h1 h2 => h ⟨h1, h2⟩⟩
      · exact Or.inr ⟨hx, fun t h1 h2 => h ⟨h1, h2⟩⟩
    -- Step 2: for a closed `w`, the set of `x` whose fibre lies in `w` is closed in `X`.
    have key : ∀ (w : Set (α × ℝ)), IsClosed w →
        X ∩ closure {x : α | x ∈ X ∧ ∀ t : ℝ, f x < (t : EReal) → (t : EReal) < g x →
          (x, t) ∈ w} ⊆
        {x : α | x ∈ X ∧ ∀ t : ℝ, f x < (t : EReal) → (t : EReal) < g x → (x, t) ∈ w} := by
      intro w hw x0 hx0
      obtain ⟨hx0X, hx0cl⟩ := hx0
      refine ⟨hx0X, fun t0 h1 h2 => ?_⟩
      -- `t₀` is strictly inside the fibre at `x₀`, so it can be bracketed by `s < t₀ < r`
      -- inside that fibre.
      obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real h1
      obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real h2
      -- it suffices that `(x₀, t₀)` is a limit point of `w`
      have hcl : (x0, t0) ∈ closure w := by
        rw [mem_closure_iff]
        intro O hO hO_mem
        have hOnhds : O ∈ 𝓝 (x0, t0) := hO.mem_nhds hO_mem
        rw [nhds_prod_eq, mem_prod_iff] at hOnhds
        obtain ⟨O1, hO1, O2, hO2, hO12⟩ := hOnhds
        -- every `y` close to `x₀` whose fibre contains `t₀` and which is `w`-coloured gives
        -- a point of `w ∩ O`
        have hV : {y : α | f y < (s : EReal) ∧ (r : EReal) < g y} ∈ 𝓝[X] x0 :=
          (hf x0 hx0X).eventually (isOpen_Iio.mem_nhds hs1) |>.and
            ((hg x0 hx0X).eventually (isOpen_Ioi.mem_nhds hr2))
        obtain ⟨V', hV', hV'sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hV
        have hnhds : O1 ∩ V' ∈ 𝓝 x0 := Filter.inter_mem hO1 hV'
        obtain ⟨y, hy_int, hy_C⟩ :=
          mem_closure_iff.1 hx0cl _ isOpen_interior (mem_interior_iff_mem_nhds.2 hnhds)
        have hyO1 : y ∈ O1 := interior_subset hy_int |>.1
        have hyV : f y < (s : EReal) ∧ (r : EReal) < g y :=
          hV'sub ⟨interior_subset hy_int |>.2, hy_C.1⟩
        refine ⟨(y, t0), hO12 ⟨hyO1, mem_of_mem_nhds hO2⟩, ?_⟩
        exact hy_C.2 t0 (hyV.1.trans hs2) (hr1.trans hyV.2)
      rw [hw.closure_eq] at hcl
      exact hcl
    -- Step 3: the colour classes are disjoint and closed in `X`, so one of them is all of `X`.
    have hAcl : X ∩ closure A ⊆ A := by
      rintro x ⟨hxX, hxcl⟩
      rw [hA] at hxcl ⊢
      exact key u hu ⟨hxX, hxcl⟩
    have hBcl : X ∩ closure B ⊆ B := by
      rintro x ⟨hxX, hxcl⟩
      rw [hB] at hxcl ⊢
      exact key v hv ⟨hxX, hxcl⟩
    have hAB : ∀ x, x ∈ A → x ∈ B → False := by
      rintro x ⟨hxX, hxA⟩ ⟨-, hxB⟩
      obtain ⟨t, h1, h2⟩ := nonempty_fiber_EReal (hfg x hxX)
      have hmem : (x, t) ∈ R ∩ (u ∩ v) := ⟨⟨hxX, h1, h2⟩, hxA t h1 h2, hxB t h1 h2⟩
      rw [huvd] at hmem
      exact hmem
    have hXsub : X ⊆ closure A ∪ closure B := by
      intro x hx
      rcases hcov x hx with h | h
      exacts [Or.inl (subset_closure h), Or.inr (subset_closure h)]
    have hXdisj : X ∩ (closure A ∩ closure B) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hxX, hxA, hxB⟩
      exact hAB x (hAcl ⟨hxX, hxA⟩) (hBcl ⟨hxX, hxB⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hX (closure A) (closure B)
        isClosed_closure isClosed_closure hXsub hXdisj with h | h
    · left
      rintro ⟨x, t⟩ ⟨hxX, h1, h2⟩
      exact (hAcl ⟨hxX, h hxX⟩).2 t h1 h2
    · right
      rintro ⟨x, t⟩ ⟨hxX, h1, h2⟩
      exact (hBcl ⟨hxX, h hxX⟩).2 t h1 h2
  exact hgoal

/-- **The real-valued region**: the "first target" of the paper's proof, the set
`{(x,t) : f x < t < g x}` for real-valued continuous `f < g` over a preconnected set, is
preconnected.  It is the image of the preconnected set `X × (0,1)` under
`(x,s) ↦ (x, f x + s (g x - f x))`, but the argument below is the general `EReal` one. -/
theorem isPreconnected_region_real {α : Type*} [TopologicalSpace α]
    {X : Set α} {f g : α → ℝ} (hX : IsPreconnected X)
    (hf : ContinuousOn f X) (hg : ContinuousOn g X) (hfg : ∀ x ∈ X, f x < g x) :
    IsPreconnected {p : α × ℝ | p.1 ∈ X ∧ f p.1 < p.2 ∧ p.2 < g p.1} := by
  have hset : {p : α × ℝ | p.1 ∈ X ∧ f p.1 < p.2 ∧ p.2 < g p.1}
      = {p : α × ℝ | p.1 ∈ X ∧ (f p.1 : EReal) < (p.2 : EReal) ∧
          (p.2 : EReal) < (g p.1 : EReal)} := by
    ext p
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, EReal.coe_lt_coe_iff.2 h2, EReal.coe_lt_coe_iff.2 h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, EReal.coe_lt_coe_iff.1 h2, EReal.coe_lt_coe_iff.1 h3⟩⟩
  rw [hset]
  exact isPreconnected_region hX
    (Continuous.comp_continuousOn continuous_coe_real_ereal hf)
    (Continuous.comp_continuousOn continuous_coe_real_ereal hg)
    (fun x hx => EReal.coe_lt_coe_iff.2 (hfg x hx))

/-- **The region between two `EReal`-valued continuous functions over a connected set is
connected** (nonempty and preconnected): the `ivl` case of Lemma 3.4 in `IsConnected` form. -/
theorem isConnected_region {α : Type*} [TopologicalSpace α]
    {X : Set α} {f g : α → EReal} (hX : IsConnected X)
    (hf : ContinuousOn f X) (hg : ContinuousOn g X) (hfg : ∀ x ∈ X, f x < g x) :
    IsConnected {p : α × ℝ | p.1 ∈ X ∧ f p.1 < (p.2 : EReal) ∧ (p.2 : EReal) < g p.1} := by
  refine ⟨?_, isPreconnected_region hX.2 hf hg hfg⟩
  obtain ⟨x, hx⟩ := hX.1
  obtain ⟨t, h1, h2⟩ := nonempty_fiber_EReal (hfg x hx)
  exact ⟨(x, t), hx, h1, h2⟩

/-! ## Bookkeeping for `Space n = ℝⁿ` -/

/-- Every point of `ℝⁿ⁺¹` is its first `n` coordinates together with its last one. -/
theorem snocPt_init_lastCoord {n : ℕ} (p : Space (n + 1)) :
    snocPt (init p) (lastCoord p) = p := by
  funext i
  by_cases h : (i : ℕ) < n
  · have h' : (Fin.castSucc ⟨(i : ℕ), h⟩ : Fin (n + 1)) = i := Fin.ext rfl
    simp only [snocPt, dite_eq_left h, init, h']
  · have hi : (i : ℕ) = n := by have := i.isLt; omega
    have h' : (Fin.last n : Fin (n + 1)) = i := Fin.ext hi.symm
    simp only [snocPt, dite_eq_right h, lastCoord, h']

/-- `(x, t) ↦ snocPt x t` is continuous. -/
theorem continuous_snocPt {n : ℕ} : Continuous (fun p : Space n × ℝ => snocPt p.1 p.2) := by
  refine continuous_pi (fun i => ?_)
  by_cases h : (i : ℕ) < n
  · simp only [snocPt, dite_eq_left h]
    exact (continuous_apply (⟨(i : ℕ), h⟩ : Fin n)).comp continuous_fst
  · simp only [snocPt, dite_eq_right h]
    exact continuous_snd

/-- `x ↦ snocPt x (f x)` is continuous on `X` when `f` is. -/
theorem continuousOn_snocPt {n : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (hf : ContinuousOn f X) : ContinuousOn (fun x => snocPt x (f x)) X := by
  refine continuousOn_pi.2 (fun i => ?_)
  by_cases h : (i : ℕ) < n
  · simp only [snocPt, dite_eq_left h]
    exact continuousOn_apply _ X
  · simp only [snocPt, dite_eq_right h]
    exact hf

/-! ## The base cases of Lemma 3.4 -/

/-- A point of `ℝ` is connected. -/
theorem isPreconnected_point_cell {r : ℝ} : IsPreconnected {x : Space 1 | x 0 = r} := by
  have hsingle : {x : Space 1 | x 0 = r} = {fun _ : Fin 1 => r} := by
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    · rintro rfl
      rfl
  rw [hsingle]
  exact isPreconnected_singleton

/-- A nonempty open interval of `ℝ` (with endpoints in `EReal`) is connected. -/
theorem isConnected_interval_cell {a b : EReal} (h : a < b) :
    IsConnected {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} := by
  obtain ⟨t, ht1, ht2⟩ := nonempty_fiber_EReal h
  refine ⟨⟨fun _ => t, ht1, ht2⟩, ?_⟩
  have himg : (fun t : ℝ => (fun _ : Fin 1 => t)) '' {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b}
      = {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
    · intro hx
      refine ⟨x 0, hx, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
  rw [← himg]
  exact (isPreconnected_fiber_EReal a b).image _
    (continuous_pi (fun _ => continuous_id)).continuousOn

/-! ## Nonemptiness of cells -/

/-- Cells are nonempty. -/
theorem IsCell.nonempty : ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → C.Nonempty
  | _, _, _, .point r => ⟨fun _ => r, rfl⟩
  | _, _, _, .interval a b h => by
      obtain ⟨t, h1, h2⟩ := nonempty_fiber_EReal h
      exact ⟨fun _ => t, h1, h2⟩
  | _, _, _, @graph _ n X d f hX hf hd => by
      obtain ⟨x, hx⟩ := IsCell.nonempty hX
      exact ⟨snocPt x (f x), by simp [hx]⟩
  | _, _, _, @ivl _ n X d f g hX hf hg hfd hgd hfg => by
      obtain ⟨x, hx⟩ := IsCell.nonempty hX
      obtain ⟨t, h1, h2⟩ := nonempty_fiber_EReal (hfg x hx)
      exact ⟨snocPt x t, by simp [hx, h1, h2]⟩

/-! ## Lemma 3.4 -/

/-- The underlying set of every cell is preconnected. -/
theorem IsCell.isPreconnected : ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → IsPreconnected C
  | _, _, _, .point r => isPreconnected_point_cell
  | _, _, _, .interval a b h => (isConnected_interval_cell h).2
  | _, _, _, @graph _ n X d f hX hf hd => by
      have himg : (fun x : Space n => snocPt x (f x)) '' X
          = {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
        ext q
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
        · rintro ⟨hqX, hqlast⟩
          refine ⟨init q, hqX, ?_⟩
          show snocPt (init q) (f (init q)) = q
          rw [← hqlast]
          exact snocPt_init_lastCoord q
      rw [← himg]
      exact (IsCell.isPreconnected hX).image _ (continuousOn_snocPt hf)
  | _, _, _, @ivl _ n X d f g hX hf hg hfd hgd hfg => by
      have himg : (fun p : Space n × ℝ => snocPt p.1 p.2) ''
          {p : Space n × ℝ | p.1 ∈ X ∧ f p.1 < (p.2 : EReal) ∧ (p.2 : EReal) < g p.1}
          = {p : Space (n + 1) |
              init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
                (lastCoord p : EReal) < g (init p)} := by
        ext q
        constructor
        · rintro ⟨⟨x, t⟩, ⟨hx, h1, h2⟩, rfl⟩
          simpa using ⟨hx, h1, h2⟩
        · rintro ⟨hqX, h1, h2⟩
          exact ⟨(init q, lastCoord q), ⟨hqX, h1, h2⟩, snocPt_init_lastCoord q⟩
      rw [← himg]
      exact (isPreconnected_region (IsCell.isPreconnected hX) hf hg hfg).image _
        continuous_snocPt.continuousOn

/-- **Lemma 3.4** (Barroero--Widmer, IMRN 2014, p. 4942): every cell is connected. -/
theorem lemma_3_4_proof {n : ℕ} {C : Set (Space n)} {d : ℕ} (hC : IsCell S n C d) :
    IsConnected C :=
  ⟨IsCell.nonempty hC, IsCell.isPreconnected hC⟩

end CountingOMinimal

#print axioms CountingOMinimal.lemma_3_4_proof
#print axioms CountingOMinimal.IsCell.nonempty
#print axioms CountingOMinimal.IsCell.isPreconnected

/-! ## Verification of the statement shape -/

namespace CountingOMinimal

-- the exact statement required by the task:
example {S : OMinStructure} {n : ℕ} {C : Set (Space n)} {d : ℕ} (hC : IsCell S n C d) :
    IsConnected C := lemma_3_4_proof hC

#check @lemma_3_4_proof

end CountingOMinimal
