/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Uniform finiteness from uniform separation of the fibres

This file isolates the *quantitative* half of the base case `(III)₁` of the three-way
simultaneous induction behind cell decomposition (van den Dries, *Tame Topology and
O-Minimal Structures*, Theorem 3.2.13; the statement `u1` of the task).

For a family `Z ⊆ ℝ × ℝ` whose fibres are finite, the fibre cardinality is bounded as soon
as the fibres lie in a fixed bounded strip and are *uniformly separated*: distinct points of
the same fibre are at distance at least `δ > 0`.  The bound is the elementary pigeonhole
count `⌊(d-c)/δ⌋ + 1` (`card_le_floor_div_add_one`, `exists_fibCard_bound_of_separated_on`).

Consequently a *peak point* (a base point near which the fibre cardinalities are unbounded,
`FibreCard.exists_peak_of_unbounded`) can only exist if uniform separation fails at every
scale around it (`exists_close_pair_of_peak`).  This is the exact place where the open content
of `(III)₁` sits: the remaining statement is `NoPeakPoints` at the end of the file, which says
that no such collapse occurs for a definable family of finite fibres.

No `sorry`, no `axiom`, no `native_decide`.  Nothing here assumes uniform finiteness,
cell decomposition, or the component bound.

Reference: van den Dries, *Tame Topology and O-Minimal Structures*, 3.2.13, whose proof
excludes peak points by the normal-point analysis; the lemmas below are the metric core that
any such exclusion has to contradict.
-/
import CountingOMinimal.Section3.FibreCard
import Extras.Supplements.Section3.LocBoundedOneSided

open Set Function
open scoped ENNReal

namespace CountingOMinimal
noncomputable section

/-! ## 1. Combinatorics: a `δ`-separated finite set inside an interval

The bound is proved by rounding: the map `y ↦ ⌊(y-c)/δ⌋` is injective on a `δ`-separated
set, and takes values in `{0, …, ⌊(d-c)/δ⌋}`. -/

/-- **A `δ`-separated finite set in `[c,d]` has at most `⌊(d-c)/δ⌋ + 1` elements.** -/
theorem card_le_floor_div_add_one {t : Finset ℝ} {c d δ : ℝ} (hδ : 0 < δ) (hcd : c ≤ d)
    (hlo : ∀ y ∈ t, c ≤ y) (hhi : ∀ y ∈ t, y ≤ d)
    (hsep : ∀ y ∈ t, ∀ y' ∈ t, y ≠ y' → δ ≤ |y - y'|) :
    t.card ≤ ⌊(d - c) / δ⌋.toNat + 1 := by
  classical
  -- the rounding map
  set f : ℝ → ℤ := fun y => ⌊(y - c) / δ⌋ with hf
  have hfloor_lt : ∀ a b : ℝ, ⌊a⌋ = ⌊b⌋ → |a - b| < 1 := by
    intro a b hab
    have h1 : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
    have h2 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
    rw [hab] at h1
    have h1' : a - b < 1 := by linarith
    have h3 : b < (⌊b⌋ : ℝ) + 1 := Int.lt_floor_add_one b
    have h4 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
    rw [← hab] at h3
    have h2' : b - a < 1 := by linarith
    rw [abs_lt]
    exact ⟨by linarith, h1'⟩
  have hinj : ∀ y ∈ t, ∀ y' ∈ t, f y = f y' → y = y' := by
    intro y hy y' hy' heq
    by_contra hne
    have hsep' : δ ≤ |y - y'| := hsep y hy y' hy' hne
    have hlt : |(y - c) / δ - (y' - c) / δ| < 1 := hfloor_lt _ _ heq
    have hrewrite : (y - c) / δ - (y' - c) / δ = (y - y') / δ := by
      rw [div_sub_div_same]
      ring_nf
    rw [hrewrite, abs_div, abs_of_pos hδ] at hlt
    have hge : 1 ≤ |y - y'| / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    linarith
  have hnonneg : ∀ y ∈ t, (0 : ℤ) ≤ f y := by
    intro y hy
    refine Int.floor_nonneg.mpr ?_
    have h1 : c ≤ y := hlo y hy
    apply div_nonneg _ hδ.le
    linarith
  have hle : ∀ y ∈ t, f y ≤ ⌊(d - c) / δ⌋ := by
    intro y hy
    have h1 : y - c ≤ d - c := by have := hhi y hy; linarith
    have h2 : (y - c) / δ ≤ (d - c) / δ := by
      rw [div_le_div_iff_of_pos_right hδ]
      exact h1
    exact Int.floor_mono h2
  -- injectivity gives `t.card = #(image g)` for the `ℕ`-valued rounding map `g`
  have hnonneg'' : ∀ y ∈ t, (0 : ℤ) ≤ f y := hnonneg
  set g : ℝ → ℕ := fun y => (f y).toNat with hg
  have hgval : ∀ y ∈ t, g y = (f y).toNat := fun _ _ => rfl
  have hinj_g : ∀ y ∈ t, ∀ y' ∈ t, g y = g y' → y = y' := by
    intro y hy y' hy' heq
    refine hinj y hy y' hy' ?_
    have h1 : ((f y).toNat : ℤ) = f y := Int.toNat_of_nonneg (hnonneg y hy)
    have h2 : ((f y').toNat : ℤ) = f y' := Int.toNat_of_nonneg (hnonneg y' hy')
    simp only [hg] at heq
    rw [← h1, ← h2, heq]
  have hcard : t.card = (t.image g).card := by
    rw [Finset.card_image_of_injOn hinj_g]
  -- the image is contained in `{0, …, ⌊(d-c)/δ⌋.toNat}`
  have himg : ∀ n ∈ t.image g, n ∈ Finset.range (⌊(d - c) / δ⌋.toNat + 1) := by
    intro n hn
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hn
    refine Finset.mem_range.mpr ?_
    have h1 : f y ≤ ⌊(d - c) / δ⌋ := hle y hy
    have h2 : (f y).toNat ≤ ⌊(d - c) / δ⌋.toNat := by omega
    simpa only [hg] using Nat.lt_succ_of_le h2
  calc t.card = (t.image g).card := hcard
    _ ≤ (Finset.range (⌊(d - c) / δ⌋.toNat + 1)).card := Finset.card_le_card himg
    _ = ⌊(d - c) / δ⌋.toNat + 1 := Finset.card_range _

/-! ## 2. Fibre cardinality bounds from separation -/

/-- **Uniform finiteness on a set of parameters from uniform separation of the fibres.** -/
theorem exists_fibCard_bound_of_separated_on {Z : Set (Space 2)} {E : Set ℝ} {c d δ : ℝ}
    (hδ : 0 < δ) (hcd : c ≤ d)
    (hfin : ∀ t : ℝ, (fibSet (Z := Z) t).Finite)
    (hstrip : ∀ t ∈ E, ∀ y : ℝ, y ∈ fibSet (Z := Z) t → c ≤ y ∧ y ≤ d)
    (hsep : ∀ t ∈ E, ∀ y : ℝ, y ∈ fibSet (Z := Z) t → ∀ y' : ℝ,
      y' ∈ fibSet (Z := Z) t → y ≠ y' → δ ≤ |y - y'|) :
    ∃ M : ℕ, ∀ t ∈ E, fibCard (Z := Z) t ≤ M := by
  classical
  refine ⟨⌊(d - c) / δ⌋.toNat + 1, fun t ht => ?_⟩
  obtain ⟨s, hs⟩ := (hfin t).exists_finset_coe
  have h := card_le_floor_div_add_one (t := s) hδ hcd
    (fun y hy => (hstrip t ht y (by rw [← hs]; exact hy)).1)
    (fun y hy => (hstrip t ht y (by rw [← hs]; exact hy)).2)
    (fun y hy y' hy' hne => hsep t ht y (by rw [← hs]; exact hy) y' (by rw [← hs]; exact hy') hne)
  rw [fibCard, ← hs, Set.ncard_coe_finset]
  exact h

/-- **Uniform finiteness of finite fibres from a bounded vertical strip and uniform
separation** — the theorem `u1` of the task, under the two extra metric hypotheses. -/
theorem exists_fibCard_bound_of_separated {Z : Set (Space 2)} {c d δ : ℝ}
    (hδ : 0 < δ) (hcd : c ≤ d)
    (hfin : ∀ t : ℝ, (fibSet (Z := Z) t).Finite)
    (hstrip : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := Z) t → c ≤ y ∧ y ≤ d)
    (hsep : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := Z) t → ∀ y' : ℝ,
      y' ∈ fibSet (Z := Z) t → y ≠ y' → δ ≤ |y - y'|) :
    ∃ M : ℕ, ∀ t : ℝ, fibCard (Z := Z) t ≤ M := by
  obtain ⟨M, hM⟩ := exists_fibCard_bound_of_separated_on (E := univ) hδ hcd hfin
    (fun t _ => hstrip t) (fun t _ => hsep t)
  exact ⟨M, fun t => hM t (mem_univ t)⟩

/-! ## 3. Peak points force the loss of uniform separation at every scale -/

/-- **At a peak point, no scale of uniform separation survives.**  If the fibre cardinalities
are unbounded in every neighbourhood of `x` and the fibres lie in the strip `[c,d]`, then in
every neighbourhood of `x` there is a fibre with two distinct points closer than `δ`, for
every `δ > 0`. -/
theorem exists_close_pair_of_peak {Z : Set (Space 2)} {c d : ℝ} (hcd : c ≤ d)
    (hfin : ∀ t : ℝ, (fibSet (Z := Z) t).Finite)
    (hstrip : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := Z) t → c ≤ y ∧ y ≤ d)
    {x δ : ℝ} (hδ : 0 < δ)
    (hpeak : ∀ ε > 0, ∀ N : ℕ, ∃ t : ℝ, |t - x| < ε ∧ N < fibCard (Z := Z) t) :
    ∀ ε > 0, ∃ t : ℝ, |t - x| < ε ∧
      ∃ y : ℝ, y ∈ fibSet (Z := Z) t ∧ ∃ y' : ℝ, y' ∈ fibSet (Z := Z) t ∧
        y ≠ y' ∧ |y - y'| < δ := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  -- on the ball, all fibres are `δ`-separated
  set E : Set ℝ := {t : ℝ | |t - x| < ε} with hE
  have hbound := exists_fibCard_bound_of_separated_on (Z := Z) (E := E) hδ hcd hfin
    (fun t _ => hstrip t)
    (fun t htE y hy y' hy' hne => hcon t htE y hy y' hy' hne)
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨t, ht, hbig⟩ := hpeak ε hε M
  exact absurd (hM t ht) (not_le.mpr hbig)

/-! ## 4. The exact remaining statement -/

/-- **`NoPeakPoints S`**: no definable family of finite subsets of `ℝ` has a peak point, i.e.
the fibre cardinalities are bounded in a neighbourhood of every base point.

This is the whole remaining content of `(III)₁` *away from infinity*: by
`exists_fibCard_bound_of_separated_on` it holds as soon as uniform separation holds on a
bounded strip, and `exists_close_pair_of_peak` shows that a failure of `NoPeakPoints` is
exactly a collapse of the separation, at every scale, at a definite base point. -/
def NoPeakPoints (S : OMinStructure) : Prop :=
  ∀ (Z : Set (Space 2)), S.Definable 2 Z → (∀ t : ℝ, (fibSet (Z := Z) t).Finite) →
    ∀ x : ℝ, ∃ ε > 0, ∃ N : ℕ, ∀ t : ℝ, |t - x| < ε → fibCard (Z := Z) t ≤ N

/-- **A family with uniformly separated fibres in a bounded strip has no peak point.**
This is the contrapositive form of `exists_fibCard_bound_of_separated_on`. -/
theorem noPeak_of_separated {Z : Set (Space 2)} {c d δ : ℝ} (hδ : 0 < δ) (hcd : c ≤ d)
    (hfin : ∀ t : ℝ, (fibSet (Z := Z) t).Finite)
    (hstrip : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := Z) t → c ≤ y ∧ y ≤ d)
    (hsep : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := Z) t → ∀ y' : ℝ,
      y' ∈ fibSet (Z := Z) t → y ≠ y' → δ ≤ |y - y'|) :
    ∀ x : ℝ, ∃ ε > 0, ∃ N : ℕ, ∀ t : ℝ, |t - x| < ε → fibCard (Z := Z) t ≤ N := by
  obtain ⟨M, hM⟩ := exists_fibCard_bound_of_separated hδ hcd hfin hstrip hsep
  exact fun x => ⟨1, one_pos, M, fun t _ => hM t⟩

/-! ## 5. The sharpened collapse statement: a peak keeps arbitrarily large *and* arbitrarily
unseparated fibres -/
/-- **At a peak point, arbitrarily large fibres are arbitrarily unseparated.**  Both the size
of the fibre and the closeness of a pair of its points can be prescribed. -/
theorem exists_close_pair_of_peak' {Z : Set (Space 2)} {c d : ℝ} (hcd : c ≤ d)
    (hfin : ∀ t : ℝ, (fibSet (Z := Z) t).Finite)
    (hstrip : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := Z) t → c ≤ y ∧ y ≤ d)
    {x δ : ℝ} (hδ : 0 < δ)
    (hpeak : ∀ ε > 0, ∀ N : ℕ, ∃ t : ℝ, |t - x| < ε ∧ N < fibCard (Z := Z) t) :
    ∀ ε > 0, ∀ N : ℕ, ∃ t : ℝ, |t - x| < ε ∧ N < fibCard (Z := Z) t ∧
      ∃ y : ℝ, y ∈ fibSet (Z := Z) t ∧ ∃ y' : ℝ, y' ∈ fibSet (Z := Z) t ∧
        y ≠ y' ∧ |y - y'| < δ := by
  intro ε hε N
  by_contra hcon
  push Not at hcon
  -- fibres in the ball that are larger than `N` are `δ`-separated
  set E : Set ℝ := {t : ℝ | |t - x| < ε ∧ N < fibCard (Z := Z) t} with hE
  have hsepE : ∀ t ∈ E, ∀ y : ℝ, y ∈ fibSet (Z := Z) t → ∀ y' : ℝ,
      y' ∈ fibSet (Z := Z) t → y ≠ y' → δ ≤ |y - y'| := by
    intro t htE y hy y' hy' hne
    exact hcon t htE.1 htE.2 y hy y' hy' hne
  obtain ⟨M, hM⟩ := exists_fibCard_bound_of_separated_on (Z := Z) (E := E) hδ hcd hfin
    (fun t _ => hstrip t) hsepE
  -- hence the ball is bounded by `max M N`
  have hball : ∀ t : ℝ, |t - x| < ε → fibCard (Z := Z) t ≤ max M N := by
    intro t ht
    by_cases hbig : N < fibCard (Z := Z) t
    · have := hM t ⟨ht, hbig⟩
      omega
    · omega
  obtain ⟨t, ht, hgt⟩ := hpeak ε hε (max M N)
  exact absurd (hball t ht) (not_le.mpr hgt)

/-! ## 6. The bridge from `fibSet` (a set of reals) to the paper's fibres `fiber Z x`

`fibSet Z (x 0)` is the fibre `fiber Z x` read through the bijection `Space 1 → ℝ`, so the two
have the same `ncard`. -/

theorem mem_fibSet_iffLB {Z : Set (Space 2)} {t y : ℝ} :
    y ∈ fibSet (Z := Z) t ↔
      (fun _ : Fin 1 => y) ∈ fiber (m := 1) (n := 1) Z (fun _ : Fin 1 => t) := by
  simp only [fibSet, fiber, Set.mem_ofPred_eq, pair_one_snocPt]

/-- `fibSet Z t` is the image of the fibre `fiber Z (fun _ => t)` under the coordinate map
`Space 1 → ℝ`; in particular the two have the same `ncard`. -/
theorem fibSet_eq_image_coord {Z : Set (Space 2)} (t : ℝ) :
    fibSet (Z := Z) t =
      (fun z : Space 1 => z 0) '' fiber (m := 1) (n := 1) Z (fun _ : Fin 1 => t) :=
  fibSet_eq_image t

theorem ncard_fiber_eq_fibCard {Z : Set (Space 2)} (x : Space 1) :
    (fiber (m := 1) (n := 1) Z x).ncard = fibCard (Z := Z) (x 0) := by
  have hx : x = (fun _ : Fin 1 => x 0) := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [fibCard, hx, fibSet_eq_image_coord]
  exact (Set.ncard_image_of_injective (fiber (m := 1) (n := 1) Z fun _ : Fin 1 => x 0)
    (f := fun z : Space 1 => z 0) (fun a b hab => by funext i; rw [Subsingleton.elim i 0]; simpa using hab)).symm

/-- **Uniform finiteness of finite fibres from a bounded vertical strip and uniform separation**,
in the exact shape of the task's `u1` (no definability is needed). -/
theorem u1_of_separated {A : Set (Space 2)} {c d δ : ℝ} (hδ : 0 < δ) (hcd : c ≤ d)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite)
    (hstrip : ∀ (x : Space 1) (y : Space 1),
      y ∈ fiber (m := 1) (n := 1) A x → c ≤ y 0 ∧ y 0 ≤ d)
    (hsep : ∀ (x : Space 1) (y : Space 1), y ∈ fiber (m := 1) (n := 1) A x → ∀ y' : Space 1,
      y' ∈ fiber (m := 1) (n := 1) A x → y ≠ y' → δ ≤ |y 0 - y' 0|) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M := by
  have hfin' : ∀ t : ℝ, (fibSet (Z := A) t).Finite := by
    intro t
    rw [fibSet_eq_image_coord]
    exact (hfin _).image _
  have hstrip' : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := A) t → c ≤ y ∧ y ≤ d := by
    intro t y hy
    have h := hstrip (fun _ : Fin 1 => t) (fun _ : Fin 1 => y) (mem_fibSet_iffLB.mp hy)
    exact ⟨by simpa using h.1, by simpa using h.2⟩
  have hsep' : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := A) t → ∀ y' : ℝ,
      y' ∈ fibSet (Z := A) t → y ≠ y' → δ ≤ |y - y'| := by
    intro t y hy y' hy' hne
    have hne' : (fun _ : Fin 1 => y) ≠ (fun _ : Fin 1 => y') := by
      intro hc
      exact hne (by simpa using congrFun hc 0)
    have h := hsep (fun _ : Fin 1 => t) (fun _ : Fin 1 => y) (mem_fibSet_iffLB.mp hy)
      (fun _ : Fin 1 => y') (mem_fibSet_iffLB.mp hy') hne'
    simpa using h
  obtain ⟨M, hM⟩ := exists_fibCard_bound_of_separated (Z := A) hδ hcd hfin' hstrip' hsep'
  exact ⟨M, fun x => by rw [ncard_fiber_eq_fibCard]; exact hM (x 0)⟩

/-! ## 7. Globalization: the residual content of `u1` is local

A uniform bound over the whole base `ℝ` follows from a bound in a neighbourhood of every base
point together with a bound outside a box — the same globalization as
`Obstructions.uniform_component_bound_of_local`.  So `NoPeakPoints` is the whole remaining
content of `u1` away from infinity. -/

/-- **Globalization of the fibre bound over `ℝ`.** -/
theorem exists_fibCard_bound_of_local_and_tail {Z : Set (Space 2)} {R : ℝ}
    (hloc : ∀ t : ℝ, ∃ ε > 0, ∃ N : ℕ, ∀ s : ℝ, |s - t| < ε → fibCard (Z := Z) s ≤ N)
    (hout : ∃ N : ℕ, ∀ t : ℝ, R < |t| → fibCard (Z := Z) t ≤ N) :
    ∃ M : ℕ, ∀ t : ℝ, fibCard (Z := Z) t ≤ M := by
  classical
  choose ε hε N hN using hloc
  obtain ⟨Nout, hNout⟩ := hout
  have hcov : Set.Icc (-R) R ⊆ ⋃ t ∈ (Set.Icc (-R) R : Set ℝ), Set.Ioo (t - ε t) (t + ε t) := by
    intro s hs
    refine Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩
    simp only [Set.mem_Ioo]
    have := hε s
    constructor <;> linarith
  obtain ⟨b, -, hbfin, hbsub⟩ := isCompact_Icc.elim_finite_subcover_image
    (b := (Set.Icc (-R) R : Set ℝ)) (c := fun t => Set.Ioo (t - ε t) (t + ε t))
    (fun t _ => isOpen_Ioo) hcov
  refine ⟨max (hbfin.toFinset.sup N) Nout, fun s => ?_⟩
  by_cases hs : |s| ≤ R
  · have hs' : s ∈ Set.Icc (-R) R := by
      rw [Set.mem_Icc]
      rw [abs_le] at hs
      exact hs
    obtain ⟨t, htb, hts⟩ := Set.mem_iUnion₂.mp (hbsub hs')
    have htb' : t ∈ hbfin.toFinset := hbfin.mem_toFinset.mpr htb
    have h1 : |s - t| < ε t := by
      obtain ⟨h1, h2⟩ := Set.mem_Ioo.mp hts
      rw [abs_lt]
      constructor <;> linarith
    have h2 := hN t s h1
    have h3 : N t ≤ hbfin.toFinset.sup N := Finset.le_sup (f := N) htb'
    omega
  · have h2 : R < |s| := lt_of_not_ge hs
    have h3 := hNout s h2
    omega

/-- **`u1` for a definable family with finite fibres follows from `NoPeakPoints` plus the
behaviour at infinity** — the exact split of the remaining content. -/
theorem u1_of_noPeakPoints_and_tail (S : OMinStructure) (h : NoPeakPoints S)
    {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) {R : ℝ}
    (hout : ∃ N : ℕ, ∀ x : Space 1, R < |x 0| → (fiber (m := 1) (n := 1) A x).ncard ≤ N) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M := by
  have hfin' : ∀ t : ℝ, (fibSet (Z := A) t).Finite := by
    intro t
    rw [fibSet_eq_image_coord]
    exact (hfin _).image _
  have hloc : ∀ t : ℝ, ∃ ε > 0, ∃ N : ℕ, ∀ s : ℝ, |s - t| < ε →
      fibCard (Z := A) s ≤ N := fun t => h A hA hfin' t
  obtain ⟨Nout, hNout⟩ := hout
  have hout' : ∃ N : ℕ, ∀ t : ℝ, R < |t| → fibCard (Z := A) t ≤ N := by
    refine ⟨Nout, fun t ht => ?_⟩
    have h := hNout (fun _ : Fin 1 => t) (by simpa using ht)
    simpa [ncard_fiber_eq_fibCard] using h
  obtain ⟨M, hM⟩ := exists_fibCard_bound_of_local_and_tail (Z := A) hloc hout'
  exact ⟨M, fun x => by simpa [ncard_fiber_eq_fibCard] using hM (x 0)⟩

/-! ## 8. The exact shape of the residual gap: local boundedness is *equivalent* to the
existence of a separation scale for the large fibres -/

/-- **`locallyBounded_iff_largeFibresSeparated`.**  For a definable strip-bounded family of
finite sets, the fibre cardinalities are bounded near a base point `x` **if and only if** there
is a scale `δ > 0` and a threshold `N` such that every fibre near `x` with more than `N` points
is `δ`-separated.

So a peak point (a failure of local boundedness) is exactly a base point at which no uniform
separation scale exists for the large fibres — the statement `NoPeakPoints` is the assertion
that this never happens for a definable family of finite fibres. -/
theorem locallyBounded_iff_largeFibresSeparated {Z : Set (Space 2)} {c d : ℝ} (hcd : c ≤ d)
    (hfin : ∀ t : ℝ, (fibSet (Z := Z) t).Finite)
    (hstrip : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := Z) t → c ≤ y ∧ y ≤ d) (x : ℝ) :
    (∃ ε > 0, ∃ N : ℕ, ∀ t : ℝ, |t - x| < ε → fibCard (Z := Z) t ≤ N) ↔
      (∃ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ t : ℝ, |t - x| < ε → N < fibCard (Z := Z) t →
        ∀ y : ℝ, y ∈ fibSet (Z := Z) t → ∀ y' : ℝ, y' ∈ fibSet (Z := Z) t →
          y ≠ y' → δ ≤ |y - y'|) := by
  constructor
  · rintro ⟨ε, hε, N, hN⟩
    exact ⟨ε, hε, 1, one_pos, N, fun t ht _ => by exact absurd (hN t ht) (by omega)⟩
  · rintro ⟨ε, hε, δ, hδ, N, hN⟩
    -- the large fibres near `x` are `δ`-separated, so they are bounded by the pigeonhole bound
    set E : Set ℝ := {t : ℝ | |t - x| < ε ∧ N < fibCard (Z := Z) t} with hE
    obtain ⟨M, hM⟩ := exists_fibCard_bound_of_separated_on (Z := Z) (E := E) hδ hcd hfin
      (fun t _ => hstrip t)
      (fun t htE y hy y' hy' hne => hN t htE.1 htE.2 y hy y' hy' hne)
    exact ⟨ε, hε, max M N, fun t ht => by
      by_cases hbig : N < fibCard (Z := Z) t
      · have := hM t ⟨ht, hbig⟩
        omega
      · omega⟩

/-! ## 9. The collapse statement with no global boundedness hypothesis

At a peak the fibres may escape to `±∞`, so the strip hypothesis of §3 need not hold for the
whole family.  The next two lemmas remove it: the horizontal window `Ioo c d` is cut out of the
family as a definable sub-family (whose fibres are automatically bounded), and the collapse
statement is applied to that sub-family.  Nothing about escape to infinity is assumed away. -/

/-- The last coordinate of `snocPt x y` in `Space 2` is `y`. -/
theorem snocPt_apply_one (t y : ℝ) : snocPt (fun _ : Fin 1 => t) y 1 = y := by
  have h := lastCoord_snocPt (fun _ : Fin 1 => t) y
  simpa [lastCoord] using h

/-- The vertical window `(c,d)` lifted to `Space 2` is definable. -/
theorem definable_stripSet (S : OMinStructure) {c d : ℝ} :
    S.Definable 2 {p : Space 2 | p 1 ∈ Set.Ioo c d} := by
  have h := definable_coordMap_preimage S (N := 1) (N' := 2) (fun _ : Fin 1 => (1 : Fin 2))
    (definable_Ioo S c d)
  convert h using 2
  ext p
  simp [coordMap]

/-- The fibre of the window-cut family is the fibre of the original family inside the window. -/
theorem fibSet_inter_strip {Z : Set (Space 2)} {c d : ℝ} (t : ℝ) :
    fibSet (Z := Z ∩ {p : Space 2 | p 1 ∈ Set.Ioo c d}) t =
      fibSet (Z := Z) t ∩ Set.Ioo c d := by
  ext y
  simp only [fibSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [snocPt_apply_one]

/-- **At a peak, every bounded window carrying unboundedly many fibre points collapses at every
scale.**  The hypothesis is the peak condition *inside the window* `(c,d)`; the fibres of the
family itself may be unbounded in extent. -/
theorem exists_close_pair_in_window_of_peak (S : OMinStructure) {Z : Set (Space 2)}
    (hZ : S.Definable 2 Z)
    (hfin : ∀ t : ℝ, (fibSet (Z := Z) t).Finite) {c d : ℝ} (hcd : c ≤ d) {x δ : ℝ}
    (hδ : 0 < δ)
    (hpeak : ∀ ε > 0, ∀ N : ℕ, ∃ t : ℝ, |t - x| < ε ∧
      N < (fibSet (Z := Z) t ∩ Set.Ioo c d).ncard) :
    ∀ ε > 0, ∀ N : ℕ, ∃ t : ℝ, |t - x| < ε ∧
      N < (fibSet (Z := Z) t ∩ Set.Ioo c d).ncard ∧
      ∃ y : ℝ, y ∈ fibSet (Z := Z) t ∩ Set.Ioo c d ∧
        ∃ y' : ℝ, y' ∈ fibSet (Z := Z) t ∩ Set.Ioo c d ∧ y ≠ y' ∧ |y - y'| < δ := by
  classical
  -- cut the window out of the family
  set Zc : Set (Space 2) := Z ∩ {p : Space 2 | p 1 ∈ Set.Ioo c d} with hZc
  have hZcdef : S.Definable 2 Zc := by
    rw [hZc]
    exact lemma_3_1_i_proof S hZ (definable_stripSet (S := S))
  have hfinc : ∀ t : ℝ, (fibSet (Z := Zc) t).Finite := by
    intro t
    rw [hZc, fibSet_inter_strip]
    exact (hfin t).subset Set.inter_subset_left
  have hstripc : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := Zc) t → c ≤ y ∧ y ≤ d := by
    intro t y hy
    rw [hZc, fibSet_inter_strip] at hy
    exact ⟨le_of_lt hy.2.1, le_of_lt hy.2.2⟩
  have hpeakc : ∀ ε > 0, ∀ N : ℕ, ∃ t : ℝ, |t - x| < ε ∧ N < fibCard (Z := Zc) t := by
    intro ε hε N
    obtain ⟨t, ht, hN⟩ := hpeak ε hε N
    refine ⟨t, ht, ?_⟩
    rw [fibCard, hZc, fibSet_inter_strip]
    exact hN
  -- the collapse statement for the window-cut family
  have hmain := exists_close_pair_of_peak' (Z := Zc) hcd hfinc hstripc hδ hpeakc
  intro ε hε N
  obtain ⟨t, ht, hN, y, hy, y', hy', hne, hclose⟩ := hmain ε hε N
  refine ⟨t, ht, ?_, y, ?_, y', ?_, hne, hclose⟩
  · rw [fibCard, hZc, fibSet_inter_strip] at hN
    exact hN
  · rw [hZc, fibSet_inter_strip] at hy
    exact hy
  · rw [hZc, fibSet_inter_strip] at hy'
    exact hy'

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.card_le_floor_div_add_one
#print axioms CountingOMinimal.exists_fibCard_bound_of_separated_on
#print axioms CountingOMinimal.exists_fibCard_bound_of_separated
#print axioms CountingOMinimal.exists_close_pair_of_peak
#print axioms CountingOMinimal.exists_close_pair_of_peak'
#print axioms CountingOMinimal.noPeak_of_separated
#print axioms CountingOMinimal.mem_fibSet_iffLB
#print axioms CountingOMinimal.ncard_fiber_eq_fibCard
#print axioms CountingOMinimal.u1_of_separated
#print axioms CountingOMinimal.exists_fibCard_bound_of_local_and_tail
#print axioms CountingOMinimal.u1_of_noPeakPoints_and_tail
#print axioms CountingOMinimal.locallyBounded_iff_largeFibresSeparated
#print axioms CountingOMinimal.snocPt_apply_one
#print axioms CountingOMinimal.definable_stripSet
#print axioms CountingOMinimal.fibSet_inter_strip
#print axioms CountingOMinimal.exists_close_pair_in_window_of_peak
