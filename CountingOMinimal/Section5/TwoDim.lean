/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: a genuine two-dimensional case — bands over a one-cell are rectifiable

Paper context: §5, Proposition 5.6, through the reduction in `Section5/FiniteCharts.lean`.

This file proves a **finite** rectification theorem in dimension two, with no extra regularity
hypothesis: if `X ⊆ Space m` is a cell of index one and `F < G` are the (EReal-valued, definable)
endpoint functions of an `IsCell.ivl` step over `X`, and the resulting band `erealBand X F G ⊆
Space (m+1)` is *bounded*, then

* `TwoDim.finiteJRectification_erealBand_of_base_index_one` — the band is a **finite** exact union
  of bounded-domain Lipschitz images from `Space 2` (so its `H²` is finite);
* `TwoDim.isHJRctifiable_erealBand_of_base_index_one` — in particular it is `(H²,2)`-rectifiable.

`erealBand X F G` is definitionally the `IsCell.ivl` carrier
`{p | init p ∈ X ∧ F (init p) < lastCoord p ∧ lastCoord p < G (init p)}`, so this machine-checks
*every* bounded index-two cell whose outer constructor is `ivl` over a one-cell base, in every
ambient dimension.  Boundedness is used to show the EReal endpoints are finite
(`finite_endpoints_of_bounded_erealBand`); the proof then uses the finite signed-speed rectification
of the base curve (`Section5/DimensionOne.lean`, `finiteJRectification_curve_bounded`) together with
a Lipschitz vertical interpolation in the band (`lipschitzOnWith_bandLift`).

Not proved here: the `IsCell.graph` outer constructor over a two-cell base, hence not the general
`d = 2` case and not Proposition 5.6.  `FiniteJRectification` (a finite exact union of
`IsJRectifiable` pieces) is the interface of `Section5/FiniteCharts.lean`.

Provenance: swarm `smxei0lx1`, member m7; every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section5.DimensionOne
import CountingOMinimal.Section5.Measure

namespace CountingOMinimal.TwoDim

open Set Function
open scoped ENNReal NNReal

noncomputable section

/-- A finite exact cover by bounded-domain Lipschitz images. -/
def FiniteJRectification {n : ℕ} (A : Set (Space n)) (j : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Finite ∧ (∀ B ∈ T, IsJRectifiable B j) ∧ A = ⋃₀ T

theorem FiniteJRectification.isHJRctifiable {n j : ℕ} {A : Set (Space n)}
    (hA : FiniteJRectification A j) : IsHJRctifiable A j := by
  obtain ⟨T, hTf, hTrect, hAT⟩ := hA
  exact isHJRctifiable_of_finite_exact_cover hTf hTrect hAT

theorem FiniteJRectification.of_isJRectifiable {n j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A j) : FiniteJRectification A j := by
  refine ⟨{A}, Set.finite_singleton A, ?_, by simp⟩
  intro B hB
  rw [Set.mem_singleton_iff] at hB
  simpa [hB] using hA

theorem FiniteJRectification.union {n j : ℕ} {A B : Set (Space n)}
    (hA : FiniteJRectification A j) (hB : FiniteJRectification B j) :
    FiniteJRectification (A ∪ B) j := by
  obtain ⟨T, hTf, hTrect, hAT⟩ := hA
  obtain ⟨U, hUf, hUrect, hBU⟩ := hB
  refine ⟨T ∪ U, hTf.union hUf, ?_, ?_⟩
  · intro C hC
    rcases hC with hC | hC
    · exact hTrect C hC
    · exact hUrect C hC
  · rw [hAT, hBU, sUnion_union]

/-- Finite exact rectification of a curve on the intervals determined by breakpoints. -/
theorem finiteJRectification_curve_of_breakpoint_pieces
    {n : ℕ} (F : Finset ℝ) {γ : ℝ → Space n} {a b : ℝ} (hab : a < b)
    (hF : ∀ z ∈ F, a < z ∧ z < b)
    (hpieces : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
      FiniteJRectification (γ '' Ioo x y) 1) :
    FiniteJRectification (γ '' Ioo a b) 1 := by
  classical
  induction F using Finset.strongInduction generalizing a b with
  | H F ih =>
      by_cases h0 : F.Nonempty
      · obtain ⟨z, hzF⟩ := h0
        have hzab := hF z hzF
        let FL := F.filter (fun w => w < z)
        let FR := F.filter (fun w => z < w)
        have hFLss : FL ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp [FL]⟩
        have hFRss : FR ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp [FR]⟩
        have hFL : ∀ w ∈ FL, a < w ∧ w < z := by
          intro w hw
          have hw' := Finset.mem_filter.mp hw
          exact ⟨(hF w hw'.1).1, hw'.2⟩
        have hFR : ∀ w ∈ FR, z < w ∧ w < b := by
          intro w hw
          have hw' := Finset.mem_filter.mp hw
          exact ⟨hw'.2, (hF w hw'.1).2⟩
        have hpL : ∀ x y : ℝ, a ≤ x → x < y → y ≤ z →
            (∀ w ∈ FL, ¬ (x < w ∧ w < y)) →
            FiniteJRectification (γ '' Ioo x y) 1 := by
          intro x y hax hxy hyz havoid
          apply hpieces x y hax hxy (hyz.trans hzab.2.le)
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hwy.2.trans_le hyz⟩) hwy
        have hpR : ∀ x y : ℝ, z ≤ x → x < y → y ≤ b →
            (∀ w ∈ FR, ¬ (x < w ∧ w < y)) →
            FiniteJRectification (γ '' Ioo x y) 1 := by
          intro x y hzx hxy hyb havoid
          apply hpieces x y (hzab.1.le.trans hzx) hxy hyb
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hzx.trans_lt hwy.1⟩) hwy
        have hL := ih FL hFLss hzab.1 hFL hpL
        have hR := ih FR hFRss hzab.2 hFR hpR
        have hpoint : FiniteJRectification (γ '' ({z} : Set ℝ)) 1 := by
          rw [Set.image_singleton]
          exact FiniteJRectification.of_isJRectifiable
            (OneDim.isJRectifiable_singleton_one (γ z))
        have hset : γ '' Ioo a b =
            (γ '' Ioo a z ∪ γ '' ({z} : Set ℝ)) ∪ γ '' Ioo z b := by
          ext q
          constructor
          · rintro ⟨t, ht, rfl⟩
            rcases lt_trichotomy t z with htz | hteq | hzt
            · exact Or.inl (Or.inl ⟨t, ⟨ht.1, htz⟩, rfl⟩)
            · subst t
              exact Or.inl (Or.inr ⟨z, Set.mem_singleton z, rfl⟩)
            · exact Or.inr ⟨t, ⟨hzt, ht.2⟩, rfl⟩
          · rintro ((⟨t, ⟨hat, htz⟩, rfl⟩ | ⟨t, ht, rfl⟩) |
              ⟨t, ⟨hzt, htb⟩, rfl⟩)
            · exact ⟨t, ⟨hat, htz.trans hzab.2⟩, rfl⟩
            · rw [Set.mem_singleton_iff.mp ht]
              exact ⟨z, hzab, rfl⟩
            · exact ⟨t, ⟨hzab.1.trans hzt, htb⟩, rfl⟩
        rw [hset]
        exact (hL.union hpoint).union hR
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hpieces
        exact hpieces a b le_rfl hab le_rfl (by simp)

/-- The bounded definable curve theorem, with its finite exact Lipschitz cover exposed. -/
theorem finiteJRectification_curve_of_definable_coordinates
    (S : OMinStructure) {n : ℕ} {γ : ℝ → Space n}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hγC : ∀ t ∈ Ioo a b, ∀ i, |γ t i| ≤ C) :
    FiniteJRectification (γ '' Ioo a b) 1 := by
  classical
  choose F hF hregular using fun i => exists_breakpoints S (hγdef i) hab
  let G : Finset ℝ := Finset.univ.biUnion F
  have hG : ∀ z ∈ G, a < z ∧ z < b := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
    exact hF i z hzi
  apply finiteJRectification_curve_of_breakpoint_pieces G hab hG
  intro x y hax hxy hyb havoid
  have hbound : ∀ t ∈ Ioo x y, ∀ i, |γ t i| ≤ C := by
    intro t ht i
    exact hγC t ⟨hax.trans_lt ht.1, ht.2.trans_le hyb⟩ i
  have hreg (i : Fin n) := (hregular i x y hax hxy hyb (fun z hz => by
    exact havoid z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩))).2
  have hex (i : Fin n) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      MonotoneOn (fun t => σ * γ t i) (Ioo x y) := by
    rcases hreg i with hconst | hmono | hanti
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro u hu v hv huv
      simp only [one_mul]
      exact le_of_eq (hconst u hu v hv)
    · exact ⟨1, Or.inl rfl, by simpa using hmono.monotoneOn⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro u hu v hv huv
      simp only [neg_mul, one_mul]
      exact neg_le_neg (hanti.antitoneOn hu hv huv)
  choose σ hσ hmono using hex
  exact FiniteJRectification.of_isJRectifiable
    (OneDim.isJRectifiable_curve_of_signed_monotone hC hσ hmono hbound)

/-- Every bounded definable curve has a finite exact one-dimensional Lipschitz rectification. -/
theorem finiteJRectification_curve_bounded
    (S : OMinStructure) {n : ℕ} {γ : ℝ → Space n}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    FiniteJRectification (γ '' Ioo a b) 1 := by
  obtain ⟨C, hC, hγC⟩ := OneDim.exists_abs_bound_of_curve_isBounded hbdd
  exact finiteJRectification_curve_of_definable_coordinates S hγdef hab hC hγC


/-- A point in the vertical band determined by the last two coordinates of `q`. -/
def bandPoint {m : ℕ} (q : Space (m + 2)) (s : ℝ) : Space (m + 1) :=
  snocPt (init (init q)) ((1 - s) * lastCoord (init q) + s * lastCoord q)

/-- Domain of the surface parametrization induced by a curve parametrization. -/
def bandLiftDomain (B : Set (Space 1)) : Set (Space 2) :=
  {u | OneDim.oneReal (u 0) ∈ B ∧ u 1 ∈ Ioo (0 : ℝ) 1}

/-- Lift a curve parametrization to a parametrization of its vertical band. -/
def bandLift {m : ℕ} (Γ : Space 1 → Space (m + 2)) (u : Space 2) : Space (m + 1) :=
  bandPoint (Γ (OneDim.oneReal (u 0))) (u 1)

/-- The vertical band over a subset of the augmented curve. -/
def curveBand {m : ℕ} (A : Set (Space (m + 2))) : Set (Space (m + 1)) :=
  {p | ∃ q ∈ A, ∃ s ∈ Ioo (0 : ℝ) 1, bandPoint q s = p}

@[simp] theorem init_bandPoint {m : ℕ} (q : Space (m + 2)) (s : ℝ) :
    init (bandPoint q s) = init (init q) := by
  simp [bandPoint]

@[simp] theorem lastCoord_bandPoint {m : ℕ} (q : Space (m + 2)) (s : ℝ) :
    lastCoord (bandPoint q s) = (1 - s) * lastCoord (init q) + s * lastCoord q := by
  simp [bandPoint]

theorem bandLift_image {m : ℕ} (Γ : Space 1 → Space (m + 2)) (B : Set (Space 1)) :
    bandLift Γ '' bandLiftDomain B = curveBand (Γ '' B) := by
  ext p
  constructor
  · rintro ⟨u, ⟨huB, hus⟩, rfl⟩
    exact ⟨Γ (OneDim.oneReal (u 0)), ⟨OneDim.oneReal (u 0), huB, rfl⟩, u 1, hus, rfl⟩
  · rintro ⟨q, ⟨v, hvB, rfl⟩, s, hs, rfl⟩
    let u : Space 2 := ![v 0, s]
    have hv : OneDim.oneReal (v 0) = v := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    refine ⟨u, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · change OneDim.oneReal (v 0) ∈ B
        rwa [hv]
      · exact hs
    · change bandPoint (Γ (OneDim.oneReal (v 0))) s = bandPoint (Γ v) s
      rw [hv]

theorem lipschitzOneReal_eval_zero :
    LipschitzWith 1 (fun u : Space 2 => OneDim.oneReal (u 0)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [NNReal.coe_one, one_mul]
  change dist (OneDim.oneReal (u 0)) (OneDim.oneReal (v 0)) ≤ dist u v
  rw [show dist (OneDim.oneReal (u 0)) (OneDim.oneReal (v 0)) = dist (u 0) (v 0) by
    exact dist_pi_const _ _]
  exact dist_le_pi_dist u v 0

theorem isBounded_bandLiftDomain {B : Set (Space 1)} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (bandLiftDomain B) := by
  have heval : LipschitzWith 1 (fun v : Space 1 => v 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa using dist_le_pi_dist v w (0 : Fin 1)
  have hzero : (fun u : Space 2 => u 0) '' bandLiftDomain B =
      (fun v : Space 1 => v 0) '' B := by
    ext r
    constructor
    · rintro ⟨u, ⟨huB, -⟩, rfl⟩
      exact ⟨OneDim.oneReal (u 0), huB, rfl⟩
    · rintro ⟨v, hvB, rfl⟩
      let u : Space 2 := ![v 0, (1 : ℝ) / 2]
      have hv : OneDim.oneReal (v 0) = v := by
        funext i
        rw [Subsingleton.elim i 0]
        rfl
      refine ⟨u, ⟨?_, by norm_num [u]⟩, rfl⟩
      change OneDim.oneReal (v 0) ∈ B
      rwa [hv]
  apply Bornology.forall_isBounded_image_eval_iff.1
  intro i
  fin_cases i
  · change Bornology.IsBounded ((fun u : Space 2 => u 0) '' bandLiftDomain B)
    rw [hzero]
    exact heval.isBounded_image hB
  · apply (Metric.isBounded_Ioo (0 : ℝ) 1).subset
    rintro r ⟨u, hu, rfl⟩
    exact hu.2



lemma exists_coord_bound_of_isBounded {n : ℕ} {A : Set (Space n)}
    (hA : Bornology.IsBounded A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ i, |p i| ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨p₀, hp₀⟩ := hAne
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Space n)).mp hA with ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have hp : p₀ ∈ Metric.closedBall 0 C := hC hp₀
    exact dist_nonneg.trans hp
  refine ⟨C, hC0, fun p hp i => ?_⟩
  have hd : dist p 0 ≤ C := hC hp
  have hi := (dist_le_pi_dist p 0 i).trans hd
  simpa [Real.dist_eq] using hi

lemma isBounded_curve_of_coord_bound {n : ℕ} {γ : ℝ → Space n} {I : Set ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hγ : ∀ t ∈ I, ∀ i, |γ t i| ≤ C) :
    Bornology.IsBounded (γ '' I) := by
  apply (Metric.isBounded_closedBall (x := (0 : Space n)) (r := C)).subset
  rintro p ⟨t, ht, rfl⟩
  rw [Metric.mem_closedBall]
  apply (dist_pi_le_iff hC).2
  intro i
  simpa [Real.dist_eq] using hγ t ht i

/-- The lifted surface parametrization is Lipschitz whenever the curve parametrization is
Lipschitz and the augmented curve is bounded. -/
theorem lipschitzOnWith_bandLift {m : ℕ} {Γ : Space 1 → Space (m + 2)}
    {B : Set (Space 1)} {K : NNReal} {C : ℝ}
    (hΓ : LipschitzOnWith K Γ B) (hC : 0 ≤ C)
    (hbound : ∀ u ∈ bandLiftDomain B, ∀ i, |Γ (OneDim.oneReal (u 0)) i| ≤ C) :
    LipschitzOnWith (3 * K + Real.toNNReal (2 * C) + 1) (bandLift Γ)
      (bandLiftDomain B) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  have hsource := lipschitzOneReal_eval_zero.dist_le_mul u v
  simp only [NNReal.coe_one, one_mul] at hsource
  have hcurve : dist (Γ (OneDim.oneReal (u 0))) (Γ (OneDim.oneReal (v 0))) ≤
      (K : ℝ) * dist u v := by
    calc
      _ ≤ (K : ℝ) * dist (OneDim.oneReal (u 0)) (OneDim.oneReal (v 0)) :=
        hΓ.dist_le_mul _ hu.1 _ hv.1
      _ ≤ (K : ℝ) * dist u v := by gcongr
  have hcoord (i : Fin (m + 2)) :
      dist (Γ (OneDim.oneReal (u 0)) i) (Γ (OneDim.oneReal (v 0)) i) ≤
        (K : ℝ) * dist u v :=
    (dist_le_pi_dist _ _ i).trans hcurve
  have hlast0 : dist ((1 - u 1) * lastCoord (init (Γ (OneDim.oneReal (u 0)))) +
        u 1 * lastCoord (Γ (OneDim.oneReal (u 0))))
      ((1 - v 1) * lastCoord (init (Γ (OneDim.oneReal (v 0)))) +
        v 1 * lastCoord (Γ (OneDim.oneReal (v 0)))) ≤
      (2 * (K : ℝ) + 2 * C) * dist u v := by
    let f := lastCoord (init (Γ (OneDim.oneReal (u 0))))
    let f' := lastCoord (init (Γ (OneDim.oneReal (v 0))))
    let g := lastCoord (Γ (OneDim.oneReal (u 0)))
    let g' := lastCoord (Γ (OneDim.oneReal (v 0)))
    let s := u 1
    let t := v 1
    have hff : |f - f'| ≤ (K : ℝ) * dist u v := by
      simpa only [Real.dist_eq, f, f', lastCoord, init] using hcoord (Fin.castSucc (Fin.last m))
    have hgg : |g - g'| ≤ (K : ℝ) * dist u v := by
      simpa only [Real.dist_eq, g, g', lastCoord] using hcoord (Fin.last (m + 1))
    have hst : |s - t| ≤ dist u v := by
      simpa only [Real.dist_eq, s, t] using dist_le_pi_dist u v (1 : Fin 2)
    have hfC : |f| ≤ C := hbound u hu (Fin.castSucc (Fin.last m))
    have hgC : |g| ≤ C := hbound u hu (Fin.last (m + 1))
    have hs : 0 < s ∧ s < 1 := hu.2
    have ht : 0 < t ∧ t < 1 := hv.2
    have hs0 : 0 ≤ s := hs.1.le
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; linarith [ht.2]
    have h1t : |1 - t| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
      linarith [ht.1]
    have hid : ((1 - s) * f + s * g) - ((1 - t) * f' + t * g') =
        (t - s) * f + (1 - t) * (f - f') + (s - t) * g + t * (g - g') := by ring
    have hb1 : |(t - s) * f| ≤ dist u v * C := by
      rw [abs_mul]
      have hts : |t - s| ≤ dist u v := by simpa [abs_sub_comm] using hst
      exact mul_le_mul hts hfC (abs_nonneg _) dist_nonneg
    have hb2 : |(1 - t) * (f - f')| ≤ 1 * ((K : ℝ) * dist u v) := by
      rw [abs_mul]
      exact mul_le_mul h1t hff (abs_nonneg _) (by positivity)
    have hb3 : |(s - t) * g| ≤ dist u v * C := by
      rw [abs_mul]
      exact mul_le_mul hst hgC (abs_nonneg _) dist_nonneg
    have hb4 : |t * (g - g')| ≤ 1 * ((K : ℝ) * dist u v) := by
      rw [abs_mul]
      exact mul_le_mul ht1 hgg (abs_nonneg _) (by positivity)
    change |(1 - s) * f + s * g - ((1 - t) * f' + t * g')| ≤ _
    rw [hid]
    calc
      _ ≤ |(t - s) * f| + |(1 - t) * (f - f')| + |(s - t) * g| +
          |t * (g - g')| := by
        have h1 := abs_add_le ((t - s) * f) ((1 - t) * (f - f'))
        have h2 := abs_add_le ((t - s) * f + (1 - t) * (f - f')) ((s - t) * g)
        have h3 := abs_add_le ((t - s) * f + (1 - t) * (f - f') + (s - t) * g)
          (t * (g - g'))
        linarith
      _ ≤ (dist u v * C + 1 * ((K : ℝ) * dist u v)) + dist u v * C +
          1 * ((K : ℝ) * dist u v) :=
        add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4
      _ = (2 * (K : ℝ) + 2 * C) * dist u v := by ring
  rw [show ((3 * K + Real.toNNReal (2 * C) + 1 : NNReal) : ℝ) =
      3 * (K : ℝ) + 2 * C + 1 by simp [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * C)]]
  apply (dist_pi_le_iff (by positivity : 0 ≤ (3 * (K : ℝ) + 2 * C + 1) * dist u v)).2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change dist (lastCoord (bandLift Γ u)) (lastCoord (bandLift Γ v)) ≤ _
    simp only [bandLift, lastCoord_bandPoint]
    exact hlast0.trans (by
      have hδ : 0 ≤ dist u v := dist_nonneg
      nlinarith [show 0 ≤ (K : ℝ) from K.coe_nonneg])
  · change dist (init (bandLift Γ u) j) (init (bandLift Γ v) j) ≤ _
    simp only [bandLift, init_bandPoint]
    change dist (Γ (OneDim.oneReal (u 0)) (Fin.castSucc (Fin.castSucc j)))
      (Γ (OneDim.oneReal (v 0)) (Fin.castSucc (Fin.castSucc j))) ≤ _
    exact (hcoord (Fin.castSucc (Fin.castSucc j))).trans (by
      have hδ : 0 ≤ dist u v := dist_nonneg
      nlinarith [show 0 ≤ (K : ℝ) from K.coe_nonneg, hC])


/-- A one-dimensional Lipschitz piece of the augmented curve gives a two-dimensional
Lipschitz piece of its vertical band. -/
theorem isJRectifiable_curveBand_of_piece {m : ℕ} {A : Set (Space (m + 2))}
    (hA : IsJRectifiable A 1) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ q ∈ A, ∀ i, |q i| ≤ C) : IsJRectifiable (curveBand A) 2 := by
  obtain ⟨B, K, Γ, hB, hΓ, himage⟩ := hA
  refine ⟨bandLiftDomain B, 3 * K + Real.toNNReal (2 * C) + 1, bandLift Γ,
    isBounded_bandLiftDomain hB, ?_, ?_⟩
  · apply lipschitzOnWith_bandLift hΓ hC
    intro u hu i
    apply hbound
    rw [← himage]
    exact ⟨OneDim.oneReal (u 0), hu.1, rfl⟩
  · rw [bandLift_image, himage]

/-- Finite exact one-dimensional rectification of an augmented curve lifts to finite exact
two-dimensional rectification of its vertical band. -/
theorem finiteJRectification_curveBand {m : ℕ} {Q : Set (Space (m + 2))}
    (hQ : FiniteJRectification Q 1) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ q ∈ Q, ∀ i, |q i| ≤ C) : FiniteJRectification (curveBand Q) 2 := by
  obtain ⟨T, hTf, hTrect, hQT⟩ := hQ
  refine ⟨curveBand '' T, hTf.image _, ?_, ?_⟩
  · rintro A' ⟨A, hAT, rfl⟩
    apply isJRectifiable_curveBand_of_piece (hTrect A hAT) hC
    intro q hq i
    exact hbound q (by rw [hQT]; exact ⟨A, hAT, hq⟩) i
  · rw [hQT]
    ext p
    constructor
    · rintro ⟨q, ⟨A, hAT, hqA⟩, s, hs, rfl⟩
      exact ⟨curveBand A, ⟨A, hAT, rfl⟩, q, hqA, s, hs, rfl⟩
    · rintro ⟨B, ⟨A, hAT, rfl⟩, q, hqA, s, hs, rfl⟩
      exact ⟨q, ⟨A, hAT, hqA⟩, s, hs, rfl⟩

/-- A bounded definable augmented curve has a finite exact two-dimensional Lipschitz
rectification of its vertical band. -/
theorem finiteJRectification_curveBand_of_definable_coordinates
    (S : OMinStructure) {m : ℕ} {γ : ℝ → Space (m + 2)}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    FiniteJRectification (curveBand (γ '' Ioo a b)) 2 := by
  obtain ⟨C, hC, hγC⟩ := OneDim.exists_abs_bound_of_curve_isBounded hbdd
  exact finiteJRectification_curveBand
    (finiteJRectification_curve_of_definable_coordinates S hγdef hab hC hγC) hC
    (by rintro q ⟨t, ht, rfl⟩ i; exact hγC t ht i)

/-- The vertical band over a bounded definable curve in `Space (m+2)` is
`(H^2,2)`-rectifiable in `Space (m+1)`. -/
theorem isHJRctifiable_curveBand_of_definable_coordinates
    (S : OMinStructure) {m : ℕ} {γ : ℝ → Space (m + 2)}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    IsHJRctifiable (curveBand (γ '' Ioo a b)) 2 := by
  obtain ⟨C, hC, hγC⟩ := OneDim.exists_abs_bound_of_curve_isBounded hbdd
  exact (finiteJRectification_curveBand
    (finiteJRectification_curve_of_definable_coordinates S hγdef hab hC hγC) hC
    (by rintro q ⟨t, ht, rfl⟩ i; exact hγC t ht i)).isHJRctifiable


/-- A cell-shaped band between two real-valued functions. -/
def realBand {m : ℕ} (X : Set (Space m)) (f g : Space m → ℝ) : Set (Space (m + 1)) :=
  {p | init p ∈ X ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p)}

/-- On `I`, `γ` records a point of `X` and the two endpoint values, and meets every base fibre. -/
def IsAugmentedCurveOn {m : ℕ} (γ : ℝ → Space (m + 2)) (I : Set ℝ)
    (X : Set (Space m)) (f g : Space m → ℝ) : Prop :=
  (∀ t ∈ I, init (init (γ t)) ∈ X ∧
      lastCoord (init (γ t)) = f (init (init (γ t))) ∧
      lastCoord (γ t) = g (init (init (γ t)))) ∧
    ∀ x ∈ X, ∃ t ∈ I, init (init (γ t)) = x

theorem curveBand_eq_realBand {m : ℕ} {γ : ℝ → Space (m + 2)} {I : Set ℝ}
    {X : Set (Space m)} {f g : Space m → ℝ} (hγ : IsAugmentedCurveOn γ I X f g)
    (hfg : ∀ x ∈ X, f x < g x) : curveBand (γ '' I) = realBand X f g := by
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, s, hs, rfl⟩
    obtain ⟨hx, hfq, hgq⟩ := hγ.1 t ht
    let x := init (init (γ t))
    have hlt : f x < g x := hfg x hx
    have hlo : f x < (1 - s) * f x + s * g x := by
      have hprod : 0 < s * (g x - f x) := mul_pos hs.1 (sub_pos.mpr hlt)
      nlinarith
    have hhi : (1 - s) * f x + s * g x < g x := by
      have hprod : 0 < (1 - s) * (g x - f x) :=
        mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hlt)
      nlinarith
    simp only [realBand, Set.mem_setOf_eq, init_bandPoint, lastCoord_bandPoint]
    rw [hfq, hgq]
    exact ⟨hx, hlo, hhi⟩
  · intro hp
    change init p ∈ X ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p) at hp
    let x := init p
    have hx : x = init p := rfl
    have hpX : x ∈ X := hp.1
    obtain ⟨t, ht, hbase⟩ := hγ.2 x hpX
    obtain ⟨hx', hfq, hgq⟩ := hγ.1 t ht
    let s := (lastCoord p - f x) / (g x - f x)
    have hlt : f x < g x := hfg x hpX
    have hΔ : 0 < g x - f x := sub_pos.mpr hlt
    have hs : s ∈ Ioo (0 : ℝ) 1 := by
      have hpflow : f x < lastCoord p := hp.2.1
      have hpg : lastCoord p < g x := hp.2.2
      exact ⟨div_pos (sub_pos.mpr hpflow) hΔ, (div_lt_one hΔ).mpr (sub_lt_sub_right hpg _)⟩
    refine ⟨γ t, ⟨t, ht, rfl⟩, s, hs, ?_⟩
    have hbaseq : init (init (γ t)) = x := hbase
    have hlast : (1 - s) * f x + s * g x = lastCoord p := by
      dsimp [s]
      field_simp [ne_of_gt hΔ]
      <;> ring
    rw [← snocPt_init_lastCoord p]
    change snocPt (init (init (γ t)))
      ((1 - s) * lastCoord (init (γ t)) + s * lastCoord (γ t)) =
        snocPt (init p) (lastCoord p)
    rw [hbaseq, hfq, hgq, hbase, hlast, hx]

lemma isBounded_augmentedCurve_of_realBand {m : ℕ} {γ : ℝ → Space (m + 2)}
    {I : Set ℝ} {X : Set (Space m)} {f g : Space m → ℝ}
    (hγ : IsAugmentedCurveOn γ I X f g) (hfg : ∀ x ∈ X, f x < g x)
    (hbdd : Bornology.IsBounded (realBand X f g)) : Bornology.IsBounded (γ '' I) := by
  obtain ⟨M, hM0, hM⟩ := exists_coord_bound_of_isBounded hbdd
  apply isBounded_curve_of_coord_bound (C := 2 * M) (by positivity)
  intro t ht i
  obtain ⟨hx, hfq, hgq⟩ := hγ.1 t ht
  let x := init (init (γ t))
  let y₁ := f x + (g x - f x) / 4
  let y₂ := f x + 3 * (g x - f x) / 4
  have hlt : f x < g x := hfg x hx
  have hy₁ : snocPt x y₁ ∈ realBand X f g := by
    simp only [realBand, Set.mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
    refine ⟨hx, ?_, ?_⟩ <;> dsimp [y₁, x]
    · nlinarith [mul_pos (show (0 : ℝ) < 1 / 4 by norm_num) (sub_pos.mpr hlt)]
    · nlinarith [mul_pos (show (0 : ℝ) < 3 / 4 by norm_num) (sub_pos.mpr hlt)]
  have hy₂ : snocPt x y₂ ∈ realBand X f g := by
    simp only [realBand, Set.mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
    refine ⟨hx, ?_, ?_⟩ <;> dsimp [y₂, x]
    · nlinarith [mul_pos (show (0 : ℝ) < 3 / 4 by norm_num) (sub_pos.mpr hlt)]
    · nlinarith [mul_pos (show (0 : ℝ) < 1 / 4 by norm_num) (sub_pos.mpr hlt)]
  have hyb1 : |y₁| ≤ M := by
    simpa [snocPt] using hM (snocPt x y₁) hy₁ (Fin.last m)
  have hyb2 : |y₂| ≤ M := by
    simpa [snocPt] using hM (snocPt x y₂) hy₂ (Fin.last m)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change |lastCoord (γ t)| ≤ 2 * M
    rw [hgq]
    change |g x| ≤ 2 * M
    rw [show g x = (3 * y₂ - y₁) / 2 by dsimp [y₁, y₂]; ring]
    have h1 := abs_le.mp hyb1
    have h2 := abs_le.mp hyb2
    apply abs_le.mpr
    constructor <;> nlinarith
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · change |lastCoord (init (γ t))| ≤ 2 * M
      rw [hfq]
      change |f x| ≤ 2 * M
      rw [show f x = (3 * y₁ - y₂) / 2 by dsimp [y₁, y₂]; ring]
      have h1 := abs_le.mp hyb1
      have h2 := abs_le.mp hyb2
      apply abs_le.mpr
      constructor <;> nlinarith
    · let y := f x + (g x - f x) / 2
      have hy : snocPt x y ∈ realBand X f g := by
        simp only [realBand, Set.mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
        refine ⟨hx, ?_, ?_⟩ <;> dsimp [y, x]
        · nlinarith [sub_pos.mpr hlt]
        · nlinarith [sub_pos.mpr hlt]
      have hb := hM (snocPt x y) hy (Fin.castSucc k)
      change |x k| ≤ 2 * M
      have hb' : |x k| ≤ M := by simpa [snocPt] using hb
      exact hb'.trans (by linarith)



/-- A cell-shaped band between two `EReal`-valued functions. -/
def erealBand {m : ℕ} (X : Set (Space m)) (F G : Space m → EReal) : Set (Space (m + 1)) :=
  {p | init p ∈ X ∧ F (init p) < (lastCoord p : EReal) ∧
    (lastCoord p : EReal) < G (init p)}

lemma finite_endpoints_of_bounded_erealBand {m : ℕ} {X : Set (Space m)}
    {F G : Space m → EReal} (hfg : ∀ x ∈ X, F x < G x)
    (hbdd : Bornology.IsBounded (erealBand X F G)) :
    ∀ x ∈ X, F x ≠ ⊤ ∧ F x ≠ ⊥ ∧ G x ≠ ⊤ ∧ G x ≠ ⊥ := by
  have heval : LipschitzWith 1 (fun p : Space (m + 1) => lastCoord p) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa [lastCoord] using dist_le_pi_dist p q (Fin.last m)
  have hlast : Bornology.IsBounded (lastCoord '' erealBand X F G) :=
    heval.isBounded_image hbdd
  intro x hx
  have hlt := hfg x hx
  have hFt : F x ≠ ⊤ := by
    intro h
    rw [h] at hlt
    simp at hlt
  have hGb : G x ≠ ⊥ := by
    intro h
    rw [h] at hlt
    simp at hlt
  have hFb : F x ≠ ⊥ := by
    intro hFb
    have hGpos : (⊥ : EReal) < G x := by simpa [hFb] using hlt
    rcases hlast.bddBelow with ⟨r, hr⟩
    have hmin : (⊥ : EReal) < min (((r - 1 : ℝ) : EReal)) (G x) :=
      lt_min (by simpa using EReal.bot_lt_coe (r - 1)) hGpos
    obtain ⟨t, ht0, htm⟩ := EReal.exists_between_coe_real hmin
    have htG : (t : EReal) < G x := htm.trans_le (min_le_right _ _)
    have htr : t < r - 1 := by
      have h := htm.trans_le (min_le_left _ _)
      exact_mod_cast h
    have hp : snocPt x t ∈ erealBand X F G := by
      simp only [erealBand, Set.mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
      exact ⟨hx, by simpa [hFb] using ht0, htG⟩
    have hge : r ≤ t := by
      have h := hr (show lastCoord (snocPt x t) ∈ lastCoord '' erealBand X F G from
        ⟨snocPt x t, hp, rfl⟩)
      simpa using h
    linarith
  have hGt : G x ≠ ⊤ := by
    intro hGt
    have hFneg : F x < (⊤ : EReal) := by simpa [hGt] using hlt
    rcases hlast.bddAbove with ⟨r, hr⟩
    have hmax : max (((r + 1 : ℝ) : EReal)) (F x) < (⊤ : EReal) :=
      max_lt (by simpa using EReal.coe_lt_top (r + 1)) hFneg
    obtain ⟨t, hmt, ht0⟩ := EReal.exists_between_coe_real hmax
    have hFt' : F x < (t : EReal) := (le_max_right _ _).trans_lt hmt
    have hrt : r + 1 < t := by
      have h := (le_max_left _ _).trans_lt hmt
      exact_mod_cast h
    have hp : snocPt x t ∈ erealBand X F G := by
      simp only [erealBand, Set.mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
      exact ⟨hx, hFt', by simpa [hGt] using ht0⟩
    have hle : t ≤ r := by
      have h := hr (show lastCoord (snocPt x t) ∈ lastCoord '' erealBand X F G from
        ⟨snocPt x t, hp, rfl⟩)
      simpa using h
    linarith
  exact ⟨hFt, hFb, hGt, hGb⟩


/-- A definable augmented curve for two real-valued definable functions over a one-cell. -/
theorem exists_augmentedCurve_of_base_index_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {f g : Space m → ℝ}
    (hfd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = f (init p)})
    (hgd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = g (init p)}) :
    ∃ γ : ℝ → Space (m + 2), IsAugmentedCurveOn γ (Ioo (-1 : ℝ) 1) X f g ∧
      ∀ i, S.Definable 2 (graphF (fun t => γ t i)) := by
  classical
  obtain ⟨φ, hφ, hmaps, hsurj⟩ := IsCell.exists_dmapOn_chart (S := S) hX
  let D : Set (Space 1) := {v : Space 1 | -1 < v 0 ∧ v 0 < 1}
  let κ : Space 1 → Space 1 := fun v _ => ccKinv (v 0)
  let Φ : Space 1 → Space m := fun v => φ (κ v)
  have hκ : DMapOn S D κ := dmapOn_ccKinv
  have hΦ : DMapOn S D Φ := definableMap_comp S hκ hφ (fun v hv => Set.mem_univ _)
  have hD : S.Definable 1 D := definable_of_DMapOn S hκ
  have hXdef : S.Definable m X := IsCell.definable S hX
  have hgext : S.Definable (m + 1) (graphOn (extendReal X g)) :=
    definable_graphOn_extendReal hXdef ((dRealOn_iff (S := S)).mpr hgd)
  let ΨX : Space m → Space (m + 2) := fun x =>
    snocPt (snocPt x (f x)) (extendReal X g x)
  have hfmap : DMapOn S X (fun x => snocPt x (f x)) :=
    dmapOn_snocPt_graph hXdef hfd
  have hΨX : DMapOn S X ΨX := definable_snocPtPair hfmap hgext
  let Ψ : Space 1 → Space (m + 2) := fun v => ΨX (Φ v)
  have hΨ : DMapOn S D Ψ := definableMap_comp S hΦ hΨX (fun v hv => hmaps (κ v))
  let γ : ℝ → Space (m + 2) := fun t i =>
    OneDim.scalarExtension D (fun v => Ψ v i) t
  have hγ_apply {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : γ t = Ψ (OneDim.oneReal t) := by
    funext i
    exact extendReal_of_mem (show OneDim.oneReal t ∈ D from ht)
  refine ⟨γ, ?_, ?_⟩
  · constructor
    · intro t ht
      rw [hγ_apply ht]
      have hx : Φ (OneDim.oneReal t) ∈ X := hmaps (κ (OneDim.oneReal t))
      simp [Ψ, ΨX, extendReal_of_mem hx, hx]
    · intro x hx
      obtain ⟨u, rfl⟩ := hsurj x hx
      let t : ℝ := ccK (u 0)
      have ht : t ∈ Ioo (-1 : ℝ) 1 := by simpa [t] using ccK_mem (u 0)
      refine ⟨t, ht, ?_⟩
      rw [hγ_apply ht]
      simp [Ψ, ΨX, Φ, κ, t, OneDim.oneReal]
      congr 1
      funext i
      rw [Subsingleton.elim i 0, ccKinv_ccK]
  · intro i
    change S.Definable 2 (graphF (OneDim.scalarExtension D (fun v => Ψ v i)))
    rw [OneDim.graphF_scalarExtension]
    have hi : DMapOn S D (fun v : Space 1 => (fun _ : Fin 1 => Ψ v i)) :=
      definableMap_comp S hΨ (dmapOn_coord S i) (fun v hv => Set.mem_univ _)
    exact definable_graphOn_extendReal hD (OneDim.dRealOn_of_dmapOn_spaceOne hi)


/-- A bounded real-endpoint band over a one-cell has a finite exact two-dimensional
Lipschitz rectification. -/
theorem finiteJRectification_realBand_of_base_index_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {f g : Space m → ℝ}
    (hfd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = f (init p)})
    (hgd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = g (init p)})
    (hfg : ∀ x ∈ X, f x < g x) (hbdd : Bornology.IsBounded (realBand X f g)) :
    FiniteJRectification (realBand X f g) 2 := by
  obtain ⟨γ, hγ, hγdef⟩ := exists_augmentedCurve_of_base_index_one S hX hfd hgd
  have hbγ : Bornology.IsBounded (γ '' Ioo (-1 : ℝ) 1) :=
    isBounded_augmentedCurve_of_realBand hγ hfg hbdd
  rw [← curveBand_eq_realBand hγ hfg]
  exact finiteJRectification_curveBand_of_definable_coordinates S hγdef
    (by norm_num : (-1 : ℝ) < 1) hbγ

/-- A bounded real-endpoint band over a bounded one-cell is `(H^2,2)`-rectifiable. -/
theorem isHJRctifiable_realBand_of_base_index_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {f g : Space m → ℝ}
    (hfd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = f (init p)})
    (hgd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = g (init p)})
    (hfg : ∀ x ∈ X, f x < g x) (hbdd : Bornology.IsBounded (realBand X f g)) :
    IsHJRctifiable (realBand X f g) 2 := by
  obtain ⟨γ, hγ, hγdef⟩ := exists_augmentedCurve_of_base_index_one S hX hfd hgd
  have hbγ : Bornology.IsBounded (γ '' Ioo (-1 : ℝ) 1) :=
    isBounded_augmentedCurve_of_realBand hγ hfg hbdd
  rw [← curveBand_eq_realBand hγ hfg]
  exact isHJRctifiable_curveBand_of_definable_coordinates S hγdef
    (by norm_num : (-1 : ℝ) < 1) hbγ

/-- The corresponding `IsCell.ivl` set with real-valued endpoints coerced into `EReal`. -/
theorem isHJRctifiable_ivl_real_cell_of_base_index_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {f g : Space m → ℝ}
    (hfd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = f (init p)})
    (hgd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = g (init p)})
    (hfg : ∀ x ∈ X, f x < g x)
    (hbdd : Bornology.IsBounded {p : Space (m + 1) | init p ∈ X ∧
      (f (init p) : EReal) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < (g (init p) : EReal)}) :
    IsHJRctifiable {p : Space (m + 1) | init p ∈ X ∧
      (f (init p) : EReal) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < (g (init p) : EReal)} 2 := by
  have hset : {p : Space (m + 1) | init p ∈ X ∧
      (f (init p) : EReal) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < (g (init p) : EReal)} = realBand X f g := by
    ext p
    simp only [realBand, Set.mem_ofPred_eq, EReal.coe_lt_coe_iff]
  rw [hset] at hbdd ⊢
  exact isHJRctifiable_realBand_of_base_index_one S hX hfd hgd hfg hbdd

/-- Every bounded `EReal`-endpoint band over a one-cell has a finite exact
two-dimensional Lipschitz rectification. -/
theorem finiteJRectification_erealBand_of_base_index_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {F G : Space m → EReal}
    (hFd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ F (init p) = (lastCoord p : EReal)})
    (hGd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ G (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, F x < G x) (hbdd : Bornology.IsBounded (erealBand X F G)) :
    FiniteJRectification (erealBand X F G) 2 := by
  let f : Space m → ℝ := fun x => (F x).toReal
  let g : Space m → ℝ := fun x => (G x).toReal
  have hfinite := finite_endpoints_of_bounded_erealBand hfg hbdd
  have hset : erealBand X F G = realBand X f g := by
    ext p
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite (init p) hx
      have hf : (f (init p) : EReal) = F (init p) := EReal.coe_toReal hFt hFb
      have hg : (g (init p) : EReal) = G (init p) := EReal.coe_toReal hGt hGb
      rw [← hf] at hlo
      rw [← hg] at hhi
      exact ⟨hx, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · rintro ⟨hx, hlo, hhi⟩
      obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite (init p) hx
      have hf : (f (init p) : EReal) = F (init p) := EReal.coe_toReal hFt hFb
      have hg : (g (init p) : EReal) = G (init p) := EReal.coe_toReal hGt hGb
      refine ⟨hx, ?_, ?_⟩
      · rw [← hf]
        exact_mod_cast hlo
      · rw [← hg]
        exact_mod_cast hhi
  have hfd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = f (init p)} := by
    rw [show {p : Space (m + 1) | init p ∈ X ∧ lastCoord p = f (init p)} =
      {p : Space (m + 1) | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)} by
      ext p
      constructor
      · rintro ⟨hx, hval⟩
        obtain ⟨hFt, hFb, -⟩ := hfinite (init p) hx
        have hc := congrArg (fun r : ℝ => (r : EReal)) hval
        rw [show (f (init p) : EReal) = F (init p) from EReal.coe_toReal hFt hFb] at hc
        exact ⟨hx, hc.symm⟩
      · rintro ⟨hx, hval⟩
        obtain ⟨hFt, hFb, -⟩ := hfinite (init p) hx
        refine ⟨hx, ?_⟩
        have hc : (lastCoord p : EReal) = (f (init p) : EReal) := by
          rw [EReal.coe_toReal hFt hFb, hval]
        exact_mod_cast hc]
    exact hFd
  have hgd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ lastCoord p = g (init p)} := by
    rw [show {p : Space (m + 1) | init p ∈ X ∧ lastCoord p = g (init p)} =
      {p : Space (m + 1) | init p ∈ X ∧ G (init p) = (lastCoord p : EReal)} by
      ext p
      constructor
      · rintro ⟨hx, hval⟩
        obtain ⟨-, -, hGt, hGb⟩ := hfinite (init p) hx
        have hc := congrArg (fun r : ℝ => (r : EReal)) hval
        rw [show (g (init p) : EReal) = G (init p) from EReal.coe_toReal hGt hGb] at hc
        exact ⟨hx, hc.symm⟩
      · rintro ⟨hx, hval⟩
        obtain ⟨-, -, hGt, hGb⟩ := hfinite (init p) hx
        refine ⟨hx, ?_⟩
        have hc : (lastCoord p : EReal) = (g (init p) : EReal) := by
          rw [EReal.coe_toReal hGt hGb, hval]
        exact_mod_cast hc]
    exact hGd
  have hfg' : ∀ x ∈ X, f x < g x := by
    intro x hx
    obtain ⟨hFt, hFb, hGt, hGb⟩ := hfinite x hx
    have hf : (f x : EReal) = F x := EReal.coe_toReal hFt hFb
    have hg : (g x : EReal) = G x := EReal.coe_toReal hGt hGb
    have hlt := hfg x hx
    rw [← hf, ← hg] at hlt
    exact_mod_cast hlt
  rw [hset] at hbdd ⊢
  exact finiteJRectification_realBand_of_base_index_one S hX hfd hgd hfg' hbdd

/-- Every bounded `EReal`-endpoint band over a one-cell is `(H^2,2)`-rectifiable. -/
theorem isHJRctifiable_erealBand_of_base_index_one
    (S : OMinStructure) {m : ℕ} {X : Set (Space m)} (hX : IsCell S m X 1)
    {F G : Space m → EReal}
    (hFd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ F (init p) = (lastCoord p : EReal)})
    (hGd : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ X ∧ G (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, F x < G x) (hbdd : Bornology.IsBounded (erealBand X F G)) :
    IsHJRctifiable (erealBand X F G) 2 :=
  (finiteJRectification_erealBand_of_base_index_one S hX hFd hGd hfg hbdd).isHJRctifiable


end
end CountingOMinimal.TwoDim

#print axioms CountingOMinimal.TwoDim.finiteJRectification_curve_bounded
#print axioms CountingOMinimal.TwoDim.lipschitzOnWith_bandLift
#print axioms CountingOMinimal.TwoDim.isHJRctifiable_curveBand_of_definable_coordinates
#print axioms CountingOMinimal.TwoDim.isHJRctifiable_realBand_of_base_index_one
#print axioms CountingOMinimal.TwoDim.finiteJRectification_erealBand_of_base_index_one
#print axioms CountingOMinimal.TwoDim.isHJRctifiable_erealBand_of_base_index_one
