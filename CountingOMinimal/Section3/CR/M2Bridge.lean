/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Bridge: index bookkeeping for the chart

Part of the cell-preservation / `CellRefine` chain of `docs/plan.md` §5o-octies;
swarm `smxdhmcy3` member `m4` (lemmas 2 and 3).
-/
import CountingOMinimal.Section3.CellChartDefinable

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section

/-! ## 1. The inverse compression `ccEKinv : ℝ → EReal` -/

/-- The inverse of `ccEK` on `[-1,1]`: `-1 ↦ ⊥`, `1 ↦ ⊤`, `w ↦ ↑(ccKinv w)`. -/
def ccEKinv (w : ℝ) : EReal := if w = -1 then ⊥ else if w = 1 then ⊤ else ↑(ccKinv w)

theorem ccEK_ccEKinv {w : ℝ} (h1 : -1 ≤ w) (h2 : w ≤ 1) : ccEK (ccEKinv w) = w := by
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · norm_num [ccEKinv, ccEK]
  rcases eq_or_lt_of_le h2 with rfl | h2'
  · norm_num [ccEKinv, ccEK]
  · have hw1 : w ≠ -1 := by linarith
    have hw2 : w ≠ 1 := by linarith
    simp only [ccEKinv, if_neg hw1, if_neg hw2, ccEK_coe]
    exact ccK_ccKinv (abs_lt.2 ⟨h1', h2'⟩)

theorem ccEKinv_ccEK (a : EReal) : ccEKinv (ccEK a) = a := by
  rcases ereal_trichotomy a with rfl | ⟨y, rfl⟩ | rfl
  · norm_num [ccEKinv, ccEK]
  · have h1 : ccK y ≠ -1 := by have := (ccK_mem y).1; intro h; linarith
    have h2 : ccK y ≠ 1 := by have := (ccK_mem y).2; intro h; linarith
    simp only [ccEK_coe, ccEKinv, if_neg h1, if_neg h2, ccKinv_ccK]
  · norm_num [ccEKinv, ccEK]

/-- `ccEKinv` is the order isomorphism inverse to `ccEK`, on `[-1,1]`. -/
theorem ccEKinv_lt_iff {u v : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) (h3 : -1 ≤ v) (h4 : v ≤ 1) :
    ccEKinv u < ccEKinv v ↔ u < v := by
  rw [← ccEK_strictMono.lt_iff_lt, ccEK_ccEKinv h1 h2, ccEK_ccEKinv h3 h4]

theorem ccEKinv_le_iff {u v : ℝ} (h1 : -1 ≤ u) (h2 : u ≤ 1) (h3 : -1 ≤ v) (h4 : v ≤ 1) :
    ccEKinv u ≤ ccEKinv v ↔ u ≤ v := by
  rw [← ccEK_strictMono.le_iff_le, ccEK_ccEKinv h1 h2, ccEK_ccEKinv h3 h4]

theorem ccEKinv_bot_iff {w : ℝ} (h1 : -1 ≤ w) (h2 : w ≤ 1) : ccEKinv w = ⊥ ↔ w = -1 := by
  constructor
  · intro h
    have h3 := ccEK_ccEKinv h1 h2
    rw [h, ccEK_bot] at h3
    linarith
  · rintro rfl
    norm_num [ccEKinv, ccEK]

theorem ccEKinv_top_iff {w : ℝ} (h1 : -1 ≤ w) (h2 : w ≤ 1) : ccEKinv w = ⊤ ↔ w = 1 := by
  constructor
  · intro h
    have h3 := ccEK_ccEKinv h1 h2
    rw [h, ccEK_top] at h3
    linarith
  · rintro rfl
    norm_num [ccEKinv, ccEK]

theorem coe_lt_ccEKinv_iff {t : ℝ} {b : EReal} : (t : EReal) < b ↔ ccK t < ccEK b :=
  ⟨ccK_lt_ccEK_of_lt, lt_of_ccK_lt_ccEK⟩

/-- Continuity of the inverse compression on its natural interval. -/
theorem continuousOn_ccEKinv : ContinuousOn ccEKinv (Icc (-1 : ℝ) 1) := by
  have hmem : ∀ a : EReal, ccEK a ∈ Icc (-1 : ℝ) 1 :=
    fun a => ⟨(ccEK_mem a).1, (ccEK_mem a).2⟩
  set h : EReal → Icc (-1 : ℝ) 1 := fun a => ⟨ccEK a, hmem a⟩ with hh
  have hcont : Continuous h := ccEK_continuous.subtype_mk hmem
  have hbij : Function.Bijective h := by
    constructor
    · intro a b hab
      exact ccEK_injective (congrArg Subtype.val hab)
    · rintro ⟨w, hw⟩
      exact ⟨ccEKinv w, Subtype.ext (by simpa [hh] using ccEK_ccEKinv hw.1 hw.2)⟩
  have hiso : IsHomeomorph h := isHomeomorph_iff_continuous_bijective.2 ⟨hcont, hbij⟩
  obtain ⟨g, hgl, hgr, hgcont⟩ := (isHomeomorph_iff_exists_inverse.1 hiso).2
  have hEq : ∀ (w : ℝ) (hw : w ∈ Icc (-1 : ℝ) 1), ccEKinv w = g ⟨w, hw⟩ := by
    intro w hw
    have h1 : h (ccEKinv w) = (⟨w, hw⟩ : Icc (-1 : ℝ) 1) :=
      Subtype.ext (ccEK_ccEKinv hw.1 hw.2)
    rw [← h1, hgl]
  rw [continuousOn_iff_continuous_domRestrict]
  have hrest : (Icc (-1 : ℝ) 1).domRestrict ccEKinv = g := by
    funext x
    exact hEq x.1 x.2
  rw [hrest]
  exact hgcont

/-- Continuity of an `EReal`-valued map follows from continuity of its `ccEK`-image. -/
theorem continuousOn_of_continuousOn_ccEK {α : Type*} [TopologicalSpace α] {s : Set α}
    {F : α → EReal} (h : ContinuousOn (fun x => ccEK (F x)) s) : ContinuousOn F s := by
  have hmaps : MapsTo (fun x => ccEK (F x)) s (Icc (-1 : ℝ) 1) :=
    fun x _ => ⟨(ccEK_mem (F x)).1, (ccEK_mem (F x)).2⟩
  have h2 : ContinuousOn (fun x => ccEKinv (ccEK (F x))) s :=
    continuousOn_ccEKinv.comp h hmaps
  exact h2.congr (fun x _ => (ccEKinv_ccEK (F x)).symm)

/-! ## 2. The extended `Ω` at an `EReal` boundary -/

/-- `ccOmega A B ·` evaluated at an `EReal` endpoint: `A + σ̂(a)(B - A)` in `κ`-coordinates. -/
def ccOmegaE (A B : ℝ) (a : EReal) : ℝ := A + ((ccEK a + 1) / 2) * (B - A)

theorem ccOmegaE_coe (A B : ℝ) (s : ℝ) : ccOmegaE A B (s : EReal) = A + ccSig s * (B - A) := by
  simp [ccOmegaE, ccEK_coe, ccSig]

theorem ccOmegaE_bot (A B : ℝ) : ccOmegaE A B ⊥ = A := by
  simp [ccOmegaE, ccEK_bot]

theorem ccOmegaE_top (A B : ℝ) : ccOmegaE A B ⊤ = B := by
  simp [ccOmegaE, ccEK_top]

/-- The `κ`-image of `ccOmega A B s` is `ccOmegaE A B ↑s`. -/
theorem ccK_ccOmega_eq {A B : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B) (s : ℝ) :
    ccK (ccOmega A B s) = ccOmegaE A B (s : EReal) := by
  rw [ccOmegaE_coe, ccK_ccOmega hA hB hAB]

theorem ccOmegaE_mem {A B : ℝ} (hAB : A < B) (a : EReal) :
    A ≤ ccOmegaE A B a ∧ ccOmegaE A B a ≤ B := by
  have h1 := ccEK_mem a
  have h2 : (0 : ℝ) < B - A := by linarith
  constructor
  · rw [ccOmegaE]; nlinarith [h1.1]
  · rw [ccOmegaE]; nlinarith [h1.2]

theorem ccOmegaE_strictMono {A B : ℝ} (hAB : A < B) : StrictMono (ccOmegaE A B) := by
  intro a b hab
  have h := ccEK_strictMono hab
  have h2 : (0 : ℝ) < B - A := by linarith
  rw [ccOmegaE, ccOmegaE]
  nlinarith

theorem ccOmegaE_lt_iff {A B : ℝ} (hAB : A < B) {a b : EReal} :
    ccOmegaE A B a < ccOmegaE A B b ↔ a < b :=
  (ccOmegaE_strictMono hAB).lt_iff_lt

/-- `ccK` of `ccSigInv`. -/
theorem ccK_ccSigInv {w : ℝ} (h0 : 0 < w) (h1 : w < 1) : ccK (ccSigInv w) = 2 * w - 1 := by
  have h := ccSig_ccSigInv h0 h1
  unfold ccSig at h
  linarith

/-- `ccK (ccHinv A B t)` in terms of `ccK t`. -/
theorem ccK_ccHinv {A B t : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B)
    (h1 : A < ccK t) (h2 : ccK t < B) :
    ccK (ccHinv A B t) = 2 * ((ccK t - A) / (B - A)) - 1 := by
  have hBA : (0 : ℝ) < B - A := by linarith
  have hw0 : 0 < (ccK t - A) / (B - A) := div_pos (by linarith) hBA
  have hw1 : (ccK t - A) / (B - A) < 1 := by rw [div_lt_one hBA]; linarith
  simp only [ccHinv, ccK_ccSigInv hw0 hw1]

theorem ccE_lt_two_div {A B t x : ℝ} (hBA : 0 < B - A) :
    x < 2 * ((t - A) / (B - A)) - 1 ↔ A + (x + 1) / 2 * (B - A) < t := by
  have e2 : (x + 1) / 2 < (t - A) / (B - A) ↔ A + (x + 1) / 2 * (B - A) < t := by
    rw [lt_div_iff₀ hBA]
    constructor <;> intro h <;> linarith
  constructor
  · intro h; exact e2.1 (by linarith)
  · intro h; have := e2.2 h; linarith

theorem two_div_lt_ccE {A B t y : ℝ} (hBA : 0 < B - A) :
    2 * ((t - A) / (B - A)) - 1 < y ↔ t < A + (y + 1) / 2 * (B - A) := by
  have e2 : (t - A) / (B - A) < (y + 1) / 2 ↔ t < A + (y + 1) / 2 * (B - A) := by
    rw [div_lt_iff₀ hBA]
    constructor <;> intro h <;> linarith
  constructor
  · intro h; exact e2.1 (by linarith)
  · intro h; have := e2.2 h; linarith

/-- **The fibre image identity.**  The image of a vertical fibre `(a,b)` of a cell under
`ccOmega A B` is again a vertical fibre, with endpoints `ccOmegaE A B a`, `ccOmegaE A B b`
measured in `κ`-coordinates. -/
theorem mem_ccOmega_image_iff {A B : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B)
    {a b : EReal} {t : ℝ} :
    (∃ s : ℝ, a < (s : EReal) ∧ (s : EReal) < b ∧ ccOmega A B s = t) ↔
      ccOmegaE A B a < ccK t ∧ ccK t < ccOmegaE A B b := by
  have hBA : (0 : ℝ) < B - A := by linarith
  constructor
  · rintro ⟨s, h1, h2, rfl⟩
    rw [ccK_ccOmega_eq hA hB hAB s]
    exact ⟨ccOmegaE_strictMono hAB h1, ccOmegaE_strictMono hAB h2⟩
  · rintro ⟨h1, h2⟩
    have hA' := ccOmegaE_mem hAB a
    have hB' := ccOmegaE_mem hAB b
    have ht1 : A < ccK t := lt_of_le_of_lt hA'.1 h1
    have ht2 : ccK t < B := lt_of_lt_of_le h2 hB'.2
    have hkey := ccK_ccHinv hA hB hAB ht1 ht2
    have hiff : ccEK a < ccK (ccHinv A B t) ↔ ccOmegaE A B a < ccK t := by
      rw [hkey, ccOmegaE]
      exact ccE_lt_two_div hBA
    have hiff2 : ccK (ccHinv A B t) < ccEK b ↔ ccK t < ccOmegaE A B b := by
      rw [hkey, ccOmegaE]
      exact two_div_lt_ccE hBA
    exact ⟨ccHinv A B t, lt_of_ccEK_lt_ccK (hiff.2 h1),
      lt_of_ccK_lt_ccEK (hiff2.2 h2), ccOmega_ccHinv hA hB hAB ht1 ht2⟩

/-- The image of a vertical fibre under `ccOmega A B`, as a set. -/
theorem ccOmega_image_fiber {A B : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B)
    (a b : EReal) :
    ccOmega A B '' {s : ℝ | a < (s : EReal) ∧ (s : EReal) < b} =
      {t : ℝ | ccOmegaE A B a < ccK t ∧ ccK t < ccOmegaE A B b} := by
  ext t
  simp only [mem_image, mem_setOf_eq]
  exact ⟨fun ⟨s, ⟨hs1, hs2⟩, hst⟩ => (mem_ccOmega_image_iff hA hB hAB).1 ⟨s, hs1, hs2, hst⟩,
    fun h => let ⟨s, h1, h2, h3⟩ := (mem_ccOmega_image_iff hA hB hAB).2 h
      ⟨s, ⟨h1, h2⟩, h3⟩⟩

/-- `ccEKinv ∘ ccOmegaE` against a real point. -/
theorem ccEKinv_ccOmegaE_lt_iff {A B : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B)
    {a : EReal} {t : ℝ} :
    ccEKinv (ccOmegaE A B a) < (t : EReal) ↔ ccOmegaE A B a < ccK t := by
  have h1 := ccOmegaE_mem hAB a
  have h2 := ccK_mem t
  rw [← ccEKinv_ccEK (a := (t : EReal)), ccEK_coe]
  exact ccEKinv_lt_iff (le_trans hA h1.1) (le_trans h1.2 hB) h2.1.le h2.2.le

theorem ccEKinv_ccOmegaE_gt_iff {A B : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B)
    {b : EReal} {t : ℝ} :
    (t : EReal) < ccEKinv (ccOmegaE A B b) ↔ ccK t < ccOmegaE A B b := by
  have h1 := ccOmegaE_mem hAB b
  have h2 := ccK_mem t
  rw [← ccEKinv_ccEK (a := (t : EReal)), ccEK_coe]
  exact ccEKinv_lt_iff h2.1.le h2.2.le (le_trans hA h1.1) (le_trans h1.2 hB)

/-- Joint continuity of `ccOmegaE`. -/
theorem continuousOn_ccOmegaE {α : Type*} [TopologicalSpace α] {D : Set α} {A B : α → ℝ}
    {T : α → EReal} (hA : ContinuousOn A D) (hB : ContinuousOn B D) (hT : ContinuousOn T D) :
    ContinuousOn (fun x => ccOmegaE (A x) (B x) (T x)) D := by
  have hc : ContinuousOn (fun x => ccEK (T x)) D := ccEK_continuous.comp_continuousOn hT
  have h1 : ContinuousOn (fun x => (ccEK (T x) + 1) / 2) D :=
    (hc.add continuousOn_const).div_const 2
  exact hA.add (h1.mul (hB.sub hA))

end
end CountingOMinimal
open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-- `A = ccEK ∘ f`: the lower endpoint in `κ`-coordinates. -/
abbrev ivlA {m : ℕ} (f : Space m → EReal) : Space m → ℝ := fun x => ccEK (f x)

/-- `B = ccEK ∘ g`: the upper endpoint in `κ`-coordinates. -/
abbrev ivlB {m : ℕ} (g : Space m → EReal) : Space m → ℝ := fun x => ccEK (g x)

/-- The compressed chart map of an `ivl` cell over the base chart `c'`. -/
abbrev ivlPhi {m d' : ℕ} {X : Set (Space m)} (c' : CellChart m d' X) (f g : Space m → EReal) :
    Space (d' + 1) → Space (m + 1) :=
  fun u => snocPt (c'.φ (init u))
    (ccOmega (ivlA f (c'.φ (init u))) (ivlB g (c'.φ (init u))) (lastCoord u))

/-- The inverse of the compressed chart map on the strip. -/
abbrev ivlPsi {m d' : ℕ} {X : Set (Space m)} (c' : CellChart m d' X) (f g : Space m → EReal) :
    Space (m + 1) → Space (d' + 1) :=
  fun p => snocPt (c'.ψ (init p))
    (ccHinv (ivlA f (c'.φ (c'.ψ (init p)))) (ivlB g (c'.φ (c'.ψ (init p)))) (lastCoord p))

theorem ivlPhi_apply {m d' : ℕ} {X : Set (Space m)} (c' : CellChart m d' X)
    (f g : Space m → EReal) (u : Space (d' + 1)) :
    ivlPhi c' f g u = snocPt (c'.φ (init u))
      (ccOmega (ivlA f (c'.φ (init u))) (ivlB g (c'.φ (init u))) (lastCoord u)) := rfl

variable {m d' : ℕ} {X : Set (Space m)} {f g : Space m → EReal}

/-- `x ∈ c' '' Y` has a preimage `ψ' x ∈ Y`, and `φ'` inverts it. -/
theorem ivlPsi_mem {c' : CellChart m d' X} {Y : Set (Space d')}
    {x : Space m} (hx : x ∈ c'.φ '' Y) : c'.ψ x ∈ Y ∧ c'.φ (c'.ψ x) = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨by rw [c'.left]; exact hy, c'.right (c'.φ y) (c'.mapsTo (mem_univ y))⟩

/-- **Image of a `graph` source cell.** -/
theorem ivlPhi_image_graph {c' : CellChart m d' X} {Y : Set (Space d')}
    (h : Space d' → ℝ) :
    ivlPhi c' f g '' {q : Space (d' + 1) | init q ∈ Y ∧ lastCoord q = h (init q)}
      = {p : Space (m + 1) | init p ∈ c'.φ '' Y ∧
          lastCoord p = ccOmega (ivlA f (init p)) (ivlB g (init p)) (h (c'.ψ (init p)))} := by
  ext p
  constructor
  · rintro ⟨q, ⟨hqY, hq⟩, rfl⟩
    refine ⟨⟨init q, hqY, by simp only [ivlPhi, init_snocPt]⟩, ?_⟩
    simp only [ivlPhi, init_snocPt, lastCoord_snocPt]
    rw [c'.left, hq]
  · rintro ⟨hx, hlast⟩
    obtain ⟨hyY, hφy⟩ := ivlPsi_mem hx
    refine ⟨snocPt (c'.ψ (init p)) (h (c'.ψ (init p))), ⟨by simpa using hyY, by simp⟩, ?_⟩
    simp only [ivlPhi, init_snocPt, lastCoord_snocPt, hφy]
    rw [← hlast, snocPt_init_lastCoord]

/-- **Image of an `ivl` source cell.**  The vertical fibres are computed in `κ`-coordinates:
the endpoints become `ccOmegaE` (i.e. `ccEKinv`-images of them). -/
theorem ivlPhi_image_ivl {c' : CellChart m d' X} {Y : Set (Space d')}
    (hfg : ∀ x ∈ X, f x < g x) (h₁ h₂ : Space d' → EReal) :
    ivlPhi c' f g '' {q : Space (d' + 1) | init q ∈ Y ∧
        h₁ (init q) < ((lastCoord q : ℝ) : EReal) ∧ ((lastCoord q : ℝ) : EReal) < h₂ (init q)}
      = {p : Space (m + 1) | init p ∈ c'.φ '' Y ∧
          ccOmegaE (ivlA f (init p)) (ivlB g (init p)) (h₁ (c'.ψ (init p))) < ccK (lastCoord p) ∧
          ccK (lastCoord p) < ccOmegaE (ivlA f (init p)) (ivlB g (init p)) (h₂ (c'.ψ (init p)))} := by
  ext p
  constructor
  · rintro ⟨q, ⟨hqY, hq1, hq2⟩, rfl⟩
    have hX : c'.φ (init q) ∈ X := c'.mapsTo (mem_univ (init q))
    have hAB : ivlA f (c'.φ (init q)) < ivlB g (c'.φ (init q)) :=
      ccEK_strictMono (hfg _ hX)
    refine ⟨⟨init q, hqY, by simp only [ivlPhi, init_snocPt]⟩, ?_, ?_⟩
    · have key : ccK (ccOmega (ivlA f (c'.φ (init q))) (ivlB g (c'.φ (init q)))
          (lastCoord q)) = ccOmegaE (ivlA f (c'.φ (init q))) (ivlB g (c'.φ (init q)))
            (lastCoord q) := ccK_ccOmega_eq (ccEK_mem _).1 (ccEK_mem _).2 hAB (lastCoord q)
      simp only [ivlPhi, init_snocPt, lastCoord_snocPt]
      rw [key, c'.left]
      exact ccOmegaE_strictMono hAB hq1
    · have key : ccK (ccOmega (ivlA f (c'.φ (init q))) (ivlB g (c'.φ (init q)))
          (lastCoord q)) = ccOmegaE (ivlA f (c'.φ (init q))) (ivlB g (c'.φ (init q)))
            (lastCoord q) := ccK_ccOmega_eq (ccEK_mem _).1 (ccEK_mem _).2 hAB (lastCoord q)
      simp only [ivlPhi, init_snocPt, lastCoord_snocPt]
      rw [key, c'.left]
      exact ccOmegaE_strictMono hAB hq2
  · rintro ⟨hx, h1, h2⟩
    obtain ⟨hyY, hφy⟩ := ivlPsi_mem hx
    have hX : init p ∈ X := by rw [← hφy]; exact c'.mapsTo (mem_univ _)
    have hAB : ivlA f (init p) < ivlB g (init p) := ccEK_strictMono (hfg _ hX)
    obtain ⟨s, hs1, hs2, hst⟩ :=
      (mem_ccOmega_image_iff (ccEK_mem _).1 (ccEK_mem _).2 hAB).2 ⟨h1, h2⟩
    refine ⟨snocPt (c'.ψ (init p)) s, ⟨by simpa using hyY, by simpa using hs1, by simpa using hs2⟩, ?_⟩
    simp only [ivlPhi, init_snocPt, lastCoord_snocPt, hφy]
    rw [hst, snocPt_init_lastCoord]

/-! ## 3. The image of a source cell is a cell: `graph` source -/

theorem image_isCell_graph_source {c' : CellChart m d' X}
    (hdm : DMapOn S univ (ivlPhi c' f g))
    (hf : ContinuousOn f X) (hg : ContinuousOn g X) (hfg : ∀ x ∈ X, f x < g x)
    (himgs : ∀ {E : Set (Space d')} {e : ℕ}, IsCell S d' E e → ∃ e', IsCell S m (c'.φ '' E) e')
    {Y : Set (Space d')} {h : Space d' → ℝ} {e : ℕ}
    (hY : IsCell S d' Y e) (hh : ContinuousOn h Y)
    (hhdef : S.Definable (d' + 1) {q : Space (d' + 1) | init q ∈ Y ∧ lastCoord q = h (init q)}) :
    ∃ e', IsCell S (m + 1)
      (ivlPhi c' f g '' {q : Space (d' + 1) | init q ∈ Y ∧ lastCoord q = h (init q)}) e' := by
  classical
  obtain ⟨e', hY''⟩ := himgs hY
  have hsub : c'.φ '' Y ⊆ X := by
    rintro x ⟨y, -, rfl⟩
    exact c'.mapsTo (mem_univ y)
  set F : Space m → ℝ := fun x => ccOmega (ivlA f x) (ivlB g x) (h (c'.ψ x)) with hF
  have hT : ContinuousOn (fun x : Space m => h (c'.ψ x)) (c'.φ '' Y) :=
    ContinuousOn.comp hh (c'.contψ.mono hsub) (fun x hx => (ivlPsi_mem hx).1)
  have hcont : ContinuousOn F (c'.φ '' Y) :=
    ccOmega_continuousOn (ccEK_continuous.comp_continuousOn (hf.mono hsub))
      (ccEK_continuous.comp_continuousOn (hg.mono hsub)) hT
      (fun x hx => ccEK_strictMono (hfg x (hsub hx)))
      (fun x _ => (ccEK_mem _).1) (fun x _ => (ccEK_mem _).2)
  have hsrcdef : S.Definable (d' + 1) {q : Space (d' + 1) | init q ∈ Y ∧ lastCoord q = h (init q)} :=
    IsCell.definable S (IsCell.graph hY hh hhdef)
  have himgdef : S.Definable (m + 1) (ivlPhi c' f g ''
      {q : Space (d' + 1) | init q ∈ Y ∧ lastCoord q = h (init q)}) := by
    have h := definableMap_image S hsrcdef hdm
    rwa [Set.inter_univ] at h
  have hset : ivlPhi c' f g '' {q : Space (d' + 1) | init q ∈ Y ∧ lastCoord q = h (init q)}
      = {p : Space (m + 1) | init p ∈ c'.φ '' Y ∧ lastCoord p = F (init p)} :=
    ivlPhi_image_graph h
  refine ⟨e', ?_⟩
  rw [hset]
  exact IsCell.graph hY'' hcont (by rw [← hset]; exact himgdef)

/-! ## 4. The graph of the lower endpoint of the image cell -/

section EndpointGraph
variable {c' : CellChart m d' X} {Y : Set (Space d')} {h₁ h₂ : Space d' → EReal}

/-- The lower endpoint of the image cell is `f` where the source endpoint is `⊥`. -/
theorem ccEKinv_ccOmegaE_bot {x : Space m} {y : Space d'} (hφ : c'.φ y = x)
    (hb : h₁ y = ⊥) :
    ccEKinv (ccOmegaE (ivlA f x) (ivlB g x) (h₁ (c'.ψ x))) = f x := by
  have h : c'.ψ x = y := by rw [← hφ, c'.left]
  rw [h, hb, ccOmegaE_bot]
  exact ccEKinv_ccEK (f x)

/-- Where the source endpoint is finite, the endpoint is the `ccOmega`-image. -/
theorem ccEKinv_ccOmegaE_coe {x : Space m} {y : Space d'} {u : ℝ} (hφ : c'.φ y = x)
    (hb : h₁ y = (u : EReal)) (hA : -1 ≤ ivlA f x) (hB' : ivlB g x ≤ 1)
    (hAB : ivlA f x < ivlB g x) :
    ccEKinv (ccOmegaE (ivlA f x) (ivlB g x) (h₁ (c'.ψ x)))
      = ((ccOmega (ivlA f x) (ivlB g x) u : ℝ) : EReal) := by
  have h : c'.ψ x = y := by rw [← hφ, c'.left]
  rw [h, hb, ← ccK_ccOmega_eq hA hB' hAB u]
  exact ccEKinv_ccEK (a := ((ccOmega (ivlA f x) (ivlB g x) u : ℝ) : EReal))

/-- **The graph of the lower endpoint.**  It is the image of the source graph (the finite part of
the source endpoint) together with the graph of `f` over the part of the base where the source
endpoint is `⊥` (there the endpoint drops to `f`, which the chart cannot reach). -/
theorem endpoint_graph_eq (hfg : ∀ x ∈ X, f x < g x) (h₁₂ : ∀ y ∈ Y, h₁ y < h₂ y) :
    {p : Space (m + 1) | init p ∈ c'.φ '' Y ∧
        ccEKinv (ccOmegaE (ivlA f (init p)) (ivlB g (init p)) (h₁ (c'.ψ (init p))))
          = ((lastCoord p : ℝ) : EReal)}
      = (ivlPhi c' f g '' ({q : Space (d' + 1) | init q ∈ Y} ∩
          {q : Space (d' + 1) | h₁ (init q) = ((lastCoord q : ℝ) : EReal)}))
        ∪ {p : Space (m + 1) | init p ∈ c'.φ '' {y : Space d' | y ∈ Y ∧ h₁ y = ⊥} ∧
            f (init p) = ((lastCoord p : ℝ) : EReal)} := by
  ext p
  simp only [mem_union, mem_setOf_eq, mem_inter_iff]
  constructor
  · rintro ⟨hx, heq⟩
    obtain ⟨hyY, hφy⟩ := ivlPsi_mem hx
    have hX : init p ∈ X := by rw [← hφy]; exact c'.mapsTo (mem_univ _)
    have hAB : ivlA f (init p) < ivlB g (init p) := ccEK_strictMono (hfg _ hX)
    rcases ereal_trichotomy (h₁ (c'.ψ (init p))) with hb | ⟨u, hu⟩ | ht
    · refine Or.inr ⟨⟨c'.ψ (init p), ⟨hyY, hb⟩, hφy⟩, ?_⟩
      rw [← heq]
      exact (ccEKinv_ccOmegaE_bot (f := f) (g := g) (h₁ := h₁) hφy hb).symm
    · refine Or.inl ⟨snocPt (c'.ψ (init p)) u, ⟨⟨by simpa using hyY, by simp [hu]⟩, ?_⟩⟩
      rw [ivlPhi_apply, init_snocPt, lastCoord_snocPt, hφy]
      have hcoe := ccEKinv_ccOmegaE_coe (f := f) (g := g) (h₁ := h₁) (u := u) (x := init p)
        (y := c'.ψ (init p)) hφy hu (ccEK_mem _).1 (ccEK_mem _).2 hAB
      have hlast : lastCoord p = ccOmega (ivlA f (init p)) (ivlB g (init p)) u := by
        have := heq.symm.trans hcoe
        exact_mod_cast this
      rw [← hlast, snocPt_init_lastCoord]
    · exact absurd h₁₂ (fun hcon => not_top_lt (ht ▸ hcon (c'.ψ (init p)) hyY))
  · rintro (⟨q, ⟨⟨hqY, hq⟩, hqp⟩⟩ | ⟨⟨y, ⟨hyY, hb⟩, hφy⟩, hfeq⟩)
    · -- the finite part
      have hx : init p ∈ c'.φ '' Y := ⟨init q, hqY, by rw [← hqp]; simp only [ivlPhi, init_snocPt]⟩
      refine ⟨hx, ?_⟩
      have hX : c'.φ (init q) ∈ X := c'.mapsTo (mem_univ _)
      have hAB : ivlA f (c'.φ (init q)) < ivlB g (c'.φ (init q)) := ccEK_strictMono (hfg _ hX)
      have hcoe := ccEKinv_ccOmegaE_coe (f := f) (g := g) (h₁ := h₁) (u := lastCoord q)
        (x := c'.φ (init q)) (y := init q) rfl hq (ccEK_mem _).1 (ccEK_mem _).2 hAB
      have hinit : init p = c'.φ (init q) := by rw [← hqp]; simp only [ivlPhi, init_snocPt]
      have hlast : lastCoord p
          = ccOmega (ivlA f (c'.φ (init q))) (ivlB g (c'.φ (init q))) (lastCoord q) := by
        rw [← hqp]
        simp only [ivlPhi, init_snocPt, lastCoord_snocPt]
      rw [hinit, hcoe, hlast]
    · -- the `⊥` part
      have hx : init p ∈ c'.φ '' Y := ⟨y, hyY, hφy⟩
      refine ⟨hx, ?_⟩
      rw [ccEKinv_ccOmegaE_bot (f := f) (g := g) (h₁ := h₁) (x := init p) (y := y) hφy hb]
      exact hfeq

/-- Where the upper source endpoint is `⊤`, the endpoint rises to `g`. -/
theorem ccEKinv_ccOmegaE_top {x : Space m} {y : Space d'} (hφ : c'.φ y = x)
    (ht : h₂ y = ⊤) :
    ccEKinv (ccOmegaE (ivlA f x) (ivlB g x) (h₂ (c'.ψ x))) = g x := by
  have h : c'.ψ x = y := by rw [← hφ, c'.left]
  rw [h, ht, ccOmegaE_top]
  exact ccEKinv_ccEK (g x)

/-- **The graph of the upper endpoint.** -/
theorem endpoint_graph_eq_top (hfg : ∀ x ∈ X, f x < g x) (h₁₂ : ∀ y ∈ Y, h₁ y < h₂ y) :
    {p : Space (m + 1) | init p ∈ c'.φ '' Y ∧
        ccEKinv (ccOmegaE (ivlA f (init p)) (ivlB g (init p)) (h₂ (c'.ψ (init p))))
          = ((lastCoord p : ℝ) : EReal)}
      = (ivlPhi c' f g '' ({q : Space (d' + 1) | init q ∈ Y} ∩
          {q : Space (d' + 1) | h₂ (init q) = ((lastCoord q : ℝ) : EReal)}))
        ∪ {p : Space (m + 1) | init p ∈ c'.φ '' {y : Space d' | y ∈ Y ∧ h₂ y = ⊤} ∧
            g (init p) = ((lastCoord p : ℝ) : EReal)} := by
  ext p
  simp only [mem_union, mem_setOf_eq]
  constructor
  · rintro ⟨hx, heq⟩
    obtain ⟨hyY, hφy⟩ := ivlPsi_mem hx
    have hX : init p ∈ X := by rw [← hφy]; exact c'.mapsTo (mem_univ _)
    have hAB : ivlA f (init p) < ivlB g (init p) := ccEK_strictMono (hfg _ hX)
    rcases ereal_trichotomy (h₂ (c'.ψ (init p))) with hb | ⟨u, hu⟩ | ht
    · exact absurd (hb ▸ h₁₂ _ hyY) not_lt_bot
    · refine Or.inl ⟨snocPt (c'.ψ (init p)) u, ⟨⟨by simpa using hyY, by simp [hu]⟩, ?_⟩⟩
      rw [ivlPhi_apply, init_snocPt, lastCoord_snocPt, hφy]
      have hcoe := ccEKinv_ccOmegaE_coe (f := f) (g := g) (h₁ := h₂) (u := u) (x := init p)
        (y := c'.ψ (init p)) hφy hu (ccEK_mem _).1 (ccEK_mem _).2 hAB
      have hlast : lastCoord p = ccOmega (ivlA f (init p)) (ivlB g (init p)) u := by
        have := heq.symm.trans hcoe
        exact_mod_cast this
      rw [← hlast, snocPt_init_lastCoord]
    · refine Or.inr ⟨⟨c'.ψ (init p), ⟨hyY, ht⟩, hφy⟩, ?_⟩
      rw [← heq]
      exact (ccEKinv_ccOmegaE_top (f := f) (g := g) (h₂ := h₂) hφy ht).symm
  · rintro (⟨q, ⟨⟨hqY, hq⟩, hqp⟩⟩ | ⟨⟨y, ⟨hyY, ht⟩, hφy⟩, hgeq⟩)
    · have hx : init p ∈ c'.φ '' Y := ⟨init q, hqY, by rw [← hqp]; simp only [ivlPhi, init_snocPt]⟩
      refine ⟨hx, ?_⟩
      have hX : c'.φ (init q) ∈ X := c'.mapsTo (mem_univ _)
      have hAB : ivlA f (c'.φ (init q)) < ivlB g (c'.φ (init q)) := ccEK_strictMono (hfg _ hX)
      have hcoe := ccEKinv_ccOmegaE_coe (f := f) (g := g) (h₁ := h₂) (u := lastCoord q)
        (x := c'.φ (init q)) (y := init q) rfl hq (ccEK_mem _).1 (ccEK_mem _).2 hAB
      have hinit : init p = c'.φ (init q) := by rw [← hqp]; simp only [ivlPhi, init_snocPt]
      have hlast : lastCoord p
          = ccOmega (ivlA f (c'.φ (init q))) (ivlB g (c'.φ (init q))) (lastCoord q) := by
        rw [← hqp]
        simp only [ivlPhi, lastCoord_snocPt]
      rw [hinit, hcoe, hlast]
    · have hx : init p ∈ c'.φ '' Y := ⟨y, hyY, hφy⟩
      refine ⟨hx, ?_⟩
      rw [ccEKinv_ccOmegaE_top (f := f) (g := g) (h₂ := h₂) (x := init p) (y := y) hφy ht]
      exact hgeq

end EndpointGraph

/-! ## 5. The image of an `ivl` source cell is a cell -/

section IvlSourceMain
variable {c' : CellChart m d' X} {Y : Set (Space d')} {h₁ h₂ : Space d' → EReal}

theorem image_isCell_ivl_source
    (hφ'dm : DMapOn S univ c'.φ)
    (hdm : DMapOn S univ (ivlPhi c' f g))
    (hf : ContinuousOn f X) (hg : ContinuousOn g X) (hfg : ∀ x ∈ X, f x < g x)
    (hfd : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ X ∧
      f (init p) = ((lastCoord p : ℝ) : EReal)})
    (hgd : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ X ∧
      g (init p) = ((lastCoord p : ℝ) : EReal)})
    (himgs : ∀ {E : Set (Space d')} {e : ℕ}, IsCell S d' E e → ∃ e', IsCell S m (c'.φ '' E) e')
    {eY : ℕ} (hY : IsCell S d' Y eY)
    (hh₁ : ContinuousOn h₁ Y) (hh₂ : ContinuousOn h₂ Y)
    (h₁def : S.Definable (d' + 1) {q : Space (d' + 1) | init q ∈ Y ∧
      h₁ (init q) = ((lastCoord q : ℝ) : EReal)})
    (h₂def : S.Definable (d' + 1) {q : Space (d' + 1) | init q ∈ Y ∧
      h₂ (init q) = ((lastCoord q : ℝ) : EReal)})
    (h₁₂ : ∀ y ∈ Y, h₁ y < h₂ y) :
    ∃ e, IsCell S (m + 1) (ivlPhi c' f g '' {q : Space (d' + 1) | init q ∈ Y ∧
      h₁ (init q) < ((lastCoord q : ℝ) : EReal) ∧
        ((lastCoord q : ℝ) : EReal) < h₂ (init q)}) e := by
  classical
  obtain ⟨e', hY''⟩ := himgs hY
  have hsub : c'.φ '' Y ⊆ X := by
    rintro x ⟨y, -, rfl⟩
    exact c'.mapsTo (mem_univ y)
  have hAB : ∀ x ∈ c'.φ '' Y, ivlA f x < ivlB g x :=
    fun x hx => ccEK_strictMono (hfg x (hsub hx))
  -- continuity of the two endpoint functions
  have hAcont : ContinuousOn (fun x : Space m => ivlA f x) (c'.φ '' Y) :=
    ccEK_continuous.comp_continuousOn (hf.mono hsub)
  have hBcont : ContinuousOn (fun x : Space m => ivlB g x) (c'.φ '' Y) :=
    ccEK_continuous.comp_continuousOn (hg.mono hsub)
  have hT₁ : ContinuousOn (fun x : Space m => h₁ (c'.ψ x)) (c'.φ '' Y) :=
    ContinuousOn.comp hh₁ (c'.contψ.mono hsub) (fun x hx => (ivlPsi_mem hx).1)
  have hT₂ : ContinuousOn (fun x : Space m => h₂ (c'.ψ x)) (c'.φ '' Y) :=
    ContinuousOn.comp hh₂ (c'.contψ.mono hsub) (fun x hx => (ivlPsi_mem hx).1)
  have hW₁cont : ContinuousOn (fun x : Space m =>
      ccOmegaE (ivlA f x) (ivlB g x) (h₁ (c'.ψ x))) (c'.φ '' Y) :=
    continuousOn_ccOmegaE hAcont hBcont hT₁
  have hW₂cont : ContinuousOn (fun x : Space m =>
      ccOmegaE (ivlA f x) (ivlB g x) (h₂ (c'.ψ x))) (c'.φ '' Y) :=
    continuousOn_ccOmegaE hAcont hBcont hT₂
  have haEcont : ContinuousOn (fun x : Space m =>
      ccEKinv (ccOmegaE (ivlA f x) (ivlB g x) (h₁ (c'.ψ x)))) (c'.φ '' Y) := by
    refine continuousOn_of_continuousOn_ccEK (F := fun x : Space m =>
      ccEKinv (ccOmegaE (ivlA f x) (ivlB g x) (h₁ (c'.ψ x)))) ?_
    refine hW₁cont.congr (fun x hx => ?_)
    exact ccEK_ccEKinv (le_trans (ccEK_mem _).1 (ccOmegaE_mem (hAB x hx) _).1)
      (le_trans (ccOmegaE_mem (hAB x hx) _).2 (ccEK_mem _).2)
  have hbEcont : ContinuousOn (fun x : Space m =>
      ccEKinv (ccOmegaE (ivlA f x) (ivlB g x) (h₂ (c'.ψ x)))) (c'.φ '' Y) := by
    refine continuousOn_of_continuousOn_ccEK (F := fun x : Space m =>
      ccEKinv (ccOmegaE (ivlA f x) (ivlB g x) (h₂ (c'.ψ x)))) ?_
    refine hW₂cont.congr (fun x hx => ?_)
    exact ccEK_ccEKinv (le_trans (ccEK_mem _).1 (ccOmegaE_mem (hAB x hx) _).1)
      (le_trans (ccOmegaE_mem (hAB x hx) _).2 (ccEK_mem _).2)
  -- the endpoints are ordered
  have hab : ∀ x ∈ c'.φ '' Y, ccEKinv (ccOmegaE (ivlA f x) (ivlB g x) (h₁ (c'.ψ x)))
      < ccEKinv (ccOmegaE (ivlA f x) (ivlB g x) (h₂ (c'.ψ x))) := by
    intro x hx
    have hb₁ := ccOmegaE_mem (hAB x hx) (h₁ (c'.ψ x))
    have hb₂ := ccOmegaE_mem (hAB x hx) (h₂ (c'.ψ x))
    refine (ccEKinv_lt_iff (le_trans (ccEK_mem _).1 hb₁.1) (le_trans hb₁.2 (ccEK_mem _).2)
      (le_trans (ccEK_mem _).1 hb₂.1) (le_trans hb₂.2 (ccEK_mem _).2)).2 ?_
    exact ccOmegaE_strictMono (hAB x hx) (h₁₂ _ (ivlPsi_mem hx).1)
  -- definability of the graph of the lower endpoint
  have hZ'def : S.Definable d' {y : Space d' | y ∈ Y ∧ h₁ y = ⊥} := by
    have hgr : S.Definable (d' + 1) {q : Space (d' + 1) | init q ∈ Y ∧
        ((lastCoord q : ℝ) : EReal) = h₁ (init q)} := by
      convert h₁def using 2
      ext q
      constructor <;> intro h <;> exact ⟨h.1, h.2.symm⟩
    exact definable_ereal_bot (IsCell.definable S hY) hgr
      (fun y hy hc => absurd (hc ▸ h₁₂ y hy) not_top_lt)
  have hgr₁ : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ c'.φ '' Y ∧
      ccEKinv (ccOmegaE (ivlA f (init p)) (ivlB g (init p)) (h₁ (c'.ψ (init p))))
        = ((lastCoord p : ℝ) : EReal)} := by
    rw [endpoint_graph_eq (h₁ := h₁) (h₂ := h₂) hfg h₁₂]
    refine S.definable_union (m + 1) ?_ ?_
    · have h := definableMap_image S h₁def hdm
      rwa [Set.inter_univ] at h
    · have hZdef : S.Definable m (c'.φ '' {y : Space d' | y ∈ Y ∧ h₁ y = ⊥}) := by
        have h := definableMap_image S hZ'def hφ'dm
        rwa [Set.inter_univ] at h
      have hcyl : S.Definable (m + 1)
          {p : Space (m + 1) | init p ∈ c'.φ '' {y : Space d' | y ∈ Y ∧ h₁ y = ⊥}} :=
        S.definable_cons m hZdef
      have hZsub : c'.φ '' {y : Space d' | y ∈ Y ∧ h₁ y = ⊥} ⊆ X := by
        rintro x ⟨y, -, rfl⟩
        exact c'.mapsTo (mem_univ y)
      have hseteq : ({p : Space (m + 1) | init p ∈ c'.φ '' {y : Space d' | y ∈ Y ∧ h₁ y = ⊥}} ∩
          {p : Space (m + 1) | init p ∈ X ∧ f (init p) = ((lastCoord p : ℝ) : EReal)})
          = {p : Space (m + 1) |
              init p ∈ c'.φ '' {y : Space d' | y ∈ Y ∧ h₁ y = ⊥} ∧
              f (init p) = ((lastCoord p : ℝ) : EReal)} := by
        ext p
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨h1, hZsub h1, h3⟩
      rw [← hseteq]
      exact definable_inter' hcyl hfd
  have hZ₂def : S.Definable d' {y : Space d' | y ∈ Y ∧ h₂ y = ⊤} := by
    have hgr : S.Definable (d' + 1) {q : Space (d' + 1) | init q ∈ Y ∧
        ((lastCoord q : ℝ) : EReal) = h₂ (init q)} := by
      convert h₂def using 2
      ext q
      constructor <;> intro h <;> exact ⟨h.1, h.2.symm⟩
    exact definable_ereal_top (IsCell.definable S hY) hgr
      (fun y hy hc => absurd (hc ▸ h₁₂ y hy) not_lt_bot)
  have hgr₂ : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ c'.φ '' Y ∧
      ccEKinv (ccOmegaE (ivlA f (init p)) (ivlB g (init p)) (h₂ (c'.ψ (init p))))
        = ((lastCoord p : ℝ) : EReal)} := by
    rw [endpoint_graph_eq_top (h₁ := h₁) (h₂ := h₂) hfg h₁₂]
    refine S.definable_union (m + 1) ?_ ?_
    · have h := definableMap_image S h₂def hdm
      rwa [Set.inter_univ] at h
    · have hZdef : S.Definable m (c'.φ '' {y : Space d' | y ∈ Y ∧ h₂ y = ⊤}) := by
        have h := definableMap_image S hZ₂def hφ'dm
        rwa [Set.inter_univ] at h
      have hcyl : S.Definable (m + 1)
          {p : Space (m + 1) | init p ∈ c'.φ '' {y : Space d' | y ∈ Y ∧ h₂ y = ⊤}} :=
        S.definable_cons m hZdef
      have hZsub : c'.φ '' {y : Space d' | y ∈ Y ∧ h₂ y = ⊤} ⊆ X := by
        rintro x ⟨y, -, rfl⟩
        exact c'.mapsTo (mem_univ y)
      have hseteq : ({p : Space (m + 1) | init p ∈ c'.φ '' {y : Space d' | y ∈ Y ∧ h₂ y = ⊤}} ∩
          {p : Space (m + 1) | init p ∈ X ∧ g (init p) = ((lastCoord p : ℝ) : EReal)})
          = {p : Space (m + 1) |
              init p ∈ c'.φ '' {y : Space d' | y ∈ Y ∧ h₂ y = ⊤} ∧
              g (init p) = ((lastCoord p : ℝ) : EReal)} := by
        ext p
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨h1, hZsub h1, h3⟩
      rw [← hseteq]
      exact definable_inter' hcyl hgd
  -- the image cell
  refine ⟨e' + 1, ?_⟩
  rw [ivlPhi_image_ivl (h₁ := h₁) (h₂ := h₂) hfg]
  have hconv : {p : Space (m + 1) | init p ∈ c'.φ '' Y ∧
        ccOmegaE (ivlA f (init p)) (ivlB g (init p)) (h₁ (c'.ψ (init p))) < ccK (lastCoord p) ∧
        ccK (lastCoord p) < ccOmegaE (ivlA f (init p)) (ivlB g (init p)) (h₂ (c'.ψ (init p)))}
      = {p : Space (m + 1) | init p ∈ c'.φ '' Y ∧
        ccEKinv (ccOmegaE (ivlA f (init p)) (ivlB g (init p)) (h₁ (c'.ψ (init p))))
          < ((lastCoord p : ℝ) : EReal) ∧
        ((lastCoord p : ℝ) : EReal)
          < ccEKinv (ccOmegaE (ivlA f (init p)) (ivlB g (init p)) (h₂ (c'.ψ (init p))))} := by
    ext p
    constructor
    · rintro ⟨hx, h2, h3⟩
      have hABx := hAB _ hx
      exact ⟨hx, (ccEKinv_ccOmegaE_lt_iff (ccEK_mem _).1 (ccEK_mem _).2 hABx).2 h2,
        (ccEKinv_ccOmegaE_gt_iff (ccEK_mem _).1 (ccEK_mem _).2 hABx).2 h3⟩
    · rintro ⟨hx, h2, h3⟩
      have hABx := hAB _ hx
      exact ⟨hx, (ccEKinv_ccOmegaE_lt_iff (ccEK_mem _).1 (ccEK_mem _).2 hABx).1 h2,
        (ccEKinv_ccOmegaE_gt_iff (ccEK_mem _).1 (ccEK_mem _).2 hABx).1 h3⟩
  rw [hconv]
  exact IsCell.ivl hY'' haEcont hbEcont hgr₁ hgr₂ hab

end IvlSourceMain

end
end CountingOMinimal

#print axioms CountingOMinimal.continuousOn_ccEKinv
#print axioms CountingOMinimal.ccOmega_image_fiber
#print axioms CountingOMinimal.ccEKinv_ccOmegaE_lt_iff
#print axioms CountingOMinimal.ivlPhi_image_graph
#print axioms CountingOMinimal.ivlPhi_image_ivl
#print axioms CountingOMinimal.endpoint_graph_eq
#print axioms CountingOMinimal.endpoint_graph_eq_top
#print axioms CountingOMinimal.image_isCell_graph_source
#print axioms CountingOMinimal.image_isCell_ivl_source
