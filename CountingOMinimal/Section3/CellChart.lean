/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The cell chart: every cell is the image of a cube under a continuous bijection

`CellChart` with `phi`, its inverse `psi`, both continuity laws and both inverse laws, and
`IsCell.exists_cellChart` by induction on the constructors.  The chart is not yet known to be
definable; the height-keeping variant and `BlockCalc.lean` are the route to that.

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md` §5o-octies.
-/
import CountingOMinimal.Section3.ChartFree

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section

/-! ## 1. `κ : ℝ → (-1,1)` -/

/-- The compression `κ y = y / (1 + |y|)`: an odd, continuous, strictly increasing
bijection of `ℝ` onto `(-1,1)`. -/
def ccK (y : ℝ) : ℝ := y / (1 + |y|)

theorem ccK_denom_pos (y : ℝ) : 0 < 1 + |y| := by positivity

theorem ccK_mem (y : ℝ) : -1 < ccK y ∧ ccK y < 1 := by
  constructor
  · rw [ccK, lt_div_iff₀ (ccK_denom_pos y)]
    nlinarith [neg_abs_le y]
  · rw [ccK, div_lt_one (ccK_denom_pos y)]
    nlinarith [le_abs_self y]

theorem ccK_le_one (y : ℝ) : ccK y ≤ 1 := (ccK_mem y).2.le
theorem ccK_neg_one_le (y : ℝ) : -1 ≤ ccK y := (ccK_mem y).1.le

theorem ccK_neg (y : ℝ) : ccK (-y) = -ccK y := by
  rw [ccK, ccK, abs_neg, neg_div]

theorem ccK_of_nonneg {y : ℝ} (hy : 0 ≤ y) : ccK y = y / (1 + y) := by
  rw [ccK, abs_of_nonneg hy]

theorem ccK_of_nonpos {y : ℝ} (hy : y ≤ 0) : ccK y = y / (1 - y) := by
  rw [ccK, abs_of_nonpos hy]
  rw [show (1 : ℝ) + -y = 1 - y by ring]

theorem ccK_pos {y : ℝ} (hy : 0 < y) : 0 < ccK y := by
  rw [ccK_of_nonneg hy.le]
  positivity

theorem ccK_neg' {y : ℝ} (hy : y < 0) : ccK y < 0 := by
  rw [ccK_of_nonpos hy.le]
  exact div_neg_of_neg_of_pos hy (by linarith)

theorem ccK_strictMono : StrictMono ccK := by
  intro x y hxy
  rcases lt_or_ge x 0 with hx | hx
  · rcases lt_or_ge y 0 with hy | hy
    · rw [ccK_of_nonpos hx.le, ccK_of_nonpos hy.le, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [ccK_of_nonpos hx.le, ccK_of_nonneg hy]
      have h1 : x / (1 - x) < 0 := div_neg_of_neg_of_pos hx (by linarith)
      have h2 : 0 ≤ y / (1 + y) := div_nonneg hy (by linarith)
      linarith
  · have hy : 0 < y := lt_of_le_of_lt hx hxy
    rw [ccK_of_nonneg hx, ccK_of_nonneg hy.le, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem ccK_injective : Function.Injective ccK := ccK_strictMono.injective

/-! ### The inverse `v ↦ v/(1-|v|)` -/

/-- The inverse of `ccK` on `(-1,1)`. -/
def ccKinv (v : ℝ) : ℝ := v / (1 - |v|)

theorem ccKinv_denom_pos {v : ℝ} (hv : |v| < 1) : 0 < 1 - |v| := by linarith

theorem abs_ccK (y : ℝ) : |ccK y| = |y| / (1 + |y|) := by
  rw [ccK, abs_div, abs_of_pos (ccK_denom_pos y)]

theorem ccKinv_ccK (y : ℝ) : ccKinv (ccK y) = y := by
  have hy : |ccK y| < 1 := abs_lt.2 (ccK_mem y)
  rw [ccKinv, abs_ccK, ccK]
  have hpos : (0 : ℝ) < 1 + |y| := ccK_denom_pos y
  have h1 : 1 - |y| / (1 + |y|) = 1 / (1 + |y|) := by
    field_simp
    ring
  rw [h1]
  field_simp

theorem ccK_ccKinv {v : ℝ} (hv : |v| < 1) : ccK (ccKinv v) = v := by
  rw [ccKinv]
  have hden : (0 : ℝ) < 1 - |v| := ccKinv_denom_pos hv
  have h1 : |v / (1 - |v|)| = |v| / (1 - |v|) := by
    rw [abs_div, abs_of_pos hden]
  rw [ccK, h1]
  have h2 : 1 + |v| / (1 - |v|) = 1 / (1 - |v|) := by
    field_simp
    ring
  rw [h2]
  field_simp

theorem ccKinv_strictMonoOn : StrictMonoOn ccKinv (Ioo (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [ccKinv, ccKinv]
  rcases lt_or_ge x 0 with hx0 | hx0
  · rcases lt_or_ge y 0 with hy0 | hy0
    · rw [abs_of_neg hx0, abs_of_neg hy0,
        div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [abs_of_neg hx0, abs_of_nonneg hy0, show (1 : ℝ) - (-x) = 1 + x by ring]
      have h1 : x / (1 + x) < 0 := div_neg_of_neg_of_pos hx0 (by linarith)
      have h2 : 0 ≤ y / (1 - y) := div_nonneg hy0 (by linarith)
      linarith
  · have hy0 : 0 < y := lt_of_le_of_lt hx0 hxy
    rw [abs_of_nonneg hx0, abs_of_nonneg hy0.le,
      div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem ccK_continuous : Continuous ccK := by
  have h1 : Continuous (fun y : ℝ => 1 + |y|) := continuous_const.add continuous_abs
  show Continuous (fun y : ℝ => y / (1 + |y|))
  exact continuous_id.div h1 (fun y => ne_of_gt (ccK_denom_pos y))

theorem ccKinv_continuousOn : ContinuousOn ccKinv (Ioo (-1 : ℝ) 1) := by
  have hden : ContinuousOn (fun v : ℝ => 1 - |v|) (Ioo (-1 : ℝ) 1) :=
    (continuous_const.sub continuous_abs).continuousOn
  show ContinuousOn (fun v : ℝ => v / (1 - |v|)) (Ioo (-1 : ℝ) 1)
  exact (continuousOn_id (s := Ioo (-1 : ℝ) 1)).div hden
    (fun v hv => ne_of_gt (ccKinv_denom_pos (abs_lt.2 ⟨hv.1, hv.2⟩)))

/-! ## 2. The reparametrisation `σ : ℝ → (0,1)` -/

/-- `σ s = (κ s + 1)/2`, a strictly increasing continuous bijection `ℝ → (0,1)`. -/
def ccSig (s : ℝ) : ℝ := (ccK s + 1) / 2

/-- The inverse of `ccSig`. -/
def ccSigInv (w : ℝ) : ℝ := ccKinv (2 * w - 1)

theorem ccSig_mem (s : ℝ) : 0 < ccSig s ∧ ccSig s < 1 := by
  have h := ccK_mem s
  show 0 < (ccK s + 1) / 2 ∧ (ccK s + 1) / 2 < 1
  constructor <;> linarith [h.1, h.2]

theorem ccSig_strictMono : StrictMono ccSig := by
  intro x y hxy
  have h := ccK_strictMono hxy
  show (ccK x + 1) / 2 < (ccK y + 1) / 2
  linarith

theorem ccSig_continuous : Continuous ccSig := by
  show Continuous (fun s : ℝ => (ccK s + 1) / 2)
  exact (ccK_continuous.add continuous_const).div_const 2

theorem ccSigInv_ccSig (s : ℝ) : ccSigInv (ccSig s) = s := by
  show ccKinv (2 * ccSig s - 1) = s
  rw [show 2 * ccSig s - 1 = ccK s by rw [ccSig]; ring]
  exact ccKinv_ccK s

theorem ccSig_ccSigInv {w : ℝ} (h0 : 0 < w) (h1 : w < 1) : ccSig (ccSigInv w) = w := by
  have h : |2 * w - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [ccSigInv, ccSig, ccK_ccKinv h]
  ring

theorem ccSigInv_continuousOn : ContinuousOn ccSigInv (Ioo (0 : ℝ) 1) := by
  have h : ContinuousOn (fun w : ℝ => 2 * w - 1) (Ioo (0 : ℝ) 1) :=
    ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
  refine ccKinv_continuousOn.comp h (fun w hw => ?_)
  obtain ⟨hw1, hw2⟩ := hw
  show 2 * w - 1 ∈ Ioo (-1 : ℝ) 1
  exact ⟨by linarith, by linarith⟩

/-! ## 3. The `EReal` extension `ccEK` -/

/-- The compression extended to `EReal`: `⊥ ↦ -1`, `⊤ ↦ 1`, `↑y ↦ κ y`. -/
def ccEK (a : EReal) : ℝ := if a = ⊥ then -1 else if a = ⊤ then 1 else ccK a.toReal

theorem ccEK_bot : ccEK ⊥ = -1 := by simp [ccEK]

theorem ccEK_top : ccEK ⊤ = 1 := by simp [ccEK]

theorem ccEK_coe (y : ℝ) : ccEK (y : EReal) = ccK y := by
  have h1 : ((y : EReal)) ≠ ⊥ := by simp
  have h2 : ((y : EReal)) ≠ ⊤ := by simp
  simp [ccEK, h1, h2]

theorem ccEK_mem (a : EReal) : -1 ≤ ccEK a ∧ ccEK a ≤ 1 := by
  rcases ereal_trichotomy a with rfl | ⟨y, rfl⟩ | rfl
  · rw [ccEK_bot]; norm_num
  · rw [ccEK_coe]; exact ⟨ccK_neg_one_le y, ccK_le_one y⟩
  · rw [ccEK_top]; norm_num

theorem ccEK_strictMono : StrictMono ccEK := by
  intro a b hab
  rcases ereal_trichotomy a with rfl | ⟨x, rfl⟩ | rfl
  · rcases ereal_trichotomy b with rfl | ⟨y, rfl⟩ | rfl
    · exact absurd hab (lt_irrefl _)
    · rw [ccEK_bot, ccEK_coe]; have := ccK_mem y; linarith
    · rw [ccEK_bot, ccEK_top]; norm_num
  · rcases ereal_trichotomy b with rfl | ⟨y, rfl⟩ | rfl
    · exact absurd hab not_lt_bot
    · rw [ccEK_coe, ccEK_coe]
      exact ccK_strictMono (EReal.coe_lt_coe_iff.1 hab)
    · rw [ccEK_coe, ccEK_top]; have := ccK_mem x; linarith
  · rcases ereal_trichotomy b with rfl | ⟨y, rfl⟩ | rfl
    · exact absurd hab not_lt_bot
    · exact absurd hab not_top_lt
    · exact absurd hab (lt_irrefl _)

theorem ccEK_injective : Function.Injective ccEK := ccEK_strictMono.injective

/-- `ccEK` is strictly increasing against real points. -/
theorem ccEK_lt_ccK_of_lt {a : EReal} {t : ℝ} (h : a < (t : EReal)) : ccEK a < ccK t := by
  rw [← ccEK_coe]
  exact ccEK_strictMono h

/-- `ccEK` reflects the order against real points. -/
theorem lt_of_ccEK_lt_ccK {a : EReal} {t : ℝ} (h : ccEK a < ccK t) : a < (t : EReal) := by
  rcases ereal_trichotomy a with rfl | ⟨y, rfl⟩ | rfl
  · exact EReal.bot_lt_coe t
  · rw [ccEK_coe] at h
    exact EReal.coe_lt_coe_iff.2 (ccK_strictMono.lt_iff_lt.1 h)
  · rw [ccEK_top] at h
    exact absurd h (not_lt.2 (ccK_le_one t))

theorem ccK_lt_ccEK_of_lt {t : ℝ} {a : EReal} (h : (t : EReal) < a) : ccK t < ccEK a := by
  rw [← ccEK_coe]
  exact ccEK_strictMono h

/-- `ccEK` reflects the order against real points. -/
theorem lt_of_ccK_lt_ccEK {t : ℝ} {a : EReal} (h : ccK t < ccEK a) : (t : EReal) < a := by
  rcases ereal_trichotomy a with rfl | ⟨y, rfl⟩ | rfl
  · rw [ccEK_bot] at h
    exact absurd h (not_lt.2 (ccK_neg_one_le t))
  · rw [ccEK_coe] at h
    exact EReal.coe_lt_coe_iff.2 (ccK_strictMono.lt_iff_lt.1 h)
  · exact EReal.coe_lt_top t

theorem ccEK_continuousOn_compl : ContinuousOn ccEK ({⊥, ⊤}ᶜ : Set EReal) := by
  have h : ContinuousOn (fun a : EReal => ccK a.toReal) ({⊥, ⊤}ᶜ : Set EReal) :=
    ccK_continuous.comp_continuousOn EReal.continuousOn_toReal
  refine h.congr ?_
  intro a ha
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
  rw [ccEK, if_neg ha.1, if_neg ha.2]

theorem ccEK_tendsto_bot : Tendsto ccEK (𝓝 (⊥ : EReal)) (𝓝 (-1)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards with x
    have h := ccEK_mem x
    linarith [h.1]
  · intro b hb
    have hb1 : 0 < 1 + b := by linarith
    have hrlt : b / (1 + b) < 1 := by rw [div_lt_one hb1]; linarith
    set r : ℝ := b / (1 + b) - 1 with hrdef
    have hrneg : r < 0 := by simp only [hrdef]; linarith
    have hkr : ccK r < b := by
      rw [ccK_of_nonpos hrneg.le, div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - r)]
      have hsplit : b - (1 + b) * r = 1 + b := by simp only [hrdef]; field_simp; ring
      nlinarith
    have hmem : Iio ((r : ℝ) : EReal) ∈ 𝓝 (⊥ : EReal) :=
      EReal.mem_nhds_bot_iff.mpr ⟨r, le_refl _⟩
    filter_upwards [hmem] with x hx
    rw [Set.mem_Iio] at hx
    rcases ereal_trichotomy x with rfl | ⟨y, rfl⟩ | rfl
    · rw [ccEK_bot]; linarith
    · rw [ccEK_coe]
      exact lt_of_le_of_lt (ccK_strictMono.monotone (EReal.coe_lt_coe_iff.1 hx).le) hkr
    · exact absurd hx not_top_lt

theorem ccEK_tendsto_top : Tendsto ccEK (𝓝 (⊤ : EReal)) (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have hb1 : 0 < 1 - b := by linarith
    set r : ℝ := 1 + b / (1 - b) with hrdef
    have hr1 : r * (1 - b) = 1 := by simp only [hrdef]; field_simp; ring
    have hrpos : 0 < r := by nlinarith
    have hkr : b < ccK r := by
      rw [ccK_of_nonneg hrpos.le, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + r)]
      nlinarith
    have hmem : Ioi ((r : ℝ) : EReal) ∈ 𝓝 (⊤ : EReal) :=
      EReal.mem_nhds_top_iff.mpr ⟨r, le_refl _⟩
    filter_upwards [hmem] with x hx
    rw [Set.mem_Ioi] at hx
    rcases ereal_trichotomy x with rfl | ⟨y, rfl⟩ | rfl
    · exact absurd hx not_lt_bot
    · rw [ccEK_coe]
      exact lt_of_lt_of_le hkr (ccK_strictMono.monotone (EReal.coe_lt_coe_iff.1 hx).le)
    · rw [ccEK_top]; linarith
  · intro b hb
    filter_upwards with x
    have h := ccEK_mem x
    linarith [h.2]

theorem ccEK_continuous : Continuous ccEK := by
  rw [continuous_iff_continuousAt]
  intro a
  rcases ereal_trichotomy a with h | ⟨y, rfl⟩ | h
  · subst h
    show Tendsto ccEK (𝓝 (⊥ : EReal)) (𝓝 (ccEK ⊥))
    rw [ccEK_bot]
    exact ccEK_tendsto_bot
  · have hopen : ({⊥, ⊤}ᶜ : Set EReal) ∈ 𝓝 ((y : EReal) : EReal) := by
      apply IsOpen.mem_nhds
      · exact isOpen_compl_iff.2 (Set.Finite.isClosed (Set.toFinite _))
      · simp
    exact ccEK_continuousOn_compl.continuousAt hopen
  · subst h
    show Tendsto ccEK (𝓝 (⊤ : EReal)) (𝓝 (ccEK ⊤))
    rw [ccEK_top]
    exact ccEK_tendsto_top

theorem ccEK_continuousOn_comp {α : Type*} [TopologicalSpace α] {X : Set α} {f : α → EReal}
    (hf : ContinuousOn f X) : ContinuousOn (fun x => ccEK (f x)) X :=
  ccEK_continuous.comp_continuousOn hf

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 4. The fibre interpolation `Ω A B s = κ⁻¹(A + σ s (B - A))` -/

/-- `Ω` maps `ℝ` bijectively onto the interval `(A, B) ⊆ (-1,1)`, but is written through
`κ` so that it is continuous in `(A, B, s)` jointly — which is what a chart of the region
`f x < t < g x` with `EReal`-valued endpoints needs. -/
def ccOmega (A B s : ℝ) : ℝ := ccKinv (A + ccSig s * (B - A))

theorem ccOmega_inside {A B s : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B) :
    |A + ccSig s * (B - A)| < 1 := by
  have hs := ccSig_mem s
  rw [abs_lt]
  constructor <;> nlinarith [hs.1, hs.2]

theorem ccK_ccOmega {A B s : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B) :
    ccK (ccOmega A B s) = A + ccSig s * (B - A) := by
  rw [ccOmega, ccK_ccKinv (ccOmega_inside hA hB hAB)]

theorem ccOmega_mem {A B s : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B) :
    A < ccK (ccOmega A B s) ∧ ccK (ccOmega A B s) < B := by
  have hs := ccSig_mem s
  rw [ccK_ccOmega hA hB hAB]
  constructor <;> nlinarith [hs.1, hs.2]

theorem ccOmega_strictMono {A B : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B) :
    StrictMono (ccOmega A B) := by
  intro x y hxy
  have hx := ccOmega_inside (A := A) (B := B) (s := x) hA hB hAB
  have hy := ccOmega_inside (A := A) (B := B) (s := y) hA hB hAB
  rw [ccOmega, ccOmega]
  refine ccKinv_strictMonoOn ⟨(abs_lt.1 hx).1, (abs_lt.1 hx).2⟩
    ⟨(abs_lt.1 hy).1, (abs_lt.1 hy).2⟩ ?_
  have := ccSig_strictMono hxy
  nlinarith

theorem ccOmega_surj {A B t : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B)
    (h : A < ccK t) (h' : ccK t < B) : ∃ s : ℝ, ccOmega A B s = t := by
  have hBA : 0 < B - A := by linarith
  set w : ℝ := (ccK t - A) / (B - A) with hwdef
  have hw0 : 0 < w := by rw [hwdef]; exact div_pos (by linarith) hBA
  have hw1 : w < 1 := by rw [hwdef, div_lt_one hBA]; linarith
  refine ⟨ccSigInv w, ?_⟩
  have hres : A + ccSig (ccSigInv w) * (B - A) = ccK t := by
    rw [ccSig_ccSigInv hw0 hw1, hwdef]
    field_simp
    ring
  rw [ccOmega, hres, ccKinv_ccK]

theorem ccOmega_left {A B s : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B) :
    ccSigInv ((ccK (ccOmega A B s) - A) / (B - A)) = s := by
  have hBA : (0 : ℝ) < B - A := by linarith
  have h := ccK_ccOmega (A := A) (B := B) (s := s) hA hB hAB
  rw [h]
  have : (A + ccSig s * (B - A) - A) / (B - A) = ccSig s := by
    field_simp
    ring
  rw [this, ccSigInv_ccSig]

theorem ccOmega_right {A B t : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B)
    (h : A < ccK t) (h' : ccK t < B) :
    ccOmega A B (ccSigInv ((ccK t - A) / (B - A))) = t := by
  have hBA : (0 : ℝ) < B - A := by linarith
  set w : ℝ := (ccK t - A) / (B - A) with hwdef
  have hw0 : 0 < w := by rw [hwdef]; exact div_pos (by linarith) hBA
  have hw1 : w < 1 := by rw [hwdef, div_lt_one hBA]; linarith
  have hres : A + ccSig (ccSigInv w) * (B - A) = ccK t := by
    rw [ccSig_ccSigInv hw0 hw1, hwdef]
    field_simp
    ring
  rw [ccOmega, hres, ccKinv_ccK]

/-- The inverse height parameter `ccHinv A B t`: the unique `s` with `Ω A B s = t`. -/
def ccHinv (A B t : ℝ) : ℝ := ccSigInv ((ccK t - A) / (B - A))

theorem ccHinv_ccOmega {A B s : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B) :
    ccHinv A B (ccOmega A B s) = s := ccOmega_left hA hB hAB

theorem ccOmega_ccHinv {A B t : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B)
    (h : A < ccK t) (h' : ccK t < B) : ccOmega A B (ccHinv A B t) = t :=
  ccOmega_right hA hB hAB h h'

/-! ### Joint continuity -/

theorem ccOmega_continuousOn {α : Type*} [TopologicalSpace α] {D : Set α}
    {A B T : α → ℝ} (hA : ContinuousOn A D) (hB : ContinuousOn B D)
    (hT : ContinuousOn T D) (hAB : ∀ x ∈ D, A x < B x)
    (hAm : ∀ x ∈ D, -1 ≤ A x) (hBm : ∀ x ∈ D, B x ≤ 1) :
    ContinuousOn (fun x => ccOmega (A x) (B x) (T x)) D := by
  have hinner : ContinuousOn (fun x => A x + ccSig (T x) * (B x - A x)) D :=
    hA.add ((ccSig_continuous.comp_continuousOn hT).mul (hB.sub hA))
  refine ccKinv_continuousOn.comp hinner (fun x hx => ?_)
  have h := ccK_ccOmega (A := A x) (B := B x) (s := T x) (hAm x hx) (hBm x hx) (hAB x hx)
  have hm := ccOmega_mem (A := A x) (B := B x) (s := T x) (hAm x hx) (hBm x hx) (hAB x hx)
  rw [← h]
  exact ⟨by linarith [hm.1, hAm x hx], by linarith [hm.2, hBm x hx]⟩

theorem ccHinv_continuousOn {α : Type*} [TopologicalSpace α] {D : Set α}
    {A B T : α → ℝ} (hA : ContinuousOn A D) (hB : ContinuousOn B D)
    (hT : ContinuousOn T D) (hAB : ∀ x ∈ D, A x < B x)
    (hlo : ∀ x ∈ D, A x < ccK (T x)) (hhi : ∀ x ∈ D, ccK (T x) < B x) :
    ContinuousOn (fun x => ccHinv (A x) (B x) (T x)) D := by
  have hBA : ∀ x ∈ D, B x - A x ≠ 0 := fun x hx => ne_of_gt (by linarith [hAB x hx])
  have hinner : ContinuousOn (fun x => (ccK (T x) - A x) / (B x - A x)) D :=
    ((ccK_continuous.comp_continuousOn hT).sub hA).div (hB.sub hA) hBA
  refine ccSigInv_continuousOn.comp hinner (fun x hx => ?_)
  have h1 := hlo x hx
  have h2 := hhi x hx
  have hBAx : (0 : ℝ) < B x - A x := by linarith
  show (ccK (T x) - A x) / (B x - A x) ∈ Ioo (0 : ℝ) 1
  rw [Set.mem_Ioo]
  constructor
  · exact div_pos (by linarith) hBAx
  · rw [div_lt_one hBAx]; linarith

noncomputable section
variable {S : OMinStructure}

/-! ### Total-continuity forms -/

theorem ccOmega_continuous {α : Type*} [TopologicalSpace α] {A B T : α → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hT : Continuous T)
    (hAB : ∀ x, A x < B x) (hAm : ∀ x, -1 ≤ A x) (hBm : ∀ x, B x ≤ 1) :
    Continuous (fun x => ccOmega (A x) (B x) (T x)) :=
  continuousOn_univ.1 (ccOmega_continuousOn hA.continuousOn hB.continuousOn hT.continuousOn
    (fun x _ => hAB x) (fun x _ => hAm x) (fun x _ => hBm x))

/-! ## 5. The chart structure -/

/-- **The cell chart.**  A cell `C ⊆ ℝⁿ` of index `d` is the image of `ℝᵈ` under a continuous
injection whose inverse is continuous on `C`: a homeomorphism `ℝᵈ ≅ C`.

(The paper's charts are `ℝᵈ → C` homeomorphisms; this is that, with the inverse recorded
explicitly.) -/
structure CellChart (n d : ℕ) (C : Set (Space n)) where
  /-- the chart -/
  φ : Space d → Space n
  /-- its inverse on `C` -/
  ψ : Space n → Space d
  contφ : Continuous φ
  contψ : ContinuousOn ψ C
  mapsTo : MapsTo φ univ C
  left : ∀ u : Space d, ψ (φ u) = u
  right : ∀ p : Space n, p ∈ C → φ (ψ p) = p

theorem CellChart.surjOn {n d : ℕ} {C : Set (Space n)} (h : CellChart n d C) :
    ∀ p ∈ C, ∃ u : Space d, h.φ u = p :=
  fun p hp => ⟨h.ψ p, h.right p hp⟩

/-! ## 6. The induction: every cell has a chart -/

theorem IsCell.exists_cellChart :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → Nonempty (CellChart n d C)
  | _, _, _, .point r =>
    ⟨{ φ := fun _ => fun _ => r
       ψ := fun _ => fun i => i.elim0
       contφ := continuous_const
       contψ := continuous_const.continuousOn
       mapsTo := fun u _ => rfl
       left := fun u => by funext i; exact i.elim0
       right := fun p hp => by
         funext i
         rw [Subsingleton.elim i 0]
         exact hp.symm }⟩
  | _, _, _, .interval a b hab =>
    ⟨{ φ := fun s => fun _ => ccOmega (ccEK a) (ccEK b) (s 0)
       ψ := fun x => fun _ => ccHinv (ccEK a) (ccEK b) (x 0)
       contφ := by
         refine continuous_pi (fun _ => ?_)
         exact ccOmega_continuous continuous_const continuous_const
           (continuous_apply (0 : Fin 1)) (fun _ => ccEK_strictMono hab)
           (fun _ => (ccEK_mem a).1) (fun _ => (ccEK_mem b).2)
       contψ := by
         refine continuousOn_pi.2 (fun _ => ?_)
         refine ccHinv_continuousOn continuousOn_const continuousOn_const
           (continuous_apply (0 : Fin 1)).continuousOn (fun _ _ => ccEK_strictMono hab)
           (fun x hx => ?_) (fun x hx => ?_)
         · exact ccEK_lt_ccK_of_lt hx.1
         · exact ccK_lt_ccEK_of_lt hx.2
       mapsTo := by
         intro s _
         have hm := ccOmega_mem (ccEK_mem a).1 (ccEK_mem b).2 (ccEK_strictMono hab) (s := s 0)
         exact ⟨lt_of_ccEK_lt_ccK hm.1, lt_of_ccK_lt_ccEK hm.2⟩
       left := fun s => by
         funext i
         rw [Subsingleton.elim i 0]
         exact ccHinv_ccOmega (ccEK_mem a).1 (ccEK_mem b).2 (ccEK_strictMono hab)
       right := fun p hp => by
         funext i
         rw [Subsingleton.elim i 0]
         exact ccOmega_ccHinv (ccEK_mem a).1 (ccEK_mem b).2 (ccEK_strictMono hab)
           (ccEK_lt_ccK_of_lt hp.1) (ccK_lt_ccEK_of_lt hp.2) }⟩
  | _, _, _, @graph _ n X d f hX hf _hd => by
    obtain ⟨hX'⟩ := IsCell.exists_cellChart hX
    have hfφ : Continuous (fun u : Space d => f (hX'.φ u)) :=
      ContinuousOn.comp_continuous hf hX'.contφ (fun u => hX'.mapsTo (mem_univ u))
    refine ⟨{ φ := fun u => snocPt (hX'.φ u) (f (hX'.φ u))
              ψ := fun p => hX'.ψ (init p)
              contφ := Continuous.comp continuous_snocPt (hX'.contφ.prodMk hfφ)
              contψ := ContinuousOn.comp hX'.contψ continuous_init.continuousOn
                (fun p hp => hp.1)
              mapsTo := ?_
              left := ?_
              right := ?_ }⟩
    · intro u _
      exact ⟨by simpa using hX'.mapsTo (mem_univ u), by simp⟩
    · intro u
      show hX'.ψ (init (snocPt (hX'.φ u) (f (hX'.φ u)))) = u
      rw [init_snocPt]
      exact hX'.left u
    · intro p hp
      show snocPt (hX'.φ (hX'.ψ (init p))) (f (hX'.φ (hX'.ψ (init p)))) = p
      rw [hX'.right (init p) hp.1, ← hp.2]
      exact snocPt_init_lastCoord p
  | _, _, _, @ivl _ n X d f g hX hf hg _hfd _hgd hfg => by
    obtain ⟨hX'⟩ := IsCell.exists_cellChart hX
    let Cset : Set (Space (n + 1)) :=
      {p | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}
    set A : Space d → ℝ := fun u => ccEK (f (hX'.φ u)) with hAdef
    set B : Space d → ℝ := fun u => ccEK (g (hX'.φ u)) with hBdef
    have hfφ : Continuous (fun u : Space d => f (hX'.φ u)) :=
      ContinuousOn.comp_continuous hf hX'.contφ (fun u => hX'.mapsTo (mem_univ u))
    have hgφ : Continuous (fun u : Space d => g (hX'.φ u)) :=
      ContinuousOn.comp_continuous hg hX'.contφ (fun u => hX'.mapsTo (mem_univ u))
    have hAcont : Continuous A := ccEK_continuous.comp hfφ
    have hBcont : Continuous B := ccEK_continuous.comp hgφ
    have hAB : ∀ u, A u < B u := fun u => ccEK_strictMono (hfg _ (hX'.mapsTo (mem_univ u)))
    have hAm : ∀ u, -1 ≤ A u := fun u => (ccEK_mem (f (hX'.φ u))).1
    have hBm : ∀ u, B u ≤ 1 := fun u => (ccEK_mem (g (hX'.φ u))).2
    have hAcont' : Continuous (fun u : Space (d + 1) => A (init u)) := hAcont.comp continuous_init
    have hBcont' : Continuous (fun u : Space (d + 1) => B (init u)) := hBcont.comp continuous_init
    have homeg : Continuous (fun u : Space (d + 1) =>
        ccOmega (A (init u)) (B (init u)) (lastCoord u)) :=
      ccOmega_continuous hAcont' hBcont' continuous_lastCoord
        (fun u => hAB (init u)) (fun u => hAm (init u)) (fun u => hBm (init u))
    refine ⟨{ φ := fun u => snocPt (hX'.φ (init u))
                              (ccOmega (A (init u)) (B (init u)) (lastCoord u))
              ψ := fun p => snocPt (hX'.ψ (init p))
                              (ccHinv (A (hX'.ψ (init p))) (B (hX'.ψ (init p))) (lastCoord p))
              contφ := Continuous.comp continuous_snocPt ((Continuous.comp hX'.contφ continuous_init).prodMk homeg)
              contψ := ?_
              mapsTo := ?_
              left := ?_
              right := ?_ }⟩
    · -- continuity of `ψ` on `C`
      have h1 : ContinuousOn (fun p : Space (n + 1) => hX'.ψ (init p)) Cset :=
        ContinuousOn.comp hX'.contψ continuous_init.continuousOn (fun p hp => hp.1)
      have h2 : ContinuousOn (fun p : Space (n + 1) => A (hX'.ψ (init p))) Cset :=
        hAcont.comp_continuousOn h1
      have h3 : ContinuousOn (fun p : Space (n + 1) => B (hX'.ψ (init p))) Cset :=
        hBcont.comp_continuousOn h1
      have h4 : ContinuousOn (fun p : Space (n + 1) =>
          ccHinv (A (hX'.ψ (init p))) (B (hX'.ψ (init p))) (lastCoord p)) Cset := by
        refine ccHinv_continuousOn h2 h3 continuous_lastCoord.continuousOn
          (fun p _ => hAB _) (fun p hp => ?_) (fun p hp => ?_)
        · have h1 : hX'.φ (hX'.ψ (init p)) = init p := hX'.right (init p) hp.1
          simp only [hAdef, h1]
          exact ccEK_lt_ccK_of_lt hp.2.1
        · have h1 : hX'.φ (hX'.ψ (init p)) = init p := hX'.right (init p) hp.1
          simp only [hBdef, h1]
          exact ccK_lt_ccEK_of_lt hp.2.2
      exact Continuous.comp_continuousOn continuous_snocPt (h1.prodMk h4)
    · -- `φ` maps into the region
      intro u _
      have hx : hX'.φ (init u) ∈ X := hX'.mapsTo (mem_univ (init u))
      have hm := ccOmega_mem (hAm (init u)) (hBm (init u)) (hAB (init u)) (s := lastCoord u)
      have h2 : f (hX'.φ (init u)) < ((ccOmega (A (init u)) (B (init u)) (lastCoord u) : ℝ) : EReal) :=
        lt_of_ccEK_lt_ccK hm.1
      have h3 : ((ccOmega (A (init u)) (B (init u)) (lastCoord u) : ℝ) : EReal) < g (hX'.φ (init u)) :=
        lt_of_ccK_lt_ccEK hm.2
      refine ⟨?_, ?_, ?_⟩
      · simpa using hx
      · simpa only [init_snocPt, lastCoord_snocPt] using h2
      · simpa only [init_snocPt, lastCoord_snocPt] using h3
    · -- `ψ ∘ φ = id`
      intro u
      have key : ccHinv (A (init u)) (B (init u))
          (ccOmega (A (init u)) (B (init u)) (lastCoord u)) = lastCoord u :=
        ccHinv_ccOmega (hAm (init u)) (hBm (init u)) (hAB (init u))
      simp only [init_snocPt, lastCoord_snocPt, hX'.left, key, snocPt_init_lastCoord]
    · -- `φ ∘ ψ = id` on the cell
      intro p hp
      have h1 : hX'.φ (hX'.ψ (init p)) = init p := hX'.right (init p) hp.1
      have hlo : A (hX'.ψ (init p)) < ccK (lastCoord p) := by
        simp only [hAdef, h1]
        exact ccEK_lt_ccK_of_lt hp.2.1
      have hhi : ccK (lastCoord p) < B (hX'.ψ (init p)) := by
        simp only [hBdef, h1]
        exact ccK_lt_ccEK_of_lt hp.2.2
      have key := ccOmega_ccHinv (hAm (hX'.ψ (init p))) (hBm (hX'.ψ (init p)))
        (hAB (hX'.ψ (init p))) hlo hhi
      simp only [init_snocPt, lastCoord_snocPt, h1, key, snocPt_init_lastCoord]




end

#print axioms CountingOMinimal.IsCell.exists_cellChart
#print axioms CountingOMinimal.ccEK_continuous
#print axioms CountingOMinimal.ccOmega_ccHinv
#print axioms CountingOMinimal.CellChart.surjOn
