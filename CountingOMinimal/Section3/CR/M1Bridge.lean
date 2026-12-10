/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Bridge: a cell of `Space 1` is charted

Part of the cell-preservation / `CellRefine` chain of `docs/plan.md` §5o-octies;
swarm `smxdhmcy3` member `m4` (lemmas 2 and 3).
-/
import CountingOMinimal.Section3.CellChartDefinable

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 1. `σ` extended to `EReal`

`ccSig : ℝ → (0,1)` is a strictly increasing bijection.  Its unique strictly increasing extension
to `EReal` has `⊥ ↦ 0` and `⊤ ↦ 1`; it is what compares an `EReal` endpoint with a real number
inside a `ccOmega`-compressed interval. -/

/-- The extension of `σ` to `EReal`: `⊥ ↦ 0`, `↑s ↦ σ s`, `⊤ ↦ 1`. -/
def ccSigHat (x : EReal) : ℝ := if x = ⊥ then 0 else if x = ⊤ then 1 else ccSig x.toReal

theorem ccSigHat_bot : ccSigHat ⊥ = 0 := by simp [ccSigHat]

theorem ccSigHat_top : ccSigHat ⊤ = 1 := by simp [ccSigHat]

theorem ccSigHat_coe (s : ℝ) : ccSigHat (s : EReal) = ccSig s := by
  have h1 : ((s : EReal)) ≠ ⊥ := by simp
  have h2 : ((s : EReal)) ≠ ⊤ := by simp
  simp [ccSigHat, h1, h2]

theorem ccSigHat_mem (x : EReal) : 0 ≤ ccSigHat x ∧ ccSigHat x ≤ 1 := by
  rcases ereal_trichotomy x with rfl | ⟨y, rfl⟩ | rfl
  · rw [ccSigHat_bot]; norm_num
  · rw [ccSigHat_coe]; exact ⟨(ccSig_mem y).1.le, (ccSig_mem y).2.le⟩
  · rw [ccSigHat_top]; norm_num

theorem ccSigHat_strictMono : StrictMono ccSigHat := by
  intro a b hab
  rcases ereal_trichotomy a with rfl | ⟨x, rfl⟩ | rfl
  · rcases ereal_trichotomy b with rfl | ⟨y, rfl⟩ | rfl
    · exact absurd hab (lt_irrefl _)
    · rw [ccSigHat_bot, ccSigHat_coe]; exact (ccSig_mem y).1
    · rw [ccSigHat_bot, ccSigHat_top]; norm_num
  · rcases ereal_trichotomy b with rfl | ⟨y, rfl⟩ | rfl
    · exact absurd hab not_lt_bot
    · rw [ccSigHat_coe, ccSigHat_coe]
      exact ccSig_strictMono (EReal.coe_lt_coe_iff.1 hab)
    · rw [ccSigHat_coe, ccSigHat_top]; exact (ccSig_mem x).2
  · rcases ereal_trichotomy b with rfl | ⟨y, rfl⟩ | rfl
    · exact absurd hab not_lt_bot
    · exact absurd hab not_top_lt
    · exact absurd hab (lt_irrefl _)

/-- An `EReal` bound against a real number, read through `σ̂`. -/
theorem ccSigHat_lt_ccSig_iff {x : EReal} {s : ℝ} :
    x < (s : EReal) ↔ ccSigHat x < ccSig s := by
  constructor
  · intro h
    rw [← ccSigHat_coe]
    exact ccSigHat_strictMono h
  · intro h
    rcases ereal_trichotomy x with rfl | ⟨y, rfl⟩ | rfl
    · exact EReal.bot_lt_coe s
    · rw [ccSigHat_coe] at h
      exact EReal.coe_lt_coe_iff.2 (ccSig_strictMono.lt_iff_lt.1 h)
    · rw [ccSigHat_top] at h
      exact absurd h (not_lt.2 (ccSig_mem s).2.le)

/-- A real number against an `EReal` bound, read through `σ̂`. -/
theorem ccSig_lt_ccSigHat_iff {s : ℝ} {x : EReal} :
    (s : EReal) < x ↔ ccSig s < ccSigHat x := by
  constructor
  · intro h
    rw [← ccSigHat_coe]
    exact ccSigHat_strictMono h
  · intro h
    rcases ereal_trichotomy x with rfl | ⟨y, rfl⟩ | rfl
    · rw [ccSigHat_bot] at h
      exact absurd h (not_lt.2 (ccSig_mem s).1.le)
    · rw [ccSigHat_coe] at h
      exact EReal.coe_lt_coe_iff.2 (ccSig_strictMono.lt_iff_lt.1 h)
    · exact EReal.coe_lt_top s

/-! ## 2. The inverse of `κ̂` on `[-1,1]`

`ccEK : EReal → ℝ` is a strictly increasing bijection onto `[-1,1]` (`⊥ ↦ -1`, `⊤ ↦ 1`).
`ccEKinj` is its inverse; comparisons with real numbers read through it turn into comparisons of
`κ`-values, which is exactly what the compressed chart computes in. -/

/-- The inverse of `ccEK` on `[-1,1]`: `-1 ↦ ⊥`, `1 ↦ ⊤`, `w ↦ κ⁻¹ w`. -/
def ccEKinj (w : ℝ) : EReal :=
  if w = -1 then ⊥ else if w = 1 then ⊤ else ((ccKinv w : ℝ) : EReal)

theorem ccEK_ccEKinj {w : ℝ} (h1 : -1 ≤ w) (h2 : w ≤ 1) : ccEK (ccEKinj w) = w := by
  rcases lt_or_ge w 1 with hlt | hge
  · rcases lt_or_ge (-1 : ℝ) w with hgt | hle
    · rw [ccEKinj, if_neg (by linarith : w ≠ -1), if_neg (by linarith : w ≠ 1),
        ccEK_coe, ccK_ccKinv (abs_lt.2 ⟨hgt, hlt⟩)]
    · have hw : w = -1 := le_antisymm hle h1
      simp [ccEKinj, hw, ccEK_bot]
  · have hw : w = 1 := le_antisymm h2 hge
    subst hw
    rw [ccEKinj, if_neg (by norm_num : (1 : ℝ) ≠ -1), if_pos rfl, ccEK_top]

/-- `ccEKinj w < ↑v` for `w ∈ [-1,1]` is `w < κ v`. -/
theorem ccEKinj_lt_coe_iff {w : ℝ} (h1 : -1 ≤ w) (h2 : w ≤ 1) {v : ℝ} :
    ccEKinj w < (v : EReal) ↔ w < ccK v := by
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    rw [ccEKinj, if_pos rfl]
    exact iff_of_true (EReal.bot_lt_coe v) (by linarith [(ccK_mem v).1])
  · rcases eq_or_lt_of_le h2 with h' | h'
    · subst h'
      rw [ccEKinj, if_neg (by norm_num : (1 : ℝ) ≠ -1), if_pos rfl]
      exact iff_of_false not_top_lt (not_lt.2 (ccK_le_one v))
    · rw [ccEKinj, if_neg (ne_of_gt h), if_neg (ne_of_lt h'), EReal.coe_lt_coe_iff,
        ← ccK_strictMono.lt_iff_lt (a := ccKinv w) (b := v),
        ccK_ccKinv (abs_lt.2 ⟨h, h'⟩)]

/-- `↑v < ccEKinj w` for `w ∈ [-1,1]` is `κ v < w`. -/
theorem coe_lt_ccEKinj_iff {w : ℝ} (h1 : -1 ≤ w) (h2 : w ≤ 1) {v : ℝ} :
    (v : EReal) < ccEKinj w ↔ ccK v < w := by
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    rw [ccEKinj, if_pos rfl]
    exact iff_of_false not_lt_bot (not_lt.2 (ccK_neg_one_le v))
  · rcases eq_or_lt_of_le h2 with h' | h'
    · subst h'
      rw [ccEKinj, if_neg (by norm_num : (1 : ℝ) ≠ -1), if_pos rfl]
      exact iff_of_true (EReal.coe_lt_top v) (ccK_mem v).2
    · rw [ccEKinj, if_neg (ne_of_gt h), if_neg (ne_of_lt h'), EReal.coe_lt_coe_iff,
        ← ccK_strictMono.lt_iff_lt (a := v) (b := ccKinv w),
        ccK_ccKinv (abs_lt.2 ⟨h, h'⟩)]

theorem ccEKinj_strictMonoOn : StrictMonoOn ccEKinj (Icc (-1 : ℝ) 1) := by
  intro a ha b hb hab
  rw [← ccEK_strictMono.lt_iff_lt, ccEK_ccEKinj ha.1 ha.2, ccEK_ccEKinj hb.1 hb.2]
  exact hab

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 3. The image of an `EReal` interval under the compression `ccOmega A B` -/

theorem spaceOne_ext_m1 {x y : Space 1} (h : x 0 = y 0) : x = y := by
  funext i
  rw [Subsingleton.elim i 0]
  exact h

/-- **The image of an interval of `Space 1` under the compressed chart.**
For `-1 ≤ A < B ≤ 1` and `α < β` in `EReal`, the `ccOmega A B`-image of the interval cell
`{α < s < β}` is the interval cell whose `EReal` endpoints are the `κ̂`-inverses of the
`σ̂`-interpolated values `A + σ̂ α (B-A)`, `A + σ̂ β (B-A)`.  This is the `d = n = 1` case of
cell preservation for the compressed chart. -/
theorem image_ccOmega_Ioo {A B : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B)
    {α β : EReal} (hαβ : α < β) :
    (fun s : Space 1 => fun _ : Fin 1 => ccOmega A B (s 0)) ''
        {s : Space 1 | α < (s 0 : EReal) ∧ (s 0 : EReal) < β}
      = {v : Space 1 | ccEKinj (A + ccSigHat α * (B - A)) < (v 0 : EReal) ∧
          (v 0 : EReal) < ccEKinj (A + ccSigHat β * (B - A))} := by
  have hBA : 0 < B - A := by linarith
  have hαm := ccSigHat_mem α
  have hβm := ccSigHat_mem β
  have hmemα : -1 ≤ A + ccSigHat α * (B - A) ∧ A + ccSigHat α * (B - A) ≤ 1 := by
    constructor
    · nlinarith [hαm.1, hA]
    · nlinarith [hαm.2, hB]
  have hmemβ : -1 ≤ A + ccSigHat β * (B - A) ∧ A + ccSigHat β * (B - A) ≤ 1 := by
    constructor
    · nlinarith [hβm.1, hA]
    · nlinarith [hβm.2, hB]
  ext v
  constructor
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    have hκ : ccK (ccOmega A B (s 0)) = A + ccSig (s 0) * (B - A) := ccK_ccOmega hA hB hAB
    have hlt : ccSigHat α < ccSig (s 0) := ccSigHat_lt_ccSig_iff.1 hs1
    have hlt2 : ccSig (s 0) < ccSigHat β := ccSig_lt_ccSigHat_iff.1 hs2
    constructor
    · rw [ccEKinj_lt_coe_iff hmemα.1 hmemα.2]
      show A + ccSigHat α * (B - A) < ccK (ccOmega A B (s 0))
      rw [hκ]
      linarith [mul_lt_mul_of_pos_right hlt hBA]
    · rw [coe_lt_ccEKinj_iff hmemβ.1 hmemβ.2]
      show ccK (ccOmega A B (s 0)) < A + ccSigHat β * (B - A)
      rw [hκ]
      linarith [mul_lt_mul_of_pos_right hlt2 hBA]
  · rintro ⟨hlo, hhi⟩
    have h1 : A + ccSigHat α * (B - A) < ccK (v 0) := (ccEKinj_lt_coe_iff hmemα.1 hmemα.2).1 hlo
    have h2 : ccK (v 0) < A + ccSigHat β * (B - A) :=
      (coe_lt_ccEKinj_iff hmemβ.1 hmemβ.2).1 hhi
    set t : ℝ := (ccK (v 0) - A) / (B - A) with htdef
    have ht1 : ccSigHat α < t := by
      rw [htdef, lt_div_iff₀ hBA]; linarith
    have ht2 : t < ccSigHat β := by
      rw [htdef, div_lt_iff₀ hBA]; linarith
    have ht0 : 0 < t := lt_of_le_of_lt hαm.1 ht1
    have ht1' : t < 1 := lt_of_lt_of_le ht2 hβm.2
    refine ⟨fun _ : Fin 1 => ccSigInv t, ⟨?_, ?_⟩, ?_⟩
    · rw [ccSigHat_lt_ccSig_iff, ccSig_ccSigInv ht0 ht1']; exact ht1
    · rw [ccSig_lt_ccSigHat_iff, ccSig_ccSigInv ht0 ht1']; exact ht2
    · funext i
      rw [Subsingleton.elim i 0]
      show ccOmega A B (ccSigInv t) = v 0
      have hkey : A + ccSig (ccSigInv t) * (B - A) = ccK (v 0) := by
        rw [ccSig_ccSigInv ht0 ht1', htdef]
        field_simp
        ring
      rw [ccOmega, hkey, ccKinv_ccK]

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 4. Cell preservation for a chart, and the two easy canonical charts -/

/-- A `CellChart` **preserves cells** when the image of every cell of `Space d` is a cell of
`Space n`.  This is the conclusion of lemma 2 of the four, in the form the induction proves it:
it is a property of the particular chart produced by the recursion. -/
def PreservesCells (S : OMinStructure) {n d : ℕ} {C : Set (Space n)} (c : CellChart n d C) :
    Prop :=
  ∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e', IsCell S n (c.φ '' E) e'

/-- The chart of the `point` constructor: the constant map `Space 0 → {r}`. -/
def pointChart (r : ℝ) : CellChart 1 0 {x : Space 1 | x 0 = r} where
  φ := fun _ => fun _ => r
  ψ := fun _ => fun i => i.elim0
  contφ := continuous_const
  contψ := continuous_const.continuousOn
  mapsTo := fun _ _ => rfl
  left := fun u => by funext i; exact i.elim0
  right := fun p hp => by funext i; rw [Subsingleton.elim i 0]; exact hp.symm

/-- The chart of the `interval` constructor: the `Ω`-compressed map `ℝ → (a,b)`. -/
def intervalChart (a b : EReal) (hab : a < b) :
    CellChart 1 1 {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} where
  φ := fun s => fun _ => ccOmega (ccEK a) (ccEK b) (s 0)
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
      (ccEK_lt_ccK_of_lt hp.1) (ccK_lt_ccEK_of_lt hp.2)

theorem pointChart_definable (r : ℝ) :
    S.Definable (0 + 1) (graphOf (pointChart r).φ) :=
  graphOf_of_dmapOn_univ (dmapOn_const S (definable_univ S 0) (fun _ : Fin 1 => r))

theorem intervalChart_definable (a b : EReal) (hab : a < b) :
    S.Definable (1 + 1) (graphOf (intervalChart a b hab).φ) :=
  graphOf_of_dmapOn_univ
    (dmapOn_ccOmega_const (S := S) (ccEK_mem a).1 (ccEK_mem b).2 (ccEK_strictMono hab))

/-- **Cell preservation for the `point` chart.**  `Space 0` carries no cells, so this is
vacuous. -/
theorem pointChart_preserves (r : ℝ) : PreservesCells S (pointChart r) := by
  intro E e hE
  exact (isCell_zero_false hE).elim

/-- **Cell preservation for the `interval` chart**: the image of a point is a point, and the
image of an interval is the interval of `image_ccOmega_Ioo`. -/
theorem intervalChart_preserves (a b : EReal) (hab : a < b) :
    PreservesCells S (intervalChart a b hab) := by
  have hA : -1 ≤ ccEK a := (ccEK_mem a).1
  have hB : ccEK b ≤ 1 := (ccEK_mem b).2
  have hAB : ccEK a < ccEK b := ccEK_strictMono hab
  intro E e hE
  cases hE with
  | point r =>
      refine ⟨0, ?_⟩
      have hsing : ∀ s : ℝ, {x : Space 1 | x 0 = s} = {(fun _ : Fin 1 => s)} := by
        intro s
        ext x
        simp only [mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun h => spaceOne_ext_m1 h, fun h => by rw [h]⟩
      have hφr : (intervalChart a b hab).φ (fun _ : Fin 1 => r)
          = fun _ : Fin 1 => ccOmega (ccEK a) (ccEK b) r := rfl
      have himg : (intervalChart a b hab).φ '' {x : Space 1 | x 0 = r}
          = {x : Space 1 | x 0 = ccOmega (ccEK a) (ccEK b) r} := by
        rw [hsing r, hsing (ccOmega (ccEK a) (ccEK b) r), Set.image_singleton, hφr]
      exact himg ▸ IsCell.point (ccOmega (ccEK a) (ccEK b) r)
  | interval a' b' hab' =>
      refine ⟨1, ?_⟩
      have hmemα : -1 ≤ ccEK a + ccSigHat a' * (ccEK b - ccEK a) ∧
          ccEK a + ccSigHat a' * (ccEK b - ccEK a) ≤ 1 := by
        have h := ccSigHat_mem a'
        constructor
        · nlinarith [h.1, hA]
        · nlinarith [h.2, hB]
      have hmemβ : -1 ≤ ccEK a + ccSigHat b' * (ccEK b - ccEK a) ∧
          ccEK a + ccSigHat b' * (ccEK b - ccEK a) ≤ 1 := by
        have h := ccSigHat_mem b'
        constructor
        · nlinarith [h.1, hA]
        · nlinarith [h.2, hB]
      have hCD : ccEKinj (ccEK a + ccSigHat a' * (ccEK b - ccEK a))
          < ccEKinj (ccEK a + ccSigHat b' * (ccEK b - ccEK a)) := by
        refine ccEKinj_strictMonoOn hmemα hmemβ ?_
        have h : ccSigHat a' < ccSigHat b' := ccSigHat_strictMono hab'
        nlinarith
      have himg := image_ccOmega_Ioo hA hB hAB hab'
      exact himg ▸ IsCell.interval _ _ hCD
  | graph hX _ _ => exact (isCell_zero_false hX).elim
  | ivl hX _ _ _ _ _ => exact (isCell_zero_false hX).elim

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 5. The preservation induction

Lemma 2 of the four is the statement that the chart handed by the recursion sends cells to cells.
Since `CellChart` is a structure and `IsCell` is a `Prop`, the chart cannot be extracted *as a
function* of the cell proof (no large elimination out of `Prop`); the statement is therefore
proved in `∃`-form, simultaneously with the definability of the chart: that is exactly the shape
the consumer (`CellRefine`, lemma 3) needs, and it replaces
`IsCell.exists_definableCellChart`.

The `graph` and `ivl` steps are hypotheses here (as `ivl` was in
`IsCell.exists_definableCellChart_of_ivl`); `point` and `interval` are proved above. -/

theorem IsCell.exists_definableCellChart_image_of_steps
    (hgraph : ∀ {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
      (_hf : ContinuousOn f X)
      (_hd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
      (_ih : ∃ c' : CellChart n d X, S.Definable (d + n) (graphOf c'.φ) ∧ PreservesCells S c'),
      ∃ c : CellChart (n + 1) d {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)},
        S.Definable (d + (n + 1)) (graphOf c.φ) ∧ PreservesCells S c)
    (hivl : ∀ {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
      (_hf : ContinuousOn f X) (_hg : ContinuousOn g X)
      (_hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) = (lastCoord p : EReal)})
      (_hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        g (init p) = (lastCoord p : EReal)})
      (_hfg : ∀ x ∈ X, f x < g x)
      (_ih : ∃ c' : CellChart n d X, S.Definable (d + n) (graphOf c'.φ) ∧ PreservesCells S c'),
      ∃ c : CellChart (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
        S.Definable ((d + 1) + (n + 1)) (graphOf c.φ) ∧ PreservesCells S c) :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      ∃ c : CellChart n d C, S.Definable (d + n) (graphOf c.φ) ∧ PreservesCells S c := by
  intro n d C hC
  induction hC with
  | point r => exact ⟨pointChart r, pointChart_definable r, pointChart_preserves r⟩
  | interval a b hab =>
      exact ⟨intervalChart a b hab, intervalChart_definable a b hab, intervalChart_preserves a b hab⟩
  | graph hX hf hd ih => exact hgraph hf hd ih
  | ivl hX hf hg hfd hgd hfg ih => exact hivl hf hg hfd hgd hfg ih

/-- **Lemma 2 of the four, in the form lemma 3 consumes**: a chart of the cell whose map is
definable (hence `DMapOn`), together with cell preservation.  The chart itself carries the
continuity of `φ`, the continuity of `ψ` on `C` and both inverse laws. -/
theorem IsCell.exists_chart_preserving_of_steps
    (hgraph : ∀ {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
      (_hf : ContinuousOn f X)
      (_hd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
      (_ih : ∃ c' : CellChart n d X, S.Definable (d + n) (graphOf c'.φ) ∧ PreservesCells S c'),
      ∃ c : CellChart (n + 1) d {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)},
        S.Definable (d + (n + 1)) (graphOf c.φ) ∧ PreservesCells S c)
    (hivl : ∀ {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
      (_hf : ContinuousOn f X) (_hg : ContinuousOn g X)
      (_hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) = (lastCoord p : EReal)})
      (_hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        g (init p) = (lastCoord p : EReal)})
      (_hfg : ∀ x ∈ X, f x < g x)
      (_ih : ∃ c' : CellChart n d X, S.Definable (d + n) (graphOf c'.φ) ∧ PreservesCells S c'),
      ∃ c : CellChart (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
        S.Definable ((d + 1) + (n + 1)) (graphOf c.φ) ∧ PreservesCells S c) :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      ∃ c : CellChart n d C, DMapOn S univ c.φ ∧ PreservesCells S c := by
  intro n d C hC
  obtain ⟨c, hdef, himg⟩ := IsCell.exists_definableCellChart_image_of_steps hgraph hivl hC
  exact ⟨c, dmapOn_univ_of_graphOf hdef, himg⟩

#print axioms CountingOMinimal.ccSigHat_strictMono
#print axioms CountingOMinimal.ccEKinj_lt_coe_iff
#print axioms CountingOMinimal.image_ccOmega_Ioo
#print axioms CountingOMinimal.intervalChart_definable
#print axioms CountingOMinimal.pointChart_preserves
#print axioms CountingOMinimal.intervalChart_preserves
#print axioms CountingOMinimal.IsCell.exists_definableCellChart_image_of_steps
#print axioms CountingOMinimal.IsCell.exists_chart_preserving_of_steps

end
end CountingOMinimal
