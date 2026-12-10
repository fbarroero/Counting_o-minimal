/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Parameterizations of o-minimal cells (Barroero--Widmer §3, Definition 3.9)

Member m4 of swarm smxc8mwyn, direction d9.
-/
import CountingOMinimal.Section3.CellsDefinable

open Set Function
namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. The open unit cube -/

theorem mem_unitCube {d : ℕ} {x : Space d} :
    x ∈ unitCube d ↔ ∀ i : Fin d, 0 < x i ∧ x i < 1 := Iff.rfl

/-- Membership in the cube, split off the last coordinate. -/
theorem mem_unitCube_succ {d : ℕ} {p : Space (d + 1)} :
    p ∈ unitCube (d + 1) ↔ init p ∈ unitCube d ∧ 0 < lastCoord p ∧ lastCoord p < 1 := by
  constructor
  · intro hp
    exact ⟨fun i => hp (Fin.castSucc i), hp (Fin.last d)⟩
  · rintro ⟨h1, h2, h3⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨h2, h3⟩
    · exact h1 j

/-- The cube of dimension zero is the one-point space. -/
theorem unitCube_zero : unitCube 0 = univ := by
  ext x
  simp [mem_unitCube]

/-! ## 2. An `EReal`-valued interpolation -/

/-- A definable (semialgebraic) surjection `(0,1) → (a,b)` for `a < b` in `EReal`, written so that
each of the four cases `a = ⊥` / `a ∈ ℝ`, `b = ⊤` / `b ∈ ℝ` is an explicit rational function.
Used to parametrize the region between two `EReal`-valued functions. -/
def ereInterp (a b : EReal) (t : ℝ) : ℝ :=
  if b = ⊤ then
    (if a = ⊥ then (1 - t) / t - t / (1 - t) else a.toReal + t / (1 - t))
  else
    (if a = ⊥ then b.toReal - (1 - t) / t else a.toReal + t * (b.toReal - a.toReal))

theorem ereInterp_bot_top (t : ℝ) : ereInterp ⊥ ⊤ t = (1 - t) / t - t / (1 - t) := by
  simp [ereInterp]

theorem ereInterp_coe_top (a t : ℝ) : ereInterp (a : EReal) ⊤ t = a + t / (1 - t) := by
  have h : ((a : EReal)) ≠ ⊥ := by simp
  simp [ereInterp, h, EReal.toReal_coe]

theorem ereInterp_bot_coe (b t : ℝ) : ereInterp ⊥ (b : EReal) t = b - (1 - t) / t := by
  have h : ((b : EReal)) ≠ ⊤ := by simp
  simp [ereInterp, h, EReal.toReal_coe]

theorem ereInterp_coe_coe (a b t : ℝ) :
    ereInterp (a : EReal) (b : EReal) t = a + t * (b - a) := by
  have h₁ : ((a : EReal)) ≠ ⊥ := by simp
  have h₂ : ((b : EReal)) ≠ ⊤ := by simp
  simp [ereInterp, h₁, h₂, EReal.toReal_coe]

/-- **The interpolation stays inside `(a,b)`.** -/
theorem ereInterp_mem {a b : EReal} (hab : a < b) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    a < ((ereInterp a b t : ℝ) : EReal) ∧ ((ereInterp a b t : ℝ) : EReal) < b := by
  have hb_ne_bot : b ≠ ⊥ := by rintro rfl; exact absurd hab (by simp)
  have ha_ne_top : a ≠ ⊤ := by rintro rfl; exact absurd hab (by simp)
  rcases eq_or_ne b ⊤ with hb | hb
  · subst hb
    rcases eq_or_ne a ⊥ with ha | ha
    · subst ha
      rw [ereInterp_bot_top]
      exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
    · have hcoea : (a.toReal : EReal) = a := EReal.coe_toReal ha_ne_top ha
      rw [← hcoea, ereInterp_coe_top]
      have hpos : 0 < t / (1 - t) := by positivity
      exact ⟨by rw [EReal.coe_lt_coe_iff]; linarith, EReal.coe_lt_top _⟩
  · rcases eq_or_ne a ⊥ with ha | ha
    · subst ha
      have hcoeb : (b.toReal : EReal) = b := EReal.coe_toReal hb hb_ne_bot
      rw [← hcoeb, ereInterp_bot_coe]
      have hpos : 0 < (1 - t) / t := by positivity
      exact ⟨EReal.bot_lt_coe _, by rw [EReal.coe_lt_coe_iff]; linarith⟩
    · have hcoea : (a.toReal : EReal) = a := EReal.coe_toReal ha_ne_top ha
      have hcoeb : (b.toReal : EReal) = b := EReal.coe_toReal hb hb_ne_bot
      have hlt : a.toReal < b.toReal := by
        rw [← EReal.coe_lt_coe_iff, hcoea, hcoeb]; exact hab
      rw [← hcoea, ← hcoeb, ereInterp_coe_coe]
      constructor
      · rw [EReal.coe_lt_coe_iff]; nlinarith
      · rw [EReal.coe_lt_coe_iff]; nlinarith

/-- `(1-t)/t - t/(1-t)` is surjective onto `ℝ` on `(0,1)`. -/
theorem exists_interp_bot_top (y : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1 - t) / t - t / (1 - t) = y := by
  have hsq : Real.sqrt (y ^ 2 + 4) ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hpos : 0 < Real.sqrt (y ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hgt : y < Real.sqrt (y ^ 2 + 4) := by nlinarith
  set u : ℝ := (Real.sqrt (y ^ 2 + 4) - y) / 2 with hu_def
  have hu : 0 < u := by rw [hu_def]; linarith
  have hu_eq : u ^ 2 + y * u = 1 := by rw [hu_def]; nlinarith
  refine ⟨u / (1 + u), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · have hu1 : (1 + u) ≠ 0 := by positivity
    have e1 : (1 - u / (1 + u)) / (u / (1 + u)) = 1 / u := by
      field_simp
      ring
    have e2 : (u / (1 + u)) / (1 - u / (1 + u)) = u := by
      field_simp
      ring
    rw [e1, e2]
    field_simp
    linarith

/-- **The interpolation is onto `(a,b)`.** -/
theorem ereInterp_surj {a b : EReal} (hab : a < b) {y : ℝ}
    (hlo : a < (y : EReal)) (hhi : (y : EReal) < b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ereInterp a b t = y := by
  have hb_ne_bot : b ≠ ⊥ := by rintro rfl; exact absurd hab (by simp)
  have ha_ne_top : a ≠ ⊤ := by rintro rfl; exact absurd hab (by simp)
  rcases eq_or_ne b ⊤ with hb | hb
  · subst hb
    rcases eq_or_ne a ⊥ with ha | ha
    · subst ha
      obtain ⟨t, h0, h1, ht⟩ := exists_interp_bot_top y
      exact ⟨t, h0, h1, by rw [ereInterp_bot_top]; exact ht⟩
    · have hcoea : (a.toReal : EReal) = a := EReal.coe_toReal ha_ne_top ha
      have hlt : a.toReal < y := by rw [← EReal.coe_lt_coe_iff, hcoea]; exact hlo
      have hd : 0 < y - a.toReal := by linarith
      have hne : (1 + (y - a.toReal)) ≠ 0 := by positivity
      refine ⟨(y - a.toReal) / (1 + (y - a.toReal)), by positivity, ?_, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · have e : (y - a.toReal) / (1 + (y - a.toReal)) /
            (1 - (y - a.toReal) / (1 + (y - a.toReal))) = y - a.toReal := by
          field_simp
          ring
        rw [← hcoea, ereInterp_coe_top]
        simp only [EReal.toReal_coe]
        rw [e]
        ring
  · rcases eq_or_ne a ⊥ with ha | ha
    · subst ha
      have hcoeb : (b.toReal : EReal) = b := EReal.coe_toReal hb hb_ne_bot
      have hlt : y < b.toReal := by rw [← EReal.coe_lt_coe_iff, hcoeb]; exact hhi
      have hd : 0 < b.toReal - y := by linarith
      have hne : (1 + (b.toReal - y)) ≠ 0 := by positivity
      refine ⟨1 / (1 + (b.toReal - y)), by positivity, ?_, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · have e : (1 - 1 / (1 + (b.toReal - y))) / (1 / (1 + (b.toReal - y)))
            = b.toReal - y := by
          field_simp
          ring
        rw [← hcoeb, ereInterp_bot_coe]
        simp only [EReal.toReal_coe]
        rw [e]
        ring
    · have hcoea : (a.toReal : EReal) = a := EReal.coe_toReal ha_ne_top ha
      have hcoeb : (b.toReal : EReal) = b := EReal.coe_toReal hb hb_ne_bot
      have hlt1 : a.toReal < y := by rw [← EReal.coe_lt_coe_iff, hcoea]; exact hlo
      have hlt2 : y < b.toReal := by rw [← EReal.coe_lt_coe_iff, hcoeb]; exact hhi
      have hne : b.toReal - a.toReal ≠ 0 := by linarith
      refine ⟨(y - a.toReal) / (b.toReal - a.toReal), by apply div_pos <;> linarith, ?_, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · rw [← hcoea, ← hcoeb, ereInterp_coe_coe]
        simp only [EReal.toReal_coe]
        field_simp
        ring


/-- The interpolation made total by sending points outside `(0,1)` to `0`. -/
def ereInterpOn (a b : EReal) (t : ℝ) : ℝ := if 0 < t ∧ t < 1 then ereInterp a b t else 0

theorem ereInterpOn_eq {a b : EReal} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ereInterpOn a b t = ereInterp a b t := by
  show (if 0 < t ∧ t < 1 then ereInterp a b t else 0) = _
  rw [if_pos ⟨h0, h1⟩]

theorem ereInterpOn_eq_zero {a b : EReal} {t : ℝ} (h : ¬ (0 < t ∧ t < 1)) :
    ereInterpOn a b t = 0 := by
  show (if 0 < t ∧ t < 1 then ereInterp a b t else 0) = 0
  rw [if_neg h]

theorem ereInterpOn_mem {a b : EReal} (hab : a < b) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    a < ((ereInterpOn a b t : ℝ) : EReal) ∧ ((ereInterpOn a b t : ℝ) : EReal) < b := by
  rw [ereInterpOn_eq h0 h1]
  exact ereInterp_mem hab h0 h1

theorem ereInterpOn_surj {a b : EReal} (hab : a < b) {y : ℝ}
    (hlo : a < (y : EReal)) (hhi : (y : EReal) < b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ereInterpOn a b t = y := by
  obtain ⟨t, h0, h1, ht⟩ := ereInterp_surj hab hlo hhi
  exact ⟨t, h0, h1, by rw [ereInterpOn_eq h0 h1]; exact ht⟩

/-! ## 3. The `toReal` graph of an `EReal`-valued definable function -/

/-- The last coordinate is `0`. -/
theorem param_definable_lastCoord_zero (n : ℕ) :
    S.Definable (n + 1) {p : Space (n + 1) | lastCoord p = 0} := by
  have h := definable_coordMap_preimage S (N := 1) (N' := n + 1) (fun _ : Fin 1 => Fin.last n)
    (S.definable_point 0)
  convert h using 2
  ext p
  simp [coordMap, lastCoord]

/-- A polynomial equation defines a definable set. -/
theorem param_definable_poly_eq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    S.Definable n {x : Space n | MvPolynomial.eval x p = 0} :=
  S.semialgebraic n (IsSemialgebraic.zero p)

/-- A polynomial inequality defines a definable set. -/
theorem param_definable_poly_lt {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    S.Definable n {x : Space n | MvPolynomial.eval x p < 0} :=
  S.semialgebraic n (IsSemialgebraic.lt p)

/-- Coordinates `i < j`. -/
theorem param_definable_coordLt {N : ℕ} (i j : Fin N) :
    S.Definable N {x : Space N | x i < x j} := by
  have h := definable_coordMap_preimage S (N := 2) (N' := N)
    (fun r : Fin 2 => if r = 0 then i else j) (S.definable_lt)
  convert h using 2
  ext x
  simp [coordMap]

/-- **The graph of `x ↦ (f x).toReal` is definable** when `f` never takes the value `⊥`. -/
theorem param_definable_ereal_toReal_bot {n : ℕ} {X : Set (Space n)} {f : Space n → EReal}
    (hX : S.Definable n X)
    (hf : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)})
    (hne : ∀ x ∈ X, f x ≠ ⊥) :
    S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = (f (init p)).toReal} := by
  have htop : S.Definable n {x : Space n | x ∈ X ∧ f x = ⊤} :=
    definable_ereal_top hX hf hne
  have htopcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ {x : Space n | x ∈ X ∧ f x = ⊤}} :=
    S.definable_cons n htop
  have hzero : S.Definable (n + 1) {p : Space (n + 1) | lastCoord p = 0} :=
    param_definable_lastCoord_zero n
  have h1 : S.Definable (n + 1)
      ({p : Space (n + 1) | init p ∈ {x : Space n | x ∈ X ∧ f x = ⊤}} ∩
        {p : Space (n + 1) | lastCoord p = 0}) :=
    lemma_3_1_i_proof S htopcyl hzero
  have hunion := S.definable_union (n + 1) h1 hf
  convert hunion using 2
  ext p
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
  constructor
  · rintro ⟨hx, hval⟩
    by_cases hb : f (init p) = ⊤
    · refine Or.inl ⟨⟨hx, hb⟩, ?_⟩
      show lastCoord p = 0
      rw [hval, hb]
      rfl
    · refine Or.inr ⟨hx, ?_⟩
      rw [hval]
      exact EReal.coe_toReal hb (hne (init p) hx)
  · rintro (⟨⟨hx, hb⟩, h0⟩ | ⟨hx, hval⟩)
    · refine ⟨hx, ?_⟩
      rw [h0, hb]
      rfl
    · refine ⟨hx, ?_⟩
      rw [← hval]
      exact (EReal.toReal_coe (lastCoord p)).symm

/-- **The graph of `x ↦ (f x).toReal` is definable** when `f` never takes the value `⊤`. -/
theorem param_definable_ereal_toReal_top {n : ℕ} {X : Set (Space n)} {f : Space n → EReal}
    (hX : S.Definable n X)
    (hf : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)})
    (hne : ∀ x ∈ X, f x ≠ ⊤) :
    S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = (f (init p)).toReal} := by
  have hbot : S.Definable n {x : Space n | x ∈ X ∧ f x = ⊥} :=
    definable_ereal_bot hX hf hne
  have hbotcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ {x : Space n | x ∈ X ∧ f x = ⊥}} :=
    S.definable_cons n hbot
  have hzero : S.Definable (n + 1) {p : Space (n + 1) | lastCoord p = 0} :=
    param_definable_lastCoord_zero n
  have h1 : S.Definable (n + 1)
      ({p : Space (n + 1) | init p ∈ {x : Space n | x ∈ X ∧ f x = ⊥}} ∩
        {p : Space (n + 1) | lastCoord p = 0}) :=
    lemma_3_1_i_proof S hbotcyl hzero
  have hunion := S.definable_union (n + 1) h1 hf
  convert hunion using 2
  ext p
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
  constructor
  · rintro ⟨hx, hval⟩
    by_cases hb : f (init p) = ⊥
    · refine Or.inl ⟨⟨hx, hb⟩, ?_⟩
      show lastCoord p = 0
      rw [hval, hb]
      rfl
    · refine Or.inr ⟨hx, ?_⟩
      rw [hval]
      exact EReal.coe_toReal (hne (init p) hx) hb
  · rintro (⟨⟨hx, hb⟩, h0⟩ | ⟨hx, hval⟩)
    · refine ⟨hx, ?_⟩
      rw [h0, hb]
      rfl
    · refine ⟨hx, ?_⟩
      rw [← hval]
      exact (EReal.toReal_coe (lastCoord p)).symm

/-! ## 4. Coordinate conditions -/

theorem param_definable_coord_pos {N : ℕ} (i : Fin N) :
    S.Definable N {x : Space N | 0 < x i} := by
  have h := param_definable_poly_lt (S := S) (n := N) (-MvPolynomial.X i)
  convert h using 2
  ext x
  simp [MvPolynomial.eval_neg, MvPolynomial.eval_X]

theorem param_definable_coord_lt_one {N : ℕ} (i : Fin N) :
    S.Definable N {x : Space N | x i < 1} := by
  have h := param_definable_poly_lt (S := S) (n := N)
    (MvPolynomial.X i - MvPolynomial.C 1)
  convert h using 2
  ext x
  simp

theorem param_definable_coord_zero {N : ℕ} (i : Fin N) :
    S.Definable N {x : Space N | x i = 0} := by
  have h := param_definable_poly_eq (S := S) (n := N) (MvPolynomial.X i)
  convert h using 2
  ext x
  simp


/-! ## 5. Coordinate computations for `snocPt (pair a (pair b c)) y` -/

theorem param_pair_coord0 {A B C : ℝ} :
    (pair (fun _ : Fin 1 => A) (pair (fun _ : Fin 1 => B) (fun _ : Fin 1 => C)) : Space 3)
      (0 : Fin 3) = A := by
  have h := Fin.append_left (fun _ : Fin 1 => A)
    (Fin.append (fun _ : Fin 1 => B) (fun _ : Fin 1 => C)) (0 : Fin 1)
  simpa [pair] using h

theorem param_pair_coord1 {A B C : ℝ} :
    (pair (fun _ : Fin 1 => A) (pair (fun _ : Fin 1 => B) (fun _ : Fin 1 => C)) : Space 3)
      (1 : Fin 3) = B := by
  have h := Fin.append_right (fun _ : Fin 1 => A)
    (Fin.append (fun _ : Fin 1 => B) (fun _ : Fin 1 => C)) (0 : Fin 2)
  have h2 := Fin.append_left (fun _ : Fin 1 => B) (fun _ : Fin 1 => C) (0 : Fin 1)
  simpa [pair] using h.trans h2

theorem param_pair_coord2 {A B C : ℝ} :
    (pair (fun _ : Fin 1 => A) (pair (fun _ : Fin 1 => B) (fun _ : Fin 1 => C)) : Space 3)
      (2 : Fin 3) = C := by
  have h := Fin.append_right (fun _ : Fin 1 => A)
    (Fin.append (fun _ : Fin 1 => B) (fun _ : Fin 1 => C)) (1 : Fin 2)
  have h2 := Fin.append_right (fun _ : Fin 1 => B) (fun _ : Fin 1 => C) (0 : Fin 1)
  simpa [pair] using h.trans h2

theorem param_phi_coord0 {A B C y : ℝ} :
    (snocPt (pair (fun _ : Fin 1 => A) (pair (fun _ : Fin 1 => B) (fun _ : Fin 1 => C)) : Space 3)
      y : Space 4) (0 : Fin 4) = A := by
  simp only [snocPt]
  split_ifs with h
  · simpa using param_pair_coord0 (A := A) (B := B) (C := C)
  · exfalso; norm_num at h

theorem param_phi_coord1 {A B C y : ℝ} :
    (snocPt (pair (fun _ : Fin 1 => A) (pair (fun _ : Fin 1 => B) (fun _ : Fin 1 => C)) : Space 3)
      y : Space 4) (1 : Fin 4) = B := by
  simp only [snocPt]
  split_ifs with h
  · simpa using param_pair_coord1 (A := A) (B := B) (C := C)
  · exfalso; norm_num at h

theorem param_phi_coord2 {A B C y : ℝ} :
    (snocPt (pair (fun _ : Fin 1 => A) (pair (fun _ : Fin 1 => B) (fun _ : Fin 1 => C)) : Space 3)
      y : Space 4) (2 : Fin 4) = C := by
  simp only [snocPt]
  split_ifs with h
  · simpa using param_pair_coord2 (A := A) (B := B) (C := C)
  · exfalso; norm_num at h

theorem param_phi_coord3 {A B C y : ℝ} :
    (snocPt (pair (fun _ : Fin 1 => A) (pair (fun _ : Fin 1 => B) (fun _ : Fin 1 => C)) : Space 3)
      y : Space 4) (3 : Fin 4) = y := by
  simp [snocPt]

/-! ## 6. The four real interpolation identities -/

theorem param_interp_ff_eq {s r t y : ℝ} :
    (y = s + t * (r - s)) ↔ (y - s - t * (r - s) = 0) := by
  constructor <;> intro h <;> linarith

theorem param_interp_bt_eq {t y : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (y = (1 - t) / t - t / (1 - t)) ↔ (y * t * (1 - t) = (1 - t) * (1 - t) - t * t) := by
  have ht0 : t ≠ 0 := ne_of_gt h0
  have ht1 : 1 - t ≠ 0 := by linarith
  constructor
  · intro h; rw [h]; field_simp
  · intro h
    have hden : t * (1 - t) ≠ 0 := by positivity
    have : y = ((1 - t) * (1 - t) - t * t) / (t * (1 - t)) := by
      field_simp
      linarith
    rw [this]
    field_simp

theorem param_interp_bg_eq {t y r : ℝ} (h0 : 0 < t) :
    (y = r - (1 - t) / t) ↔ (y * t = r * t - (1 - t)) := by
  have ht0 : t ≠ 0 := ne_of_gt h0
  constructor
  · intro h; rw [h]; field_simp
  · intro h
    have : y = (r * t - (1 - t)) / t := by
      field_simp
      linarith
    rw [this]
    field_simp

theorem param_interp_ft_eq {t y s : ℝ} (h1 : t < 1) :
    (y = s + t / (1 - t)) ↔ (y * (1 - t) = s * (1 - t) + t) := by
  have ht1 : 1 - t ≠ 0 := by linarith
  constructor
  · intro h; rw [h]; field_simp
  · intro h
    have : y = (s * (1 - t) + t) / (1 - t) := by
      field_simp
      linarith
    rw [this]
    field_simp


/-! ## 7. The interpolation map of a definable family -/

/-- The parameter map `u ↦ ((f (init u)).toReal, (g (init u)).toReal, lastCoord u)`. -/
def paramPhi {n : ℕ} (f g : Space n → EReal) : Space (n + 1) → Space 3 :=
  fun u => pair (fun _ : Fin 1 => (f (init u)).toReal)
    (pair (fun _ : Fin 1 => (g (init u)).toReal) (fun _ : Fin 1 => lastCoord u))

theorem paramPhi_coord0 {n : ℕ} (f g : Space n → EReal) (u : Space (n + 1)) :
    (paramPhi f g u) 0 = (f (init u)).toReal :=
  param_pair_coord0

theorem paramPhi_coord1 {n : ℕ} (f g : Space n → EReal) (u : Space (n + 1)) :
    (paramPhi f g u) 1 = (g (init u)).toReal :=
  param_pair_coord1

theorem paramPhi_coord2 {n : ℕ} (f g : Space n → EReal) (u : Space (n + 1)) :
    (paramPhi f g u) 2 = lastCoord u :=
  param_pair_coord2

/-- Index map `Fin (n+1) → Fin ((n+1)+3)` sending the first `n` coordinates to themselves and the
last one to coordinate `c`. -/
def paramE (n : ℕ) (c : ℕ) (hc : c < (n + 1) + 3) (i : Fin (n + 1)) : Fin ((n + 1) + 3) :=
  if h : (i : ℕ) < n then ⟨(i : ℕ), by have := i.isLt; omega⟩ else ⟨c, hc⟩

theorem param_init_coordMap_paramE {n c : ℕ} (hc : c < (n + 1) + 3) (q : Space ((n + 1) + 3)) :
    init (coordMap (paramE n c hc) q) = init (fst q) := by
  funext i
  simp only [init, coordMap, fst, paramE, Fin.val_castSucc, i.isLt, dite_true]
  try congr 1

theorem param_lastCoord_coordMap_paramE {n c : ℕ} (hc : c < (n + 1) + 3)
    (q : Space ((n + 1) + 3)) :
    lastCoord (coordMap (paramE n c hc) q) = q ⟨c, hc⟩ := by
  simp only [lastCoord, coordMap, paramE, Fin.val_last, Nat.lt_irrefl, dite_false]

theorem param_fst_snd_coord0 {n : ℕ} (q : Space ((n + 1) + 3)) :
    (fst (m := 1) (n := 2) (snd (m := n + 1) (n := 3) q) : Space 1) 0
      = q ⟨n + 1, by omega⟩ := by
  simp only [fst, snd]
  try exact congrArg q (Fin.ext (by simp))

theorem param_fst_snd_coord1 {n : ℕ} (q : Space ((n + 1) + 3)) :
    (fst (m := 1) (n := 1) (snd (m := 1) (n := 2) (snd (m := n + 1) (n := 3) q)) : Space 1) 0
      = q ⟨n + 2, by omega⟩ := by
  simp only [fst, snd]
  try exact congrArg q (Fin.ext (by simp))

theorem param_snd_snd_coord {n : ℕ} (q : Space ((n + 1) + 3)) :
    (snd (m := 1) (n := 1) (snd (m := 1) (n := 2) (snd (m := n + 1) (n := 3) q)) : Space 1) 0
      = q ⟨n + 3, by omega⟩ := by
  simp only [snd]
  try exact congrArg q (Fin.ext (by simp))

/-- The interpolation map with junk value outside `X`. -/
def paramPhiX {n : ℕ} (X : Set (Space n)) (f g : Space n → EReal) : Space (n + 1) → Space 3 := by
  classical
  exact fun u => if init u ∈ X then paramPhi f g u else fun _ : Fin 3 => 0

theorem paramPhiX_of_mem {n : ℕ} {X : Set (Space n)} {f g : Space n → EReal} {u : Space (n + 1)}
    (hu : init u ∈ X) : paramPhiX X f g u = paramPhi f g u := by
  classical
  simp only [paramPhiX, hu, if_pos]

theorem paramPhiX_of_not_mem {n : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    {u : Space (n + 1)} (hu : init u ∉ X) : paramPhiX X f g u = fun _ : Fin 3 => 0 := by
  classical
  simp only [paramPhiX]
  simp [hu]

theorem param_q1 {n : ℕ} (q : Space ((n + 1) + 3)) :
    q ⟨n + 1, by omega⟩ = (snd (m := n + 1) (n := 3) q) 0 := by
  simp only [snd]
  congr 1

theorem param_q2 {n : ℕ} (q : Space ((n + 1) + 3)) :
    q ⟨n + 2, by omega⟩ = (snd (m := n + 1) (n := 3) q) 1 := by
  simp only [snd]
  congr 1

theorem param_q3 {n : ℕ} (q : Space ((n + 1) + 3)) :
    q ⟨n + 3, by omega⟩ = (snd (m := n + 1) (n := 3) q) 2 := by
  simp only [snd]
  congr 1

theorem param_qT {n : ℕ} (q : Space ((n + 1) + 3)) :
    lastCoord (fst (m := n + 1) (n := 3) q) = q ⟨n, by omega⟩ := rfl

/-- **The graph of the interpolation map is definable.** -/
theorem param_definable_interpMap {n : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    (hX : S.Definable n X)
    (hf : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)})
    (hg : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)})
    (hfg : ∀ x ∈ X, f x < g x) :
    S.Definable ((n + 1) + 3) (graphOf (paramPhiX X f g)) := by
  have hne_f : ∀ x ∈ X, f x ≠ ⊤ := by
    intro x hx h
    exact absurd (hfg x hx) (by rw [h]; simp)
  have hne_g : ∀ x ∈ X, g x ≠ ⊥ := by
    intro x hx h
    exact absurd (hfg x hx) (by rw [h]; simp)
  have hF := param_definable_ereal_toReal_top (S := S) hX hf hne_f
  have hG := param_definable_ereal_toReal_bot (S := S) hX hg hne_g
  have hX1 : S.Definable (n + 1) {u : Space (n + 1) | init u ∈ X} := S.definable_cons n hX
  have hXcyl : S.Definable ((n + 1) + 3) {q : Space ((n + 1) + 3) | init (fst (m := n + 1) (n := 3) q) ∈ X} := by
    have h := definable_cylFst S 3 (N := n + 1) hX1
    convert h using 2
  have hF' : S.Definable ((n + 1) + 3)
      {q : Space ((n + 1) + 3) | init (fst (m := n + 1) (n := 3) q) ∈ X ∧
        lastCoord (coordMap (paramE n (n + 1) (by omega)) q)
        = (f (init (fst (m := n + 1) (n := 3) q))).toReal} := by
    have h := definable_coordMap_preimage S (paramE n (n + 1) (by omega)) hF
    convert h using 2
    ext q
    simp only [mem_ofPred_eq]
    rw [param_init_coordMap_paramE]
  have hG' : S.Definable ((n + 1) + 3)
      {q : Space ((n + 1) + 3) | init (fst (m := n + 1) (n := 3) q) ∈ X ∧
        lastCoord (coordMap (paramE n (n + 2) (by omega)) q)
        = (g (init (fst (m := n + 1) (n := 3) q))).toReal} := by
    have h := definable_coordMap_preimage S (paramE n (n + 2) (by omega)) hG
    convert h using 2
    ext q
    simp only [mem_ofPred_eq]
    rw [param_init_coordMap_paramE]
  have hT : S.Definable ((n + 1) + 3)
      {q : Space ((n + 1) + 3) | q ⟨n + 3, by omega⟩ = q ⟨n, by omega⟩} := by
    have h := definable_coordEqs S (n := (n + 1) + 3) Finset.univ
      (fun _ : Fin 1 => (⟨n + 3, by omega⟩ : Fin ((n + 1) + 3)))
      (fun _ : Fin 1 => (⟨n, by omega⟩ : Fin ((n + 1) + 3)))
    convert h using 2
    ext q
    simp [coordMap]
  have hZ : S.Definable ((n + 1) + 3)
      {q : Space ((n + 1) + 3) | snd (m := n + 1) (n := 3) q = fun _ : Fin 3 => 0} := by
    have h1 : S.Definable ((n + 1) + 3) {q : Space ((n + 1) + 3) | q ⟨n + 1, by omega⟩ = 0} :=
      param_definable_coord_zero (S := S) (N := (n + 1) + 3) (⟨n + 1, by omega⟩ : Fin ((n + 1) + 3))
    have h2 : S.Definable ((n + 1) + 3) {q : Space ((n + 1) + 3) | q ⟨n + 2, by omega⟩ = 0} :=
      param_definable_coord_zero (S := S) (N := (n + 1) + 3) (⟨n + 2, by omega⟩ : Fin ((n + 1) + 3))
    have h3 : S.Definable ((n + 1) + 3) {q : Space ((n + 1) + 3) | q ⟨n + 3, by omega⟩ = 0} :=
      param_definable_coord_zero (S := S) (N := (n + 1) + 3) (⟨n + 3, by omega⟩ : Fin ((n + 1) + 3))
    have hset : {q : Space ((n + 1) + 3) | snd (m := n + 1) (n := 3) q = fun _ : Fin 3 => 0}
        = {q : Space ((n + 1) + 3) | q ⟨n + 1, by omega⟩ = 0} ∩
          ({q : Space ((n + 1) + 3) | q ⟨n + 2, by omega⟩ = 0} ∩
            {q : Space ((n + 1) + 3) | q ⟨n + 3, by omega⟩ = 0}) := by
      ext q
      simp only [mem_ofPred_eq, mem_inter_iff]
      rw [param_q1 (n := n) q, param_q2 (n := n) q, param_q3 (n := n) q]
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · simpa using congrFun h 0
        · simpa using congrFun h 1
        · simpa using congrFun h 2
      · rintro ⟨e0, e1, e2⟩
        funext i
        fin_cases i
        · simpa using e0
        · simpa using e1
        · simpa using e2
    rw [hset]
    exact lemma_3_1_i_proof S h1 (lemma_3_1_i_proof S h2 h3)

  have hunion : S.Definable ((n + 1) + 3)
      (({q : Space ((n + 1) + 3) | init (fst (m := n + 1) (n := 3) q) ∈ X ∧
        lastCoord (coordMap (paramE n (n + 1) (by omega)) q)
          = (f (init (fst (m := n + 1) (n := 3) q))).toReal} ∩
        {q : Space ((n + 1) + 3) | init (fst (m := n + 1) (n := 3) q) ∈ X ∧
          lastCoord (coordMap (paramE n (n + 2) (by omega)) q)
          = (g (init (fst (m := n + 1) (n := 3) q))).toReal} ∩
        {q : Space ((n + 1) + 3) | q ⟨n + 3, by omega⟩ = q ⟨n, by omega⟩}) ∪
       ({q : Space ((n + 1) + 3) | init (fst (m := n + 1) (n := 3) q) ∈ X}ᶜ ∩
        {q : Space ((n + 1) + 3) | snd (m := n + 1) (n := 3) q = fun _ : Fin 3 => 0})) :=
    S.definable_union _ (lemma_3_1_i_proof S (lemma_3_1_i_proof S hF' hG') hT)
      (lemma_3_1_i_proof S (S.definable_compl _ hXcyl) hZ)
  convert hunion using 2
  ext q
  simp only [mem_ofPred_eq, graphOf, mem_inter_iff, mem_union, mem_compl_iff]
  have h2 := param_lastCoord_coordMap_paramE (c := n + 1) (by omega) q
  have h4 := param_lastCoord_coordMap_paramE (c := n + 2) (by omega) q
  have h7 := param_snd_snd_coord q
  have key : paramPhi f g (fst (m := n + 1) (n := 3) q) = snd (m := n + 1) (n := 3) q ↔
      ((fst (m := 1) (n := 2) (snd (m := n + 1) (n := 3) q) : Space 1) 0
          = (f (init (fst (m := n + 1) (n := 3) q))).toReal ∧
        (fst (m := 1) (n := 1) (snd (m := 1) (n := 2) (snd (m := n + 1) (n := 3) q)) : Space 1) 0
          = (g (init (fst (m := n + 1) (n := 3) q))).toReal ∧
        (snd (m := 1) (n := 1) (snd (m := 1) (n := 2) (snd (m := n + 1) (n := 3) q)) : Space 1) 0
          = lastCoord (fst (m := n + 1) (n := 3) q)) := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · rw [← paramPhi_coord0]
        exact (congrFun h 0).symm
      · rw [← paramPhi_coord1]
        exact (congrFun h 1).symm
      · rw [← paramPhi_coord2]
        exact (congrFun h 2).symm
    · rintro ⟨e0, e1', e2'⟩
      funext i
      fin_cases i
      · show paramPhi f g (fst (m := n + 1) (n := 3) q) 0 = snd (m := n + 1) (n := 3) q 0
        rw [paramPhi_coord0]
        exact e0.symm
      · show paramPhi f g (fst (m := n + 1) (n := 3) q) 1 = snd (m := n + 1) (n := 3) q 1
        rw [paramPhi_coord1]
        exact e1'.symm
      · show paramPhi f g (fst (m := n + 1) (n := 3) q) 2 = snd (m := n + 1) (n := 3) q 2
        rw [paramPhi_coord2]
        exact e2'.symm
  by_cases hx : init (fst (m := n + 1) (n := 3) q) ∈ X
  · rw [paramPhiX_of_mem hx, key]
    have e1 : (lastCoord (coordMap (paramE n (n + 1) (by omega)) q)
        = (f (init (fst (m := n + 1) (n := 3) q))).toReal) ↔
        ((fst (m := 1) (n := 2) (snd (m := n + 1) (n := 3) q) : Space 1) 0
          = (f (init (fst (m := n + 1) (n := 3) q))).toReal) := by
      rw [h2, param_fst_snd_coord0]
    have e2 : (lastCoord (coordMap (paramE n (n + 2) (by omega)) q)
        = (g (init (fst (m := n + 1) (n := 3) q))).toReal) ↔
        ((fst (m := 1) (n := 1) (snd (m := 1) (n := 2) (snd (m := n + 1) (n := 3) q)) : Space 1) 0
          = (g (init (fst (m := n + 1) (n := 3) q))).toReal) := by
      rw [h4, param_fst_snd_coord1]
    have e3 : (q ⟨n + 3, by omega⟩ = q ⟨n, by omega⟩) ↔
        ((snd (m := 1) (n := 1) (snd (m := 1) (n := 2) (snd (m := n + 1) (n := 3) q)) : Space 1) 0
          = lastCoord (fst (m := n + 1) (n := 3) q)) := by
      have hL : (snd (m := 1) (n := 1) (snd (m := 1) (n := 2) (snd (m := n + 1) (n := 3) q)) : Space 1) 0 = q ⟨n + 3, by omega⟩ :=
        param_snd_snd_coord q
      have hR : lastCoord (fst (m := n + 1) (n := 3) q) = q ⟨n, by omega⟩ := rfl
      rw [hL, hR]
    rw [e1, e2, e3]
    tauto
  · rw [paramPhiX_of_not_mem hx]
    simp [hx, eq_comm]


/-! ## 8. The interpolation bodies as semialgebraic sets of `Space 4 = (s,r,t,y)` -/

/-- Generic core: on `(0,1)` the equation `P = 0`, outside it `y = 0`. -/
theorem param_definable_core (P : MvPolynomial (Fin 4) ℝ) :
    S.Definable 4 {w : Space 4 | (0 < w 2 ∧ w 2 < 1 ∧ MvPolynomial.eval w P = 0) ∨
      (¬ (0 < w 2 ∧ w 2 < 1) ∧ w 3 = 0)} := by
  have hOpen : S.Definable 4 {w : Space 4 | 0 < w 2 ∧ w 2 < 1} :=
    lemma_3_1_i_proof S (param_definable_coord_pos (S := S) (2 : Fin 4))
      (param_definable_coord_lt_one (S := S) (2 : Fin 4))
  have hP : S.Definable 4 {w : Space 4 | MvPolynomial.eval w P = 0} :=
    param_definable_poly_eq (S := S) P
  have hy : S.Definable 4 {w : Space 4 | w 3 = 0} :=
    param_definable_coord_zero (S := S) (3 : Fin 4)
  have h1 := lemma_3_1_i_proof S hOpen hP
  have h2 := lemma_3_1_i_proof S (S.definable_compl 4 hOpen) hy
  have hun := S.definable_union 4 h1 h2
  have hset : ({w : Space 4 | 0 < w 2 ∧ w 2 < 1} ∩ {w : Space 4 | MvPolynomial.eval w P = 0} ∪
      {w : Space 4 | 0 < w 2 ∧ w 2 < 1}ᶜ ∩ {w : Space 4 | w 3 = 0})
      = {w : Space 4 | (0 < w 2 ∧ w 2 < 1 ∧ MvPolynomial.eval w P = 0) ∨
          (¬ (0 < w 2 ∧ w 2 < 1) ∧ w 3 = 0)} := by
    ext w
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    tauto
  rw [hset] at hun
  exact hun

/-- The `(⊥,⊤)` body. -/
def paramCoreBT : Set (Space 4) :=
  {w | (0 < w 2 ∧ w 2 < 1 ∧ w 3 * w 2 * (1 - w 2) - ((1 - w 2) * (1 - w 2) - w 2 * w 2) = 0) ∨
    (¬ (0 < w 2 ∧ w 2 < 1) ∧ w 3 = 0)}

/-- The `(⊥,b)` body. -/
def paramCoreBG : Set (Space 4) :=
  {w | (0 < w 2 ∧ w 2 < 1 ∧ w 3 * w 2 - (w 1 * w 2 - (1 - w 2)) = 0) ∨
    (¬ (0 < w 2 ∧ w 2 < 1) ∧ w 3 = 0)}

/-- The `(a,⊤)` body. -/
def paramCoreFT : Set (Space 4) :=
  {w | (0 < w 2 ∧ w 2 < 1 ∧ w 3 * (1 - w 2) - (w 0 * (1 - w 2) + w 2) = 0) ∨
    (¬ (0 < w 2 ∧ w 2 < 1) ∧ w 3 = 0)}

/-- The `(a,b)` body. -/
def paramCoreFF : Set (Space 4) :=
  {w | (0 < w 2 ∧ w 2 < 1 ∧ w 3 - (w 0 + w 2 * (w 1 - w 0)) = 0) ∨
    (¬ (0 < w 2 ∧ w 2 < 1) ∧ w 3 = 0)}

theorem param_definable_coreBT : S.Definable 4 paramCoreBT := by
  have h := param_definable_core (S := S)
    (MvPolynomial.X 3 * MvPolynomial.X 2 * (1 - MvPolynomial.X 2) -
      ((1 - MvPolynomial.X 2) * (1 - MvPolynomial.X 2) - MvPolynomial.X 2 * MvPolynomial.X 2))
  convert h using 2
  ext w
  simp only [paramCoreBT, mem_ofPred_eq]
  have hP : MvPolynomial.eval w (MvPolynomial.X 3 * MvPolynomial.X 2 * (1 - MvPolynomial.X 2) -
      ((1 - MvPolynomial.X 2) * (1 - MvPolynomial.X 2) - MvPolynomial.X 2 * MvPolynomial.X 2))
      = w 3 * w 2 * (1 - w 2) - ((1 - w 2) * (1 - w 2) - w 2 * w 2) := by simp
  rw [hP]

theorem param_definable_coreBG : S.Definable 4 paramCoreBG := by
  have h := param_definable_core (S := S)
    (MvPolynomial.X 3 * MvPolynomial.X 2 -
      (MvPolynomial.X 1 * MvPolynomial.X 2 - (1 - MvPolynomial.X 2)))
  convert h using 2
  ext w
  simp only [paramCoreBG, mem_ofPred_eq]
  have hP : MvPolynomial.eval w (MvPolynomial.X 3 * MvPolynomial.X 2 -
      (MvPolynomial.X 1 * MvPolynomial.X 2 - (1 - MvPolynomial.X 2)))
      = w 3 * w 2 - (w 1 * w 2 - (1 - w 2)) := by simp
  rw [hP]

theorem param_definable_coreFT : S.Definable 4 paramCoreFT := by
  have h := param_definable_core (S := S)
    (MvPolynomial.X 3 * (1 - MvPolynomial.X 2) -
      (MvPolynomial.X 0 * (1 - MvPolynomial.X 2) + MvPolynomial.X 2))
  convert h using 2
  ext w
  simp only [paramCoreFT, mem_ofPred_eq]
  have hP : MvPolynomial.eval w (MvPolynomial.X 3 * (1 - MvPolynomial.X 2) -
      (MvPolynomial.X 0 * (1 - MvPolynomial.X 2) + MvPolynomial.X 2))
      = w 3 * (1 - w 2) - (w 0 * (1 - w 2) + w 2) := by simp
  rw [hP]

theorem param_definable_coreFF : S.Definable 4 paramCoreFF := by
  have h := param_definable_core (S := S)
    (MvPolynomial.X 3 - (MvPolynomial.X 0 + MvPolynomial.X 2 * (MvPolynomial.X 1 - MvPolynomial.X 0)))
  convert h using 2
  ext w
  simp only [paramCoreFF, mem_ofPred_eq]
  have hP : MvPolynomial.eval w (MvPolynomial.X 3 - (MvPolynomial.X 0 + MvPolynomial.X 2 * (MvPolynomial.X 1 - MvPolynomial.X 0)))
      = w 3 - (w 0 + w 2 * (w 1 - w 0)) := by simp
  rw [hP]


/-! ## 9. Unfolding `ereInterpOn` in each of the four endpoint patterns -/

theorem ereInterpOn_bt_iff {t y : ℝ} :
    y = ereInterpOn ⊥ ⊤ t ↔ ((0 < t ∧ t < 1 ∧
      y * t * (1 - t) - ((1 - t) * (1 - t) - t * t) = 0) ∨ (¬ (0 < t ∧ t < 1) ∧ y = 0)) := by
  have hb : ereInterpOn ⊥ ⊤ t = (if 0 < t ∧ t < 1 then (1 - t) / t - t / (1 - t) else 0) := by
    show (if 0 < t ∧ t < 1 then ereInterp ⊥ ⊤ t else 0) = _
    rw [ereInterp_bot_top]
  rw [hb]
  by_cases h : 0 < t ∧ t < 1
  · rw [if_pos h]
    simp only [h, true_and, true_or, not_true_eq_false, false_and, false_or, or_false, and_true]
    rw [param_interp_bt_eq h.1 h.2]
    constructor <;> intro hy <;> linarith
  · rw [if_neg h]
    constructor
    · intro hy
      exact Or.inr ⟨h, hy⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨-, hy⟩)
      · exact absurd ⟨h1, h2⟩ h
      · exact hy

theorem ereInterpOn_bg_iff {t y r : ℝ} :
    y = ereInterpOn ⊥ (r : EReal) t ↔ ((0 < t ∧ t < 1 ∧
      y * t - (r * t - (1 - t)) = 0) ∨ (¬ (0 < t ∧ t < 1) ∧ y = 0)) := by
  have hb : ereInterpOn ⊥ (r : EReal) t = (if 0 < t ∧ t < 1 then r - (1 - t) / t else 0) := by
    show (if 0 < t ∧ t < 1 then ereInterp ⊥ (r : EReal) t else 0) = _
    rw [ereInterp_bot_coe]
  rw [hb]
  by_cases h : 0 < t ∧ t < 1
  · rw [if_pos h]
    simp only [h, true_and, true_or, not_true_eq_false, false_and, false_or, or_false, and_true]
    rw [param_interp_bg_eq h.1]
    constructor <;> intro hy <;> linarith
  · rw [if_neg h]
    constructor
    · intro hy
      exact Or.inr ⟨h, hy⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨-, hy⟩)
      · exact absurd ⟨h1, h2⟩ h
      · exact hy

theorem ereInterpOn_ft_iff {t y s : ℝ} :
    y = ereInterpOn (s : EReal) ⊤ t ↔ ((0 < t ∧ t < 1 ∧
      y * (1 - t) - (s * (1 - t) + t) = 0) ∨ (¬ (0 < t ∧ t < 1) ∧ y = 0)) := by
  have hb : ereInterpOn (s : EReal) ⊤ t = (if 0 < t ∧ t < 1 then s + t / (1 - t) else 0) := by
    show (if 0 < t ∧ t < 1 then ereInterp (s : EReal) ⊤ t else 0) = _
    rw [ereInterp_coe_top]
  rw [hb]
  by_cases h : 0 < t ∧ t < 1
  · rw [if_pos h]
    simp only [h, true_and, true_or, not_true_eq_false, false_and, false_or, or_false, and_true]
    rw [param_interp_ft_eq h.2]
    constructor <;> intro hy <;> linarith
  · rw [if_neg h]
    constructor
    · intro hy
      exact Or.inr ⟨h, hy⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨-, hy⟩)
      · exact absurd ⟨h1, h2⟩ h
      · exact hy

theorem ereInterpOn_ff_iff {t y s r : ℝ} :
    y = ereInterpOn (s : EReal) (r : EReal) t ↔ ((0 < t ∧ t < 1 ∧
      y - (s + t * (r - s)) = 0) ∨ (¬ (0 < t ∧ t < 1) ∧ y = 0)) := by
  have hb : ereInterpOn (s : EReal) (r : EReal) t
      = (if 0 < t ∧ t < 1 then s + t * (r - s) else 0) := by
    show (if 0 < t ∧ t < 1 then ereInterp (s : EReal) (r : EReal) t else 0) = _
    rw [ereInterp_coe_coe]
  rw [hb]
  by_cases h : 0 < t ∧ t < 1
  · rw [if_pos h]
    simp only [h, true_and, true_or, not_true_eq_false, false_and, false_or, or_false, and_true]
    rw [param_interp_ff_eq]
    constructor <;> intro hy <;> linarith
  · rw [if_neg h]
    constructor
    · intro hy
      exact Or.inr ⟨h, hy⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨-, hy⟩)
      · exact absurd ⟨h1, h2⟩ h
      · exact hy



/-! ## 11. Cube images: the target shape of the cell parametrization -/

/-- **Definition 3.9, first part, for a single cell**: `C ⊆ Space n` is the image of the open cube
`unitCube d` under a map whose graph is definable and whose values lie in `C`. -/
def IsCubeImage (S : OMinStructure) {n : ℕ} (d : ℕ) (C : Set (Space n)) : Prop :=
  ∃ φ : Space d → Space n, S.Definable (d + n) (graphOf φ) ∧ MapsTo φ (unitCube d) C ∧
    C ⊆ φ '' unitCube d

/-- The unique point of `Space 0`. -/
def paramPt0 : Space 0 := fun i => Fin.elim0 i

theorem paramPt0_mem_unitCube : paramPt0 ∈ unitCube 0 := by
  intro i
  exact absurd i.isLt (by omega)

/-- Two points of `Space 1` agreeing at `0` are equal. -/
theorem param_fun_one_ext {u v : Space 1} (h : u 0 = v 0) : u = v := by
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact h

/-- **The `point` constructor of `Definition 3.3` is a cube image.** -/
theorem isCubeImage_point (S : OMinStructure) (r : ℝ) :
    IsCubeImage S 0 ({x : Space 1 | x 0 = r}) := by
  refine ⟨fun _ : Space 0 => fun _ : Fin 1 => r, ?_, ?_, ?_⟩
  · have hset : graphOf (fun _ : Space 0 => fun _ : Fin 1 => r) = {x : Space 1 | x 0 = r} := by
      ext p
      simp only [graphOf, mem_ofPred_eq, fst, snd, Fin.val_zero, Fin.val_natAdd, Nat.zero_add]
      constructor
      · intro h
        have h2 : (snd (m := 0) (n := 1) p) 0 = p 0 := by
          simp only [snd]
          congr 1
        rw [← h2]
        exact (congrFun h 0).symm
      · intro h
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have h2 : (snd (m := 0) (n := 1) p) 0 = p 0 := by
          simp only [snd]
          congr 1
        rw [h2]
        exact h.symm
    rw [hset]
    exact S.definable_point r
  · intro u hu
    rfl
  · rintro p hp
    refine ⟨paramPt0, paramPt0_mem_unitCube, ?_⟩
    exact param_fun_one_ext (by simpa using hp.symm)

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.ereInterp_mem
#print axioms CountingOMinimal.ereInterp_surj
#print axioms CountingOMinimal.ereInterpOn_mem
#print axioms CountingOMinimal.ereInterpOn_surj
#print axioms CountingOMinimal.ereInterpOn_bt_iff
#print axioms CountingOMinimal.ereInterpOn_bg_iff
#print axioms CountingOMinimal.ereInterpOn_ft_iff
#print axioms CountingOMinimal.ereInterpOn_ff_iff
#print axioms CountingOMinimal.param_definable_ereal_toReal_bot
#print axioms CountingOMinimal.param_definable_ereal_toReal_top
#print axioms CountingOMinimal.param_definable_core
#print axioms CountingOMinimal.param_definable_coreBT
#print axioms CountingOMinimal.param_definable_coreBG
#print axioms CountingOMinimal.param_definable_coreFT
#print axioms CountingOMinimal.param_definable_coreFF
#print axioms CountingOMinimal.param_definable_interpMap
#print axioms CountingOMinimal.isCubeImage_point
#print axioms CountingOMinimal.param_fun_one_ext
