/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# `U₂`: the lower-dimensional base cells of the `m = 2` uniform-finiteness step

Member `m6`, swarm `smxd6bnni`, direction `d8`.

`hasUniformFiniteness_of_lowerDimensions` (`lean-OMIN`, `Chapter2/UniformFinitenessStep.lean`)
splits the base `ℝ^m` into finitely many *cylindrical* cells.  On a cell of dimension `m` it
uses density of the good locus plus connectedness; on a cell of dimension `d < m` it uses the
induction hypothesis `UF_d` pulled back along a definable *surjection* `φ : ℝ^d → c.carrier`
(their `exists_definableSurjection`).  The pullback half is already ported in
`Section3/MapCalculus.lean` §5–6 (`definable_baseFiberPreimage`, `baseFiberPreimage_card_le_iff`,
`exists_uniformBound_of_definableSurjection`); what is missing is the *chart itself*.

This file supplies the chart by hand at `m = 2`, where `IsCell` has only two shapes below the
top dimension:

* a graph `{p | init p ∈ X ∧ lastCoord p = f (init p)}` over a cell `X ⊆ ℝ`, parametrised by
  `u ↦ (u, f u)`;
* an interval cell `{p | init p ∈ X ∧ f (init p) < lastCoord p < g (init p)}` of index `1`,
  which forces `X` to be a *point*, i.e. a vertical segment, parametrised by `t ↦ (r, t)`.

For both shapes the parametrisation is a definable map on an explicit domain `D`
(`DMapOn S D φ`, so we do not need the reference's global `exists_definableSurjection`), and the
parametric uniform bound `u1` (`Section3/WindowLocus.lean`) bounds the fibre count on the cell.

Main results:

* `u1_preFibR` — `u1` in the `preFibR` form used by `MapCalculus`;
* `uniformBound_graphCell`, `uniformBound_ivlSegmentCell` — the two shapes;
* `uniformBound_lowDimCell_two` — **every `IsCell` of index `≤ 1` in `ℝ²` carries a uniform
  bound on the vertical fibre count** of any definable `A ⊆ ℝ³` with finite fibres.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer.
-/
import CountingOMinimal.Section3.DimCell
import CountingOMinimal.Section3.LevelStep
import CountingOMinimal.Section3.MapCalculus
import CountingOMinimal.Section3.Param
import CountingOMinimal.Section3.WindowLocus

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. `u1` in the `preFibR` form of `MapCalculus` -/

/-- The point of `Space 1` with coordinate `a`. -/
def sm1 (a : ℝ) : Space 1 := fun _ => a

theorem sm1_ext {a b : ℝ} (h : a = b) : sm1 a = sm1 b := by rw [h]

/-- `MapCalculus`'s real fibre `preFibR` is the tree's `vfib`. -/
theorem preFibR_eq_vfib {A : Set (Space 2)} (x : Space 1) : preFibR A x = vfib A x := by
  simp only [preFibR, vfib, fibSet]
  rw [show (fun _ : Fin 1 => x 0) = x from funext fun i => by fin_cases i; rfl]

/-- **`u1`, uniform finiteness over a one-dimensional base**, in the `preFibR` form. -/
theorem u1_preFibR {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (preFibR A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (preFibR A x).ncard ≤ M := by
  obtain ⟨M, hM⟩ := u1 S hA
    (fun x => (finite_vfib_iff A x).mp (by rw [← preFibR_eq_vfib]; exact hfin x))
  exact ⟨M, fun x => by rw [preFibR_eq_vfib, ncard_vfib_eq]; exact hM x⟩

/-! ## 2. Coordinates of `Space 3` split as `(Space 1, Space 2)` -/

theorem init_two_eq (p : Space 2) : init p = fun _ : Fin 1 => p 0 := by
  funext i; fin_cases i; rfl

theorem lastCoord_two_eq (p : Space 2) : lastCoord p = p 1 := rfl

theorem space2_ext_iff {a b : Space 2} : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext j
    fin_cases j
    · exact h0
    · exact h1

theorem snocPt_one_two (u : Space 1) (t : ℝ) :
    snocPt u t = fun j : Fin 2 => if j = 0 then u 0 else t := by
  funext j
  fin_cases j <;> simp [snocPt]

theorem fst3_eq' (q : Space 3) : fst (m := 1) (n := 2) q = fun _ : Fin 1 => q 0 := by
  funext i
  fin_cases i
  rfl

theorem snd3_eq' (q : Space 3) :
    snd (m := 1) (n := 2) q = fun j : Fin 2 => if j = 0 then q 1 else q 2 := by
  funext j
  fin_cases j <;> rfl

theorem snd3_apply_zero (q : Space 3) : snd (m := 1) (n := 2) q 0 = q 1 := rfl

theorem snd3_apply_one (q : Space 3) : snd (m := 1) (n := 2) q 1 = q 2 := rfl

theorem init_snd3 (q : Space 3) :
    init (snd (m := 1) (n := 2) q) = fun _ : Fin 1 => q 1 := by
  funext i
  fin_cases i
  rfl

theorem lastCoord_snd3 (q : Space 3) : lastCoord (snd (m := 1) (n := 2) q) = q 2 := rfl

/-- The coordinate map `(x₀, x₁, x₂) ↦ (x₁, x₂)` of `Space 3 → Space 2`. -/
def e12 : Fin 2 → Fin 3 := fun j => if j = 0 then 1 else 2

theorem coordMap_e12 (q : Space 3) : coordMap e12 q = snd (m := 1) (n := 2) q := by
  funext j
  fin_cases j <;> rfl

/-! ## 3. The graph cell of `Space 2`: `u ↦ (u, f u)` over a cell `X ⊆ ℝ` -/

/-- The parametrisation `u ↦ (u, f u)` of the graph of `f`. -/
def graphParam (f : Space 1 → ℝ) (u : Space 1) : Space 2 :=
  fun j : Fin 2 => if j = 0 then u 0 else f u

theorem graphParam_eq_snocPt (f : Space 1 → ℝ) (u : Space 1) :
    graphParam f u = snocPt u (f u) := by
  rw [snocPt_one_two]; rfl

theorem graphParam_init (f : Space 1 → ℝ) (u : Space 1) : init (graphParam f u) = u := by
  rw [init_two_eq, graphParam]
  funext i
  fin_cases i
  rfl

theorem graphParam_last (f : Space 1 → ℝ) (u : Space 1) : lastCoord (graphParam f u) = f u := by
  rw [lastCoord_two_eq, graphParam]
  simp

theorem graphParam_zero (f : Space 1 → ℝ) (u : Space 1) : graphParam f u 0 = u 0 := by
  rw [graphParam]; simp

theorem graphParam_one (f : Space 1 → ℝ) (u : Space 1) : graphParam f u 1 = f u := by
  rw [graphParam]; simp

/-- **The graph parametrisation is definable on its base cell.** -/
theorem dmapOn_graphParam {X : Set (Space 1)} {f : Space 1 → ℝ}
    (hd : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)}) :
    DMapOn S X (graphParam f) := by
  have hW := definable_coordMap_preimage S e12 hd
  rw [show {q : Space 3 | coordMap e12 q ∈
        {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)}}
      = {q : Space 3 | snd (m := 1) (n := 2) q ∈
        {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)}} from by
    ext q
    simp only [Set.mem_ofPred_eq]
    rw [coordMap_e12]] at hW
  have hE : S.Definable 3 {q : Space 3 | q 0 = q 1} := S.definable_eq 3 0 1
  have h := lemma_3_1_i_proof S hW hE
  have hgoal : {q : Space (1 + 2) | fst (m := 1) (n := 2) q ∈ X ∧
        snd (m := 1) (n := 2) q = graphParam f (fst (m := 1) (n := 2) q)}
      = {q : Space (1 + 2) | snd (m := 1) (n := 2) q ∈
          {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)}}
        ∩ {q : Space (1 + 2) | q 0 = q 1} := by
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hX, hEq⟩
      rw [fst3_eq'] at hX
      have h1 : q 1 = q 0 := by
        have h := congrFun hEq 0
        rw [graphParam_zero] at h
        exact h
      have h2 : q 2 = f (fst (m := 1) (n := 2) q) := by
        have h := congrFun hEq 1
        rw [graphParam_one] at h
        exact h
      have hfq : fst (m := 1) (n := 2) q = fun _ : Fin 1 => q 1 := by
        rw [fst3_eq']
        funext i
        fin_cases i
        exact h1.symm
      refine ⟨⟨?_, ?_⟩, h1.symm⟩
      · show init (snd (m := 1) (n := 2) q) ∈ X
        rw [init_snd3]
        rw [show (fun _ : Fin 1 => q 1) = (fun _ : Fin 1 => q 0) from
          funext fun i => by fin_cases i; exact h1]
        exact hX
      · show lastCoord (snd (m := 1) (n := 2) q) = f (init (snd (m := 1) (n := 2) q))
        rw [lastCoord_snd3, init_snd3, h2, hfq]
    · rintro ⟨⟨hX, hL⟩, h0⟩
      have h1 : q 1 = q 0 := h0.symm
      have hfq : fst (m := 1) (n := 2) q = fun _ : Fin 1 => q 1 := by
        rw [fst3_eq']
        funext i
        fin_cases i
        exact h1.symm
      have h3 := hL
      rw [lastCoord_snd3, init_snd3] at h3
      refine ⟨?_, ?_⟩
      · rw [hfq, ← init_snd3]
        exact hX
      · rw [space2_ext_iff]
        exact ⟨by rw [graphParam_zero, hfq]; rfl, by rw [graphParam_one, hfq]; exact h3⟩
  show S.Definable 3 {q : Space 3 | fst (m := 1) (n := 2) q ∈ X ∧
    snd (m := 1) (n := 2) q = graphParam f (fst (m := 1) (n := 2) q)}
  rw [hgoal]
  exact h

/-- **The fibres over a graph cell are uniformly bounded** — `u1` applied to the pullback. -/
theorem uniformBound_graphCell {A : Set (Space 3)} (hA : S.Definable 3 A)
    (hfin : ∀ y : Space 2, (preFibR A y).Finite)
    {X : Set (Space 1)} {f : Space 1 → ℝ}
    (hd : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)}) :
    ∃ M : ℕ, ∀ y ∈ {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)},
      (preFibR A y).ncard ≤ M := by
  have hφ : DMapOn S X (graphParam f) := dmapOn_graphParam S hd
  have hB : S.Definable 2 (baseFiberPreimage X (graphParam f) A) :=
    definable_baseFiberPreimage S hφ hA
  have hBfin : ∀ x : Space 1, (preFibR (baseFiberPreimage X (graphParam f) A) x).Finite :=
    finite_baseFiberPreimage (D := X) (φ := graphParam f)
      (fun x _ => hfin (graphParam f x))
  obtain ⟨M, hM⟩ := u1_preFibR S hB hBfin
  have hmap : ∀ x ∈ X, graphParam f x ∈ {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} := by
    intro x hx
    exact ⟨by rw [graphParam_init]; exact hx, by rw [graphParam_last, graphParam_init]⟩
  have hsurj : ∀ y ∈ {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)},
      ∃ x ∈ X, graphParam f x = y := by
    rintro y ⟨hyX, hyl⟩
    refine ⟨init y, hyX, ?_⟩
    rw [graphParam_eq_snocPt, ← hyl, snocPt_init_lastCoord]
  exact ⟨M, (baseFiberPreimage_card_le_iff (D := X)
    (C := {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)}) hmap hsurj M).mp hM⟩

/-! ## 4. The vertical segment of `Space 2`: `t ↦ (r, t)` inside the column over a point -/

theorem eq_sm1_of_mem_singl {x : Space 1} {r : ℝ} (h : x ∈ singl r) : x = sm1 r := by
  funext i
  fin_cases i
  exact h

/-- The parametrisation `t ↦ (r, t)` of the vertical line over the point `r`. -/
def ivlParam (r : ℝ) (t : Space 1) : Space 2 := snocPt (sm1 r) (t 0)

theorem ivlParam_zero (r : ℝ) (t : Space 1) : ivlParam r t 0 = r := by
  rw [ivlParam, snocPt_one_two]
  simp [sm1]

theorem ivlParam_one (r : ℝ) (t : Space 1) : ivlParam r t 1 = t 0 := by
  rw [ivlParam, snocPt_one_two]
  simp

/-- The coordinate map `(x₀, x₁, x₂) ↦ (x₁, x₀)` of `Space 3 → Space 2`. -/
def e10 : Fin 2 → Fin 3 := fun j => if j = 0 then 1 else 0

theorem coordMap_e10_apply_zero (q : Space 3) : coordMap e10 q 0 = q 1 := by
  rw [coordMap]
  simp [e10]

theorem coordMap_e10_apply_one (q : Space 3) : coordMap e10 q 1 = q 0 := by
  rw [coordMap]
  simp [e10]

theorem coordMap_e10_eq (q : Space 3) :
    coordMap e10 q = ivlParam (q 1) (fst (m := 1) (n := 2) q) := by
  rw [space2_ext_iff]
  constructor
  · rw [coordMap_e10_apply_zero, ivlParam_zero]
  · rw [coordMap_e10_apply_one, ivlParam_one, fst3_eq']

/-- **The vertical-segment parametrisation is definable on its base piece.**

`Q = {q | fst q ∈ D ∧ snd q = φ (fst q)}` equals
`(({q | (q 1, q 0) ∈ C} ∩ {q | q 1 = r}) ∩ {q | q 0 = q 2})`: on `{q 1 = r}` the point
`(q 1, q 0)` is `(r, q 0) = φ (fst q)`, while `snd q = (r, q 0)` is `q 1 = r ∧ q 2 = q 0`. -/
theorem dmapOn_ivlParam {C : Set (Space 2)} (hC : S.Definable 2 C) {r : ℝ} :
    DMapOn S {t : Space 1 | ivlParam r t ∈ C} (ivlParam r) := by
  have hP : S.Definable 3 {q : Space 3 | coordMap e10 q ∈ C} :=
    definable_coordMap_preimage S e10 hC
  have hI : S.Definable 3 {q : Space 3 | q 1 = r} := by
    have h := definable_preimage_coordEmb S (fun _ : Fin 1 => (1 : Fin 3))
      (S.definable_point r)
    have hset : {q : Space 3 | coordMap (fun _ : Fin 1 => (1 : Fin 3)) q ∈
        {x : Space 1 | x 0 = r}} = {q : Space 3 | q 1 = r} := by
      ext q
      simp only [Set.mem_ofPred_eq, coordMap]
    rwa [hset] at h
  have hR : S.Definable 3 {q : Space 3 | q 0 = q 2} := S.definable_eq 3 0 2
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S hP hI) hR
  have hgoal : {q : Space (1 + 2) | fst (m := 1) (n := 2) q ∈
        {t : Space 1 | ivlParam r t ∈ C} ∧
        snd (m := 1) (n := 2) q = ivlParam r (fst (m := 1) (n := 2) q)}
      = ({q : Space (1 + 2) | coordMap e10 q ∈ C} ∩ {q : Space (1 + 2) | q 1 = r})
        ∩ {q : Space (1 + 2) | q 0 = q 2} := by
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hD, hEq⟩
      have h1 : q 1 = r := by
        have h := congrFun hEq 0
        rw [ivlParam_zero] at h
        exact h
      have h2 : q 0 = q 2 := by
        have h := congrFun hEq 1
        rw [ivlParam_one, fst3_eq'] at h
        exact h.symm
      refine ⟨⟨?_, h1⟩, h2⟩
      rw [coordMap_e10_eq, h1, fst3_eq']
      exact hD
    · rintro ⟨⟨hCq, h1⟩, h2⟩
      have hD : ivlParam r (fst (m := 1) (n := 2) q) ∈ C := by
        rw [fst3_eq']
        rw [coordMap_e10_eq] at hCq
        exact h1 ▸ hCq
      refine ⟨hD, ?_⟩
      rw [space2_ext_iff]
      exact ⟨by rw [ivlParam_zero]; exact h1, by rw [ivlParam_one, fst3_eq']; exact h2.symm⟩
  show S.Definable 3 {q : Space 3 | fst (m := 1) (n := 2) q ∈
    {t : Space 1 | ivlParam r t ∈ C} ∧
    snd (m := 1) (n := 2) q = ivlParam r (fst (m := 1) (n := 2) q)}
  rw [hgoal]
  exact h

/-- **The fibres over a vertical segment in a point column are uniformly bounded.** -/
theorem uniformBound_ivlSegmentCell {A : Set (Space 3)} (hA : S.Definable 3 A)
    (hfin : ∀ y : Space 2, (preFibR A y).Finite) {r : ℝ} {f g : Space 1 → EReal}
    (hCdef : S.Definable 2 {p : Space 2 | init p ∈ singl r ∧
      f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}) :
    ∃ M : ℕ, ∀ y ∈ {p : Space 2 | init p ∈ singl r ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)}, (preFibR A y).ncard ≤ M := by
  have hφ : DMapOn S {t : Space 1 | ivlParam r t ∈
      {p : Space 2 | init p ∈ singl r ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)}} (ivlParam r) := dmapOn_ivlParam S hCdef
  have hB : S.Definable 2 (baseFiberPreimage {t : Space 1 | ivlParam r t ∈
      {p : Space 2 | init p ∈ singl r ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)}} (ivlParam r) A) :=
    definable_baseFiberPreimage S hφ hA
  have hBfin : ∀ x : Space 1, (preFibR (baseFiberPreimage {t : Space 1 | ivlParam r t ∈
      {p : Space 2 | init p ∈ singl r ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)}} (ivlParam r) A) x).Finite :=
    finite_baseFiberPreimage (D := {t : Space 1 | ivlParam r t ∈
      {p : Space 2 | init p ∈ singl r ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)}}) (φ := ivlParam r)
      (fun x _ => hfin (ivlParam r x))
  obtain ⟨M, hM⟩ := u1_preFibR S hB hBfin
  have hmap : ∀ x ∈ {t : Space 1 | ivlParam r t ∈
      {p : Space 2 | init p ∈ singl r ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)}},
      ivlParam r x ∈ {p : Space 2 | init p ∈ singl r ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)} := fun x hx => hx
  have hsurj : ∀ y ∈ {p : Space 2 | init p ∈ singl r ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)},
      ∃ x ∈ {t : Space 1 | ivlParam r t ∈ {p : Space 2 | init p ∈ singl r ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}},
        ivlParam r x = y := by
    rintro y ⟨hyX, hyf, hyg⟩
    have hy : ivlParam r (sm1 (lastCoord y)) = y := by
      rw [ivlParam]
      show snocPt (sm1 r) (lastCoord y) = y
      rw [← eq_sm1_of_mem_singl hyX, snocPt_init_lastCoord]
    refine ⟨sm1 (lastCoord y), ?_, hy⟩
    simp only [Set.mem_ofPred_eq]
    rw [hy]
    exact ⟨hyX, hyf, hyg⟩
  exact ⟨M, (baseFiberPreimage_card_le_iff (D := {t : Space 1 | ivlParam r t ∈
      {p : Space 2 | init p ∈ singl r ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)}})
    (C := {p : Space 2 | init p ∈ singl r ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)}) hmap hsurj M).mp hM⟩

/-! ## 5. Every cell of index `≤ 1` in `Space 2` carries a uniform fibre bound -/

theorem isCell_one_index_zero {X : Set (Space 1)} (hX : IsCell S 1 X 0) :
    ∃ r : ℝ, X = singl r := by
  cases hX with
  | point r => exact ⟨r, rfl⟩
  | graph hX' hf' hd' => cases hX'

/-- **`U₂` on the low-dimensional cells.**  For a definable `A ⊆ ℝ³` with finite vertical
fibres, every cell of `ℝ²` of index `≤ 1` — a point, a graph of a function over a cell of `ℝ`,
or a vertical open segment — carries a uniform bound on the fibre count.  This is the branch of
`hasUniformFiniteness_of_lowerDimensions` at `m = 2` that consumes `u1` only. -/
theorem uniformBound_lowDimCell_two {A : Set (Space 3)} (hA : S.Definable 3 A)
    (hfin : ∀ y : Space 2, (preFibR A y).Finite)
    {C : Set (Space 2)} {k : ℕ} (hC : IsCell S 2 C k) (hk : k ≤ 1) :
    ∃ M : ℕ, ∀ y ∈ C, (preFibR A y).ncard ≤ M := by
  have hCdef : S.Definable 2 C := IsCell.definable S hC
  cases hC with
  | graph hX hf hd => exact uniformBound_graphCell S hA hfin hd
  | ivl hX hf hg hfd hgd hfg =>
      cases hX with
      | point r => exact uniformBound_ivlSegmentCell S hA hfin hCdef
      | interval a b hab => omega
      | graph hX' hf' hd' => cases hX'
      | ivl hX' hf' hg' hfd' hgd' hfg' => omega

/-! ## 6. `U₂` reduces to the case of fibres inside `(-1, 1)`

This is the normalisation `uniformFiniteness_of_unitFibers` of `lean-OMIN`
(`Chapter2/NormalizeFibers.lean`): the good-locus argument needs the fibres to run over a
*compact* interval, and the squashU2 map `t ↦ t / (1 + |t|)` transports any family to one whose
fibres lie in `(-1, 1)` without changing their cardinalities. -/

/-- The squashU2 map `t ↦ t / (1 + |t|)`, an injection of `ℝ` into `(-1, 1)`. -/
def squashU2 (t : ℝ) : ℝ := t / (1 + |t|)

theorem squash_denom_pos (t : ℝ) : 0 < 1 + |t| := by positivity

theorem squash_mem (t : ℝ) : squashU2 t ∈ Ioo (-1 : ℝ) 1 := by
  have hpos : 0 < 1 + |t| := squash_denom_pos t
  have h1 : |t| < 1 + |t| := by linarith [abs_nonneg t]
  constructor
  · rw [squashU2, lt_div_iff₀ hpos]
    nlinarith [neg_abs_le t]
  · rw [squashU2, div_lt_one hpos]
    linarith [le_abs_self t]

theorem squash_inj : Injective squashU2 := by
  intro a b hab
  have ha : 0 < 1 + |a| := squash_denom_pos a
  have hb : 0 < 1 + |b| := squash_denom_pos b
  have h2 : a * (1 + |b|) = b * (1 + |a|) := by
    simp only [squashU2] at hab
    rwa [div_eq_div_iff (ne_of_gt ha) (ne_of_gt hb)] at hab
  have h3 : |a| * (1 + |b|) = |b| * (1 + |a|) := by
    have h := congrArg abs h2
    rwa [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos ha] at h
  have habs : |a| = |b| := by nlinarith [abs_nonneg a, abs_nonneg b]
  have h4 : a * (1 + |b|) = b * (1 + |b|) := by rw [h2, habs]
  exact mul_right_cancel₀ (ne_of_gt hb) h4

/-- The graph of the squashU2 map is algebraic: `y (1 + |x|) = x`. -/
def squashRel : Set (Space 2) := {p | p 1 * (1 + |p 0|) = p 0}

theorem mem_squashRel {p : Space 2} : p ∈ squashRel ↔ p 1 = squashU2 (p 0) := by
  have hpos : 0 < 1 + |p 0| := squash_denom_pos (p 0)
  rw [squashRel, mem_ofPred_eq, squashU2, eq_div_iff (ne_of_gt hpos)]

/-- **The graph of the squashU2 map is definable** (it is semialgebraic, split at `0`). -/
theorem definable_squashRel : S.Definable 2 squashRel := by
  have hneg : S.Definable 2 {p : Space 2 | p 0 < 0} := by
    have h := param_definable_poly_lt (S := S) (n := 2) (MvPolynomial.X 0)
    convert h using 2
    ext p
    simp
  have hpos : S.Definable 2 {p : Space 2 | 0 < p 0} := by
    have h := param_definable_poly_lt (S := S) (n := 2) (-MvPolynomial.X 0)
    convert h using 2
    ext p
    simp
  have hge : S.Definable 2 {p : Space 2 | 0 ≤ p 0} := by
    have h := S.definable_compl 2 hneg
    convert h using 2
    ext p
    simp
  have hle : S.Definable 2 {p : Space 2 | p 0 ≤ 0} := by
    have h := S.definable_compl 2 hpos
    convert h using 2
    ext p
    simp
  have heq1 : S.Definable 2 {p : Space 2 | p 1 * (1 + p 0) = p 0} := by
    have h := param_definable_poly_eq (S := S) (n := 2)
      (MvPolynomial.X 1 * (1 + MvPolynomial.X 0) - MvPolynomial.X 0)
    convert h using 2
    ext p
    simp
    constructor <;> intro h' <;> linarith
  have heq2 : S.Definable 2 {p : Space 2 | p 1 * (1 + -p 0) = p 0} := by
    have h := param_definable_poly_eq (S := S) (n := 2)
      (MvPolynomial.X 1 * (1 + -MvPolynomial.X 0) - MvPolynomial.X 0)
    convert h using 2
    ext p
    simp
    constructor <;> intro h' <;> linarith
  have hU1 := lemma_3_1_i_proof S hge heq1
  have hU2 := lemma_3_1_i_proof S hle heq2
  have hu := S.definable_union 2 hU1 hU2
  have hgoal : ({p : Space 2 | 0 ≤ p 0} ∩ {p : Space 2 | p 1 * (1 + p 0) = p 0} ∪
      {p : Space 2 | p 0 ≤ 0} ∩ {p : Space 2 | p 1 * (1 + -p 0) = p 0}) = squashRel := by
    ext p
    rw [squashRel]
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · rw [abs_of_nonneg h0]; exact h1
      · rw [abs_of_nonpos h0]; exact h1
    · intro h
      by_cases h0 : p 0 < 0
      · right
        exact ⟨le_of_lt h0, by rwa [abs_of_neg h0] at h⟩
      · left
        push_neg at h0
        exact ⟨h0, by rwa [abs_of_nonneg h0] at h⟩
  rwa [hgoal] at hu

/-- The coordinate map `(x₀, x₁, y, t) ↦ (x₀, x₁, t)` of `Space 4 → Space 3`. -/
def eA : Fin 3 → Fin 4 := fun i => if i = 0 then 0 else if i = 1 then 1 else 3

/-- The coordinate map `(x₀, x₁, y, t) ↦ (t, y)` of `Space 4 → Space 2`. -/
def eS : Fin 2 → Fin 4 := fun i => if i = 0 then 3 else 2

theorem finappend31_zero (x : Space 3) (z : Space 1) : Fin.append x z 0 = x 0 := by
  rw [show (0 : Fin 4) = Fin.castAdd 1 (0 : Fin 3) from rfl, Fin.append_left]

theorem finappend31_one (x : Space 3) (z : Space 1) : Fin.append x z 1 = x 1 := by
  rw [show (1 : Fin 4) = Fin.castAdd 1 (1 : Fin 3) from rfl, Fin.append_left]

theorem finappend31_two (x : Space 3) (z : Space 1) : Fin.append x z 2 = x 2 := by
  rw [show (2 : Fin 4) = Fin.castAdd 1 (2 : Fin 3) from rfl, Fin.append_left]

theorem finappend31_three (x : Space 3) (z : Space 1) : Fin.append x z 3 = z 0 := by
  rw [show (3 : Fin 4) = Fin.natAdd 3 (0 : Fin 1) from rfl, Fin.append_right]

theorem coordMap_eA_pair (x : Space 3) (z : Space 1) :
    coordMap eA (pair x z) = snocPt (init x) (z 0) := by
  funext i
  fin_cases i <;>
    simp [coordMap, eA, pair, snocPt, init, finappend31_zero, finappend31_one, finappend31_three]

theorem coordMap_eS_pair (x : Space 3) (z : Space 1) :
    coordMap eS (pair x z) = snocPt (sm1 (z 0)) (lastCoord x) := by
  funext j
  fin_cases j <;>
    simp [coordMap, eS, pair, snocPt, sm1, lastCoord, finappend31_two, finappend31_three]

/-- The image of the family `A ⊆ ℝ³` under the squashU2 map of the *fibre* coordinate. -/
def fiberSquash (A : Set (Space 3)) : Set (Space 3) :=
  {q | ∃ t : ℝ, snocPt (init q) t ∈ A ∧ lastCoord q = squashU2 t}

/-- **The squashed family is definable.** -/
theorem definable_fiberSquash {A : Set (Space 3)} (hA : S.Definable 3 A) :
    S.Definable 3 (fiberSquash A) := by
  have h1 : S.Definable 4 {w : Space 4 | coordMap eA w ∈ A} :=
    definable_coordMap_preimage S eA hA
  have h2 : S.Definable 4 {w : Space 4 | coordMap eS w ∈ squashRel} :=
    definable_coordMap_preimage S eS (definable_squashRel S)
  have h3 : S.Definable 4 ({w : Space 4 | coordMap eA w ∈ A} ∩
      {w : Space 4 | coordMap eS w ∈ squashRel}) := lemma_3_1_i_proof S h1 h2
  have h4 := definable_projLast S 1 h3
  have hgoal : {x : Space 3 | ∃ z : Space 1, pair x z ∈
      ({w : Space 4 | coordMap eA w ∈ A} ∩
        {w : Space 4 | coordMap eS w ∈ squashRel})} = fiberSquash A := by
    ext q
    constructor
    · rintro ⟨z, hz1, hz2⟩
      simp only [mem_ofPred_eq] at hz1 hz2
      rw [coordMap_eA_pair] at hz1
      rw [coordMap_eS_pair, mem_squashRel] at hz2
      exact ⟨z 0, hz1, hz2⟩
    · rintro ⟨t, ht, hsq⟩
      refine ⟨sm1 t, ?_, ?_⟩
      · simp only [mem_ofPred_eq]; rw [coordMap_eA_pair]; exact ht
      · simp only [mem_ofPred_eq]; rw [coordMap_eS_pair, mem_squashRel]; exact hsq
  rwa [hgoal] at h4

/-- **The fibres of the squashed family are the squashed fibres.** -/
theorem preFibR_fiberSquash {A : Set (Space 3)} (x : Space 2) :
    preFibR (fiberSquash A) x = squashU2 '' preFibR A x := by
  ext y
  simp only [preFibR, fiberSquash, mem_setOf_eq, mem_image, init_snocPt, lastCoord_snocPt]
  exact ⟨fun ⟨t, ht, hsq⟩ => ⟨t, ht, hsq.symm⟩, fun ⟨t, ht, hsq⟩ => ⟨t, ht, hsq.symm⟩⟩

/-- **The squashing does not change the fibre cardinality.** -/
theorem ncard_preFibR_fiberSquash {A : Set (Space 3)} (x : Space 2) :
    (preFibR (fiberSquash A) x).ncard = (preFibR A x).ncard := by
  rw [preFibR_fiberSquash, Set.ncard_image_of_injective _ squash_inj]

theorem finite_preFibR_fiberSquash {A : Set (Space 3)} (x : Space 2)
    (h : (preFibR A x).Finite) : (preFibR (fiberSquash A) x).Finite := by
  rw [preFibR_fiberSquash]
  exact h.image squashU2

/-- The squashed family really does have its fibres inside `(-1, 1)`. -/
theorem fiberSquash_range {A : Set (Space 3)} (x : Space 2) (t : ℝ)
    (ht : snocPt x t ∈ fiberSquash A) : t ∈ Ioo (-1 : ℝ) 1 := by
  simp only [fiberSquash, mem_ofPred_eq, init_snocPt, lastCoord_snocPt] at ht
  obtain ⟨s, -, hs⟩ := ht
  rw [hs]
  exact squash_mem s

/-- **`U₂` reduces to families whose fibres lie in `(-1, 1)`.**

This is `uniformFiniteness_of_unitFibers` of `lean-OMIN` in our interface: if every definable
`B ⊆ ℝ³` with finite fibres inside `(-1, 1)` has uniformly bounded fibre cardinality, then so
does every definable `A ⊆ ℝ³` with finite fibres.  (The good-locus argument needs the compact
interval, hence this normalisation.) -/
theorem u2_of_unitFibres
    (bounded : ∀ {B : Set (Space 3)}, S.Definable 3 B →
      (∀ (x : Space 2) (t : ℝ), snocPt x t ∈ B → t ∈ Ioo (-1 : ℝ) 1) →
      (∀ x : Space 2, (preFibR B x).Finite) →
      ∃ k : ℕ, ∀ x : Space 2, (preFibR B x).ncard ≤ k)
    {A : Set (Space 3)} (hA : S.Definable 3 A) (hfin : ∀ x : Space 2, (preFibR A x).Finite) :
    ∃ k : ℕ, ∀ x : Space 2, (preFibR A x).ncard ≤ k := by
  have hB : S.Definable 3 (fiberSquash A) := definable_fiberSquash S hA
  have hrange : ∀ (x : Space 2) (t : ℝ), snocPt x t ∈ fiberSquash A → t ∈ Ioo (-1 : ℝ) 1 := by
    intro x t ht
    simp only [fiberSquash, mem_setOf_eq, init_snocPt, lastCoord_snocPt] at ht
    obtain ⟨s, -, hs⟩ := ht
    rw [hs]
    exact squash_mem s
  have hBfin : ∀ x : Space 2, (preFibR (fiberSquash A) x).Finite :=
    fun x => finite_preFibR_fiberSquash x (hfin x)
  obtain ⟨k, hk⟩ := bounded hB hrange hBfin
  exact ⟨k, fun x => by rw [← ncard_preFibR_fiberSquash x]; exact hk x⟩

/-! ## 7. The residual of `UF_2`: the open cells of `ℝ²`

The low-dimensional cells are bounded by `uniformBound_lowDimCell_two`; the *only* cells of the
cell decomposition of `ℝ²` (`theorem36_two_unconditional`) that are not covered are the open
ones.  So `UF_2` is exactly the statement that the fibre count is bounded on every open cell.
This complements `Section3/LevelStep.lean`'s reduction of the `m = 3` step to `RefinedCD S 2`:
it names the same gap in the counting language. -/

/-- **The open-cell bound**: on every open cell of `ℝ²`, the vertical fibre count is bounded. -/
def U2OpenCellBound (S : OMinStructure) : Prop :=
  ∀ (A : Set (Space 3)), S.Definable 3 A → (∀ y : Space 2, (preFibR A y).Finite) →
    ∀ (C : Set (Space 2)), IsCell S 2 C 2 → ∃ M : ℕ, ∀ y ∈ C, (preFibR A y).ncard ≤ M

/-- **`UF_2` follows from the open-cell bound.**  A cell decomposition of the base
(`theorem36_two_unconditional`, unconditional) has cells of index `≤ 2` only; the cells of
index `≤ 1` are handled by `uniformBound_lowDimCell_two`, the index-2 cells by the hypothesis,
and finitely many cells give a global bound. -/
theorem uf2_of_openCellBound (h : U2OpenCellBound S) : UF2 S := by
  intro A hA hfin
  have hempty : ∀ x : Space 1, (vfib (∅ : Set (Space 2)) x).Finite := by
    intro x
    rw [show vfib (∅ : Set (Space 2)) x = ∅ from by
      ext y
      simp [vfib, fibSet]]
    exact Set.finite_empty
  obtain ⟨D, hcell, hdisj, hcov, hpart⟩ :=
    theorem36_two_unconditional (S := S) (A := (∅ : Set (Space 2))) (S.definable_empty 2) hempty
  refine exists_uniformBound_of_finite_cover (m := 2) (A := A) D hcov ?_
  intro C hC
  obtain ⟨d, hd⟩ := hcell C hC
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · exact uniformBound_lowDimCell_two S hA hfin hd (by omega)
  · have hd' : d = 2 := le_antisymm (IsCell.index_le hd) hd2
    subst hd'
    exact h A hA hfin C hd

/-- **`UF_2` is equivalent to the open-cell bound** (the converse is immediate). -/
theorem uf2_iff_openCellBound : UF2 S ↔ U2OpenCellBound S := by
  constructor
  · intro hUF A hA hfin C _
    obtain ⟨M, hM⟩ := hUF A hA hfin
    exact ⟨M, fun y _ => hM y⟩
  · exact uf2_of_openCellBound S

/-- **The open-cell bound for families whose fibres lie inside `(-1, 1)`.**  The good-locus
argument needs the compact interval, so this is the sharp form of the residual. -/
def U2OpenCellBoundUnit (S : OMinStructure) : Prop :=
  ∀ (A : Set (Space 3)), S.Definable 3 A →
    (∀ (x : Space 2) (t : ℝ), snocPt x t ∈ A → t ∈ Ioo (-1 : ℝ) 1) →
    (∀ y : Space 2, (preFibR A y).Finite) →
    ∀ (C : Set (Space 2)), IsCell S 2 C 2 → ∃ M : ℕ, ∀ y ∈ C, (preFibR A y).ncard ≤ M

/-- **`UF_2` is equivalent to the open-cell bound in the unit-fibre case.**  Forward: restrict.
Backward: squashU2 the fibre coordinate of an arbitrary family (`fiberSquash`), which keeps the
fibre cardinalities and puts the fibres inside `(-1, 1)`. -/
theorem uf2_iff_openCellBoundUnit : UF2 S ↔ U2OpenCellBoundUnit S := by
  constructor
  · intro hUF A hA _ hfin C _
    obtain ⟨M, hM⟩ := hUF A hA hfin
    exact ⟨M, fun y _ => hM y⟩
  · intro h
    refine uf2_of_openCellBound S (fun A hA hfin C hC => ?_)
    have hB : S.Definable 3 (fiberSquash A) := definable_fiberSquash S hA
    have hBfin : ∀ y : Space 2, (preFibR (fiberSquash A) y).Finite :=
      fun y => finite_preFibR_fiberSquash y (hfin y)
    obtain ⟨M, hM⟩ := h (fiberSquash A) hB (fun x t => fiberSquash_range x t) hBfin C hC
    exact ⟨M, fun y hy => by rw [← ncard_preFibR_fiberSquash y]; exact hM y hy⟩

/-! ## 8. Match with the repository's naming (`Section3/LevelStep.lean`) -/

theorem preFibR_eq_vfibK {A : Set (Space 3)} (x : Space 2) : preFibR A x = vfibK A x := rfl

/-- `UF2` in the `preFibR` form of `MapCalculus`. -/
theorem uf2_preFibR : UF2 S ↔ ∀ Z : Set (Space 3), S.Definable 3 Z →
    (∀ x : Space 2, (preFibR Z x).Finite) →
      ∃ M : ℕ, ∀ x : Space 2, (preFibR Z x).ncard ≤ M := by
  constructor
  · intro h Z hZ hfin
    obtain ⟨M, hM⟩ := h Z hZ (fun x => by rw [← preFibR_eq_vfibK]; exact hfin x)
    exact ⟨M, fun x => by rw [preFibR_eq_vfibK]; exact hM x⟩
  · intro h Z hZ hfin
    obtain ⟨M, hM⟩ := h Z hZ (fun x => by rw [preFibR_eq_vfibK]; exact hfin x)
    exact ⟨M, fun x => by rw [← preFibR_eq_vfibK]; exact hM x⟩

/-! ## 9. The set clause of `RefinedCD` is redundant

`RefinedCD S K` asks for a cell decomposition adapted to a finite family of definable *sets* and
on whose cells a finite family of definable *functions* is continuous.  The set clause follows
from the function clause: the indicator `1_F` of a definable set `F` is a definable real-valued
function, a cell is preconnected (`IsCell.isPreconnected`), hence a continuous `{0,1}`-valued
function on it is constant, hence the cell lies inside `F` or is disjoint from it.

So `RefinedCD S K` reduces to the *function clause alone*: piecewise continuity of a finite
family of real-valued definable functions.  At `K = 2` this is the multi-function form of
`HasRecursivePiecewiseContinuity 2`, and it is where `RefinedCD S 2` — the residual of the
`m = 3` step — really lives. -/

/-- The indicator function of a set. -/
noncomputable def ind {K : ℕ} (F : Set (Space K)) (x : Space K) : ℝ :=
  Set.indicator F (fun _ => (1 : ℝ)) x

theorem ind_of_mem {K : ℕ} {F : Set (Space K)} {x : Space K} (h : x ∈ F) : ind F x = 1 := by
  rw [ind, Set.indicator_of_mem h]

theorem ind_of_notMem {K : ℕ} {F : Set (Space K)} {x : Space K} (h : x ∉ F) : ind F x = 0 := by
  rw [ind, Set.indicator_of_notMem h]

theorem ind_zero_one {K : ℕ} (F : Set (Space K)) (x : Space K) :
    ind F x = 0 ∨ ind F x = 1 := by
  by_cases h : x ∈ F
  · exact Or.inr (ind_of_mem h)
  · exact Or.inl (ind_of_notMem h)

theorem ind_eq_one_iff {K : ℕ} {F : Set (Space K)} {x : Space K} : ind F x = 1 ↔ x ∈ F := by
  constructor
  · intro h
    by_contra hx
    rw [ind_of_notMem hx] at h
    exact absurd h (by norm_num)
  · exact ind_of_mem

/-- **The indicator of a definable set is a definable map.** -/
theorem definable_indicator {K : ℕ} {F : Set (Space K)} (hF : S.Definable K F) :
    S.IsDefinableMap (fun x : Space K => (fun _ : Fin 1 => ind F x)) := by
  have h1 : S.Definable (K + 1) {p : Space (K + 1) | init p ∈ F} := by
    have h := definable_preimage_coordEmb S (Fin.castSucc : Fin K → Fin (K + 1)) hF
    convert h using 2
    ext p
    rfl
  have h2 : S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = 1} := by
    have h := definable_preimage_coordEmb S (fun _ : Fin 1 => Fin.last K)
      (S.definable_point 1)
    convert h using 2
    ext p
    rfl
  have h3 : S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = 0} := by
    have h := definable_preimage_coordEmb S (fun _ : Fin 1 => Fin.last K)
      (S.definable_point 0)
    convert h using 2
    ext p
    rfl
  have h4 : S.Definable (K + 1) ({p : Space (K + 1) | init p ∈ F} ∩
      {p : Space (K + 1) | lastCoord p = 1}) := lemma_3_1_i_proof S h1 h2
  have h5 : S.Definable (K + 1) ({p : Space (K + 1) | init p ∈ F}ᶜ ∩
      {p : Space (K + 1) | lastCoord p = 0}) :=
    lemma_3_1_i_proof S (S.definable_compl (K + 1) h1) h3
  have h6 := S.definable_union (K + 1) h4 h5
  show S.Definable (K + 1) (graphOf (fun x : Space K => (fun _ : Fin 1 => ind F x)))
  rw [graphOf_space_one_eq]
  convert h6 using 2
  ext p
  show lastCoord p = ind F (init p) ↔
    p ∈ ({q : Space (K + 1) | init q ∈ F} ∩ {q : Space (K + 1) | lastCoord q = 1}) ∪
      ({q : Space (K + 1) | init q ∈ F}ᶜ ∩ {q : Space (K + 1) | lastCoord q = 0})
  constructor
  · intro h
    by_cases hF' : init p ∈ F
    · left
      refine ⟨hF', ?_⟩
      show lastCoord p = 1
      rw [h, ind_eq_one_iff.mpr hF']
    · right
      refine ⟨hF', ?_⟩
      show lastCoord p = 0
      rw [h, ind_of_notMem hF']
  · rintro (⟨hF', h1'⟩ | ⟨hF', h0'⟩)
    · have hF'' : init p ∈ F := hF'
      have h1'' : lastCoord p = 1 := h1'
      rw [ind_eq_one_iff.mpr hF'', h1'']
    · have hF'' : init p ∉ F := hF'
      have h0'' : lastCoord p = 0 := h0'
      rw [ind_of_notMem hF'', h0'']

/-- **Piecewise continuity at `K` for a finite family of real-valued definable functions.**  This
is `RefinedCD`'s function clause with the set family dropped. -/
def PCones (S : OMinStructure) (K : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (g : κ → Space K → ℝ),
    (∀ i, S.IsDefinableMap (fun x => (fun _ : Fin 1 => g i x))) →
    ∀ (P : Set (Space K)), S.Definable K P →
    ∃ D : Finset (Set (Space K)),
      (∀ C ∈ D, ∃ d : ℕ, IsCell S K C d) ∧
      (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
      (∀ x : Space K, ∃ C ∈ D, x ∈ C) ∧
      (∀ i, ∀ C ∈ D, C ⊆ P → ContinuousOn (g i) C)

/-- **A continuous `{0,1}`-valued function on a preconnected set is constant**, so a cell on
which the indicator of `F` is continuous lies inside `F` or is disjoint from it. -/
theorem cell_subset_or_disjoint_of_continuousOn_indicator {K : ℕ} {F : Set (Space K)}
    {C : Set (Space K)} (hpre : IsPreconnected C)
    (hcont : ContinuousOn (ind F) C) : C ⊆ F ∨ Disjoint C F := by
  have himg : IsPreconnected (ind F '' C) := hpre.image _ hcont
  have hsub : ∀ z ∈ ind F '' C, z = 0 ∨ z = 1 := by
    rintro z ⟨x, -, rfl⟩
    exact ind_zero_one F x
  have hss : Set.Subsingleton (ind F '' C) := by
    intro a ha b hb
    rcases hsub a ha with ha0 | ha1 <;> rcases hsub b hb with hb0 | hb1
    · rw [ha0, hb0]
    · exfalso
      have h0 : (0 : ℝ) ∈ ind F '' C := by rw [← ha0]; exact ha
      have h1 : (1 : ℝ) ∈ ind F '' C := by rw [← hb1]; exact hb
      have hmem : (1 / 2 : ℝ) ∈ ind F '' C :=
        himg.ordConnected.out' h0 h1 ⟨by norm_num, by norm_num⟩
      rcases hsub _ hmem with h | h <;> norm_num at h
    · exfalso
      have h0 : (0 : ℝ) ∈ ind F '' C := by rw [← hb0]; exact hb
      have h1 : (1 : ℝ) ∈ ind F '' C := by rw [← ha1]; exact ha
      have hmem : (1 / 2 : ℝ) ∈ ind F '' C :=
        himg.ordConnected.out' h0 h1 ⟨by norm_num, by norm_num⟩
      rcases hsub _ hmem with h | h <;> norm_num at h
    · rw [ha1, hb1]
  have hconst : ∀ x ∈ C, ∀ y ∈ C, ind F x = ind F y :=
    fun x hx y hy => hss ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  by_cases hne : (C ∩ F).Nonempty
  · left
    obtain ⟨x, hxC, hxF⟩ := hne
    intro y hy
    have h1 : ind F y = ind F x := hconst y hy x hxC
    rw [ind_of_mem hxF] at h1
    exact ind_eq_one_iff.mp h1
  · right
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzC, hzF⟩
    exact hne ⟨z, hzC, hzF⟩

/-- **`RefinedCD S K` follows from its function clause alone** (`PCones S K`).

The set family is coded into the function family by its indicator functions: a cell on which
every indicator is continuous is preconnected and hence carried into `{0}` or `{1}`, i.e. lies
inside the set or is disjoint from it. -/
theorem refinedCD_of_pcones (h : PCones S K) : RefinedCD S K := by
  intro ι _ F hF κ _ g hg P hP
  classical
  obtain ⟨D, hcell, hdisj, hcov, hcont⟩ :=
    h (Sum ι κ) (fun p => Sum.elim (fun i => ind (F i)) (fun j => g j) p)
      (fun p => by
        rcases p with i | j
        · exact definable_indicator S (hF i)
        · exact hg j)
      univ (definable_univ S K)
  refine ⟨D, hcell, hdisj, hcov, ?_, ?_⟩
  · intro i C hC
    obtain ⟨d, hd⟩ := hcell C hC
    exact cell_subset_or_disjoint_of_continuousOn_indicator
      (IsCell.isPreconnected hd) (hcont (Sum.inl i) C hC (subset_univ C))
  · intro i C hC hCP
    exact hcont (Sum.inr i) C hC (subset_univ C)

/-- At `K = 2`: `RefinedCD S 2` follows from piecewise continuity at `2` of finite families of
definable functions. -/
theorem refinedCD_two_of_pcones (h : PCones S 2) : RefinedCD S 2 := refinedCD_of_pcones S h

/-- **The endgame statement of the swarm, with the weakest hypothesis I can produce**:
piecewise continuity at `2` for finite families of definable functions implies
`UF_2 ↔ CD_3fin` (hence every cell decomposition of `ℝ³` for finite-fibre sets and uniform
finiteness over `ℝ²` are equivalent, both following from either one). -/
theorem uf2_iff_cd3fin_of_pcones (h : PCones S 2) : UF2 S ↔ CD3fin S :=
  uf_iff_cd_succ (S := S) (K := 2) (by norm_num) (refinedCD_two_of_pcones S h)

/-! ## 10. `PCones` from single-function piecewise continuity plus refinement

`RefinedCD`'s remaining content (after §9) is `PCones`: piecewise continuity at `K` for a *finite
family* of definable functions.  Two ingredients turn the *single*-function statement into the
family statement:

* `PCsingle S K` — the reference's `HasRecursivePiecewiseContinuity` clause for one function
  (without the cylindricality requirement), i.e. what `PC_2` supplies at `K = 2`;
* `CDRefine S K` — a common refinement of two cell decompositions of `Space K`.

The refinement is what is genuinely missing at `K = 2` (at `K = 1` it is trivial, which is why
`refinedCD_one` is provable from one-dimensional o-minimality).  This file does not prove
`CDRefine`; it isolates it. -/

/-- **Single-function piecewise continuity at `K`**: for a definable real function `g` and a
definable region `P` there is a cell decomposition of `Space K` adapted to `P` on whose cells
inside `P` the function `g` is continuous. -/
def PCsingle (S : OMinStructure) (K : ℕ) : Prop :=
  ∀ (g : Space K → ℝ), S.IsDefinableMap (fun x => (fun _ : Fin 1 => g x)) →
    ∀ (P : Set (Space K)), S.Definable K P →
    ∃ D : Finset (Set (Space K)),
      (∀ C ∈ D, ∃ d : ℕ, IsCell S K C d) ∧
      (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
      (∀ x : Space K, ∃ C ∈ D, x ∈ C) ∧
      (∀ C ∈ D, C ⊆ P ∨ Disjoint C P) ∧
      (∀ C ∈ D, C ⊆ P → ContinuousOn g C)

/-- **Common refinement of two cell decompositions of `Space K`.** -/
def CDRefine (S : OMinStructure) (K : ℕ) : Prop :=
  ∀ (D D' : Finset (Set (Space K))),
    (∀ C ∈ D, ∃ d : ℕ, IsCell S K C d) →
    (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') →
    (∀ x : Space K, ∃ C ∈ D, x ∈ C) →
    (∀ C ∈ D', ∃ d : ℕ, IsCell S K C d) →
    (∀ C ∈ D', ∀ C' ∈ D', C ≠ C' → Disjoint C C') →
    (∀ x : Space K, ∃ C ∈ D', x ∈ C) →
    ∃ D'' : Finset (Set (Space K)),
      (∀ C ∈ D'', ∃ d : ℕ, IsCell S K C d) ∧
      (∀ C ∈ D'', ∀ C' ∈ D'', C ≠ C' → Disjoint C C') ∧
      (∀ x : Space K, ∃ C ∈ D'', x ∈ C) ∧
      (∀ C ∈ D'', ∃ C₀ ∈ D, C ⊆ C₀) ∧
      (∀ C ∈ D'', ∃ C₀ ∈ D', C ⊆ C₀)

/-- A continuous function on a subset of the empty set. -/
private theorem continuousOn_of_subset_empty {K : ℕ} {f : Space K → ℝ} {C : Set (Space K)}
    (h : C ⊆ ∅) : ContinuousOn f C := by
  rw [Set.subset_empty_iff] at h
  rw [h]
  exact continuousOn_empty (f := f)

/-- **`PCones S K` from single-function piecewise continuity plus refinement.** -/
theorem pcones_of_pcsingle_refine {K : ℕ} (hPC : PCsingle S K) (hR : CDRefine S K) :
    PCones S K := by
  classical
  intro κ _ g hg P hP
  -- the starting decomposition: adapted to `P`, from the indicator of `P`
  obtain ⟨D₀, hD₀cell, hD₀disj, hD₀cov, -, hD₀cont⟩ :=
    hPC (ind P) (definable_indicator S hP) univ (definable_univ S K)
  have hD₀adP : ∀ C ∈ D₀, C ⊆ P ∨ Disjoint C P := by
    intro C hC
    obtain ⟨d, hd⟩ := hD₀cell C hC
    exact cell_subset_or_disjoint_of_continuousOn_indicator (IsCell.isPreconnected hd)
      (hD₀cont C hC (subset_univ C))
  -- the induction over the finite family
  have key : ∀ s : Finset κ, ∃ D : Finset (Set (Space K)),
      (∀ C ∈ D, ∃ d : ℕ, IsCell S K C d) ∧
      (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
      (∀ x : Space K, ∃ C ∈ D, x ∈ C) ∧
      (∀ C ∈ D, C ⊆ P ∨ Disjoint C P) ∧
      (∀ i ∈ s, ∀ C ∈ D, C ⊆ P → ContinuousOn (g i) C) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨D₀, hD₀cell, hD₀disj, hD₀cov, hD₀adP, by simp⟩
    | insert i₀ s hi₀ ih =>
        obtain ⟨D, hcell, hdisj, hcov, had, hcont⟩ := ih
        obtain ⟨D', hcell', hdisj', hcov', had', hcont'⟩ := hPC (g i₀) (hg i₀) P hP
        obtain ⟨D'', hcell'', hdisj'', hcov'', hsub, hsub'⟩ :=
          hR D D' hcell hdisj hcov hcell' hdisj' hcov'
        refine ⟨D'', hcell'', hdisj'', hcov'', ?_, ?_⟩
        · intro C hC
          obtain ⟨C₀, hC₀, hCC₀⟩ := hsub' C hC
          rcases had' C₀ hC₀ with h | h
          · exact Or.inl (hCC₀.trans h)
          · exact Or.inr (h.mono_left hCC₀)
        · intro i hi C hC hCP
          rcases Finset.mem_insert.mp hi with rfl | his
          · obtain ⟨C₀, hC₀, hCC₀⟩ := hsub' C hC
            rcases had' C₀ hC₀ with h | h
            · exact (hcont' C₀ hC₀ h).mono hCC₀
            · exact continuousOn_of_subset_empty
                (fun x hx => Set.disjoint_left.mp h (hCC₀ hx) (hCP hx))
          · obtain ⟨C₀, hC₀, hCC₀⟩ := hsub C hC
            rcases had C₀ hC₀ with h | h
            · exact (hcont i his C₀ hC₀ h).mono hCC₀
            · exact continuousOn_of_subset_empty
                (fun x hx => Set.disjoint_left.mp h (hCC₀ hx) (hCP hx))
  obtain ⟨D, hcell, hdisj, hcov, -, hcont⟩ := key Finset.univ
  exact ⟨D, hcell, hdisj, hcov, fun i C hC hCP => hcont i (Finset.mem_univ i) C hC hCP⟩

/-- **`RefinedCD S 2` from `PCsingle S 2` and refinement at `2`.** -/
theorem refinedCD_two_of_pcsingle_refine (hPC : PCsingle S 2) (hR : CDRefine S 2) :
    RefinedCD S 2 :=
  refinedCD_two_of_pcones S (pcones_of_pcsingle_refine S hPC hR)

/- Axiom audit. -/
#print axioms CountingOMinimal.uniformBound_lowDimCell_two
#print axioms CountingOMinimal.uniformBound_graphCell
#print axioms CountingOMinimal.uniformBound_ivlSegmentCell
#print axioms CountingOMinimal.u2_of_unitFibres
#print axioms CountingOMinimal.definable_squashRel
#print axioms CountingOMinimal.squash_inj
#print axioms CountingOMinimal.uf2_of_openCellBound
#print axioms CountingOMinimal.uf2_iff_openCellBound
#print axioms CountingOMinimal.uf2_preFibR
#print axioms CountingOMinimal.uf2_iff_openCellBoundUnit
#print axioms CountingOMinimal.fiberSquash_range
#print axioms CountingOMinimal.definable_indicator
#print axioms CountingOMinimal.refinedCD_of_pcones
#print axioms CountingOMinimal.cell_subset_or_disjoint_of_continuousOn_indicator
#print axioms CountingOMinimal.refinedCD_two_of_pcones
#print axioms CountingOMinimal.uf2_iff_cd3fin_of_pcones
#print axioms CountingOMinimal.pcones_of_pcsingle_refine
#print axioms CountingOMinimal.refinedCD_two_of_pcsingle_refine

end
end CountingOMinimal
