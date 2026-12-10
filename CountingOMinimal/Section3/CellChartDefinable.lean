/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Lemma 1 of four: every cell carries a definable chart

`IsCell.exists_definableCellChart : IsCell S n C d → ∃ c : CellChart n d C,
S.Definable (d + n) (graphOf c.φ)`, and `IsCell.exists_dmapOn_chart` in the `DMapOn` form that
`definable_substitution` and `PiecewiseContinuity` consume.  The `ivl` case is the compressed
chart (`Ω` with `κ` on both the height and the value), the endpoint patterns being split into
`_of_ne_top` / `_of_ne_bot` rather than case-analysed inside the proof.

Member `m4` of swarm `smxdglr5e`; see `docs/plan.md` §5o-undecies, §5o-duodecies.
-/
import CountingOMinimal.Section3.CellChart
import CountingOMinimal.Section3.BlockCalc
import CountingOMinimal.Section3.CellGeometry

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 1. `graphOf` versus `graphOn` for `Space 1`-valued maps -/

/-- For a `Space 1`-valued map, `graphOf` and `graphOn` of its coordinate agree. -/
theorem graphOf_spaceOne_eq {d : ℕ} (f : Space d → Space 1) :
    graphOf f = graphOn (fun u : Space d => f u 0) := by
  ext p
  simp only [graphOf, graphOn, mem_ofPred_eq, fst_eq_init', snd_eq_last']
  constructor
  · intro h
    have h0 := congrFun h 0
    simpa [lastCoord] using h0
  · intro h
    funext i
    rw [Subsingleton.elim i 0]
    simpa [lastCoord] using h

/-- `DMapOn` for a `Space 1`-valued map, from definability of its `graphOn`. -/
theorem dmapOn_of_graphOn {d : ℕ} {f : Space d → Space 1}
    (h : S.Definable (d + 1) (graphOn (fun u : Space d => f u 0))) :
    DMapOn S univ f := by
  rw [DMapOn]
  have hset : {q : Space (d + 1) | fst q ∈ (univ : Set (Space d)) ∧ snd q = f (fst q)}
      = graphOf f := by
    ext q
    simp only [mem_ofPred_eq, mem_univ, true_and, graphOf]
    exact eq_comm
  rw [hset, graphOf_spaceOne_eq]
  exact h

/-- Definability of the `graphOn` of a `Space 1`-valued map, from `DMapOn`. -/
theorem graphOn_of_dmapOn {d : ℕ} {f : Space d → Space 1} (h : DMapOn S univ f) :
    S.Definable (d + 1) (graphOn (fun u : Space d => f u 0)) := by
  rw [← graphOf_spaceOne_eq]
  exact graphOf_of_dmapOn_univ h

/-! ## 2. The `point` constructor -/

/-- The point chart in the `DMapOn` form. -/
theorem exists_definableCellChart_point' (r : ℝ) :
    ∃ c : CellChart 1 0 {x : Space 1 | x 0 = r}, DMapOn S univ c.φ :=
  ⟨{ φ := fun _ => fun _ => r
     ψ := fun _ => fun i => i.elim0
     contφ := continuous_const
     contψ := continuous_const.continuousOn
     mapsTo := fun u _ => rfl
     left := fun u => by funext i; exact i.elim0
     right := fun p hp => by
       funext i
       rw [Subsingleton.elim i 0]
       exact hp.symm },
   dmapOn_const S (definable_univ S 0) _⟩

/-- The point chart, with a definable `φ`. -/
theorem exists_definableCellChart_point (r : ℝ) :
    ∃ c : CellChart 1 0 {x : Space 1 | x 0 = r}, S.Definable (0 + 1) (graphOf c.φ) := by
  obtain ⟨c, hc⟩ := exists_definableCellChart_point' (S := S) r
  exact ⟨c, graphOf_of_dmapOn_univ hc⟩

/-! ## 3. The compression `ccK` and its inverse are definable -/

/-- `{x : Space 2 | 0 ≤ x 0}`. -/
theorem definable_coord_nonneg2 : S.Definable 2 {p : Space 2 | 0 ≤ p 0} := by
  have h : S.Definable 2 {p : Space 2 | p 0 < 0} := by
    have h := param_definable_poly_lt (S := S) (n := 2) (MvPolynomial.X 0)
    convert h using 2
    ext p
    simp
  have hc := S.definable_compl 2 h
  convert hc using 2
  ext p
  simp

theorem definable_coord_lt_zero2 : S.Definable 2 {p : Space 2 | p 0 < 0} := by
  have h := param_definable_poly_lt (S := S) (n := 2) (MvPolynomial.X 0)
  convert h using 2
  ext p
  simp

theorem definable_coord_gt_neg_one2 : S.Definable 2 {p : Space 2 | -1 < p 0} := by
  have h := param_definable_poly_lt (S := S) (n := 2)
    (-(MvPolynomial.X 0) - MvPolynomial.C 1)
  have hset : {p : Space 2 | MvPolynomial.eval p (-(MvPolynomial.X 0) - MvPolynomial.C 1) < 0}
      = {p : Space 2 | -1 < p 0} := by
    ext p
    simp only [mem_ofPred_eq, MvPolynomial.eval_sub, MvPolynomial.eval_neg,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
    constructor <;> intro h <;> linarith
  rw [hset] at h
  exact h

/-- The graph of the polynomial equation `P = 0` in two variables. -/
theorem definable_poly2_eq' (P : MvPolynomial (Fin 2) ℝ) :
    S.Definable 2 {p : Space 2 | MvPolynomial.eval p P = 0} :=
  param_definable_poly_eq (S := S) P

/-- **The graph of `ccK` is definable.** -/
theorem definable_ccK_graph : S.Definable 2 {p : Space 2 | p 1 = ccK (p 0)} := by
  have hnonneg : S.Definable 2 {p : Space 2 | 0 ≤ p 0} := definable_coord_nonneg2 (S := S)
  have hneg : S.Definable 2 {p : Space 2 | p 0 < 0} := definable_coord_lt_zero2 (S := S)
  have hpoly1 : S.Definable 2 {p : Space 2 | p 1 * (1 + p 0) = p 0} := by
    have h := definable_poly2_eq' (S := S)
      (MvPolynomial.X 1 * (1 + MvPolynomial.X 0) - MvPolynomial.X 0)
    convert h using 2
    ext p
    simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_add, sub_eq_zero]
  have hpoly2 : S.Definable 2 {p : Space 2 | p 1 * (1 - p 0) = p 0} := by
    have h := definable_poly2_eq' (S := S)
      (MvPolynomial.X 1 * (1 - MvPolynomial.X 0) - MvPolynomial.X 0)
    convert h using 2
    ext p
    simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul, sub_eq_zero]
  have h1 : S.Definable 2 {p : Space 2 | 0 ≤ p 0 ∧ p 1 * (1 + p 0) = p 0} := by
    have h := lemma_3_1_i_proof S hnonneg hpoly1
    convert h using 2
    ext p
    simp
  have h2 : S.Definable 2 {p : Space 2 | p 0 < 0 ∧ p 1 * (1 - p 0) = p 0} := by
    have h := lemma_3_1_i_proof S hneg hpoly2
    convert h using 2
    ext p
    simp
  have hset : {p : Space 2 | p 1 = ccK (p 0)}
      = {p : Space 2 | 0 ≤ p 0 ∧ p 1 * (1 + p 0) = p 0} ∪
        {p : Space 2 | p 0 < 0 ∧ p 1 * (1 - p 0) = p 0} := by
    ext p
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_or_ge (p 0) 0 with h0 | h0
      · refine Or.inr ⟨h0, ?_⟩
        rw [h, ccK_of_nonpos h0.le]
        have hne : (1 - p 0) ≠ 0 := by linarith
        field_simp
      · refine Or.inl ⟨h0, ?_⟩
        rw [h, ccK_of_nonneg h0]
        have hne : (1 + p 0) ≠ 0 := by linarith
        field_simp
    · rintro (⟨h0, he⟩ | ⟨h0, he⟩)
      · rw [ccK_of_nonneg h0, eq_div_iff (by linarith : (1 + p 0) ≠ 0)]
        exact he
      · rw [ccK_of_nonpos h0.le, eq_div_iff (by linarith : (1 - p 0) ≠ 0)]
        exact he
  rw [hset]
  exact S.definable_union 2 h1 h2

/-- **The graph of `ccKinv` on `(-1,1)` is definable.** -/
theorem definable_ccKinv_graph : S.Definable 2
    {p : Space 2 | -1 < p 0 ∧ p 0 < 1 ∧ p 1 = ccKinv (p 0)} := by
  have hnonneg : S.Definable 2 {p : Space 2 | 0 ≤ p 0} := definable_coord_nonneg2 (S := S)
  have hneg : S.Definable 2 {p : Space 2 | p 0 < 0} := definable_coord_lt_zero2 (S := S)
  have hlt1 : S.Definable 2 {p : Space 2 | p 0 < 1} := param_definable_coord_lt_one (S := S) 0
  have hgt1 : S.Definable 2 {p : Space 2 | -1 < p 0} := definable_coord_gt_neg_one2 (S := S)
  have hpoly1 : S.Definable 2 {p : Space 2 | p 1 * (1 - p 0) = p 0} := by
    have h := definable_poly2_eq' (S := S)
      (MvPolynomial.X 1 * (1 - MvPolynomial.X 0) - MvPolynomial.X 0)
    convert h using 2
    ext p
    simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul, sub_eq_zero]
  have hpoly2 : S.Definable 2 {p : Space 2 | p 1 * (1 + p 0) = p 0} := by
    have h := definable_poly2_eq' (S := S)
      (MvPolynomial.X 1 * (1 + MvPolynomial.X 0) - MvPolynomial.X 0)
    convert h using 2
    ext p
    simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_add, sub_eq_zero]
  have h1 : S.Definable 2 {p : Space 2 | 0 ≤ p 0 ∧ p 0 < 1 ∧ p 1 * (1 - p 0) = p 0} := by
    have h := lemma_3_1_i_proof S hnonneg (lemma_3_1_i_proof S hlt1 hpoly1)
    convert h using 2
    ext p
    simp
  have h2 : S.Definable 2 {p : Space 2 | p 0 < 0 ∧ -1 < p 0 ∧ p 1 * (1 + p 0) = p 0} := by
    have h := lemma_3_1_i_proof S hneg (lemma_3_1_i_proof S hgt1 hpoly2)
    convert h using 2
    ext p
    simp
  have hset : {p : Space 2 | -1 < p 0 ∧ p 0 < 1 ∧ p 1 = ccKinv (p 0)}
      = {p : Space 2 | 0 ≤ p 0 ∧ p 0 < 1 ∧ p 1 * (1 - p 0) = p 0} ∪
        {p : Space 2 | p 0 < 0 ∧ -1 < p 0 ∧ p 1 * (1 + p 0) = p 0} := by
    ext p
    simp only [mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨hgt, hlt, h⟩
      rcases lt_or_ge (p 0) 0 with h0 | h0
      · refine Or.inr ⟨h0, hgt, ?_⟩
        rw [h, ccKinv, abs_of_neg h0,
          show (1 : ℝ) - -p 0 = 1 + p 0 by ring]
        have hne : (1 + p 0) ≠ 0 := by linarith
        field_simp
      · refine Or.inl ⟨h0, hlt, ?_⟩
        rw [h, ccKinv, abs_of_nonneg h0]
        have hne : (1 - p 0) ≠ 0 := by linarith
        field_simp
    · rintro (⟨h0, hlt, he⟩ | ⟨h0, hgt, he⟩)
      · refine ⟨by linarith, hlt, ?_⟩
        rw [ccKinv, abs_of_nonneg h0, eq_div_iff (by linarith : (1 - p 0) ≠ 0)]
        exact he
      · refine ⟨hgt, by linarith, ?_⟩
        rw [ccKinv, abs_of_neg h0, show (1 : ℝ) - -p 0 = 1 + p 0 by ring,
          eq_div_iff (by linarith : (1 + p 0) ≠ 0)]
        exact he
  rw [hset]
  exact S.definable_union 2 h1 h2

end
end CountingOMinimal

#print axioms CountingOMinimal.graphOf_spaceOne_eq
#print axioms CountingOMinimal.dmapOn_of_graphOn
#print axioms CountingOMinimal.graphOn_of_dmapOn
#print axioms CountingOMinimal.exists_definableCellChart_point
#print axioms CountingOMinimal.exists_definableCellChart_point'
#print axioms CountingOMinimal.definable_ccK_graph
#print axioms CountingOMinimal.definable_ccKinv_graph


namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 4. Two-point lemmas -/

/-- Two `Space 1`-valued constant maps are equal iff their values are. -/
theorem fun_one_eq_iff {α : Type*} (a b : α) :
    ((fun _ : Fin 1 => a) = (fun _ : Fin 1 => b)) ↔ a = b := by
  constructor
  · intro h; exact congrFun h 0
  · intro h; funext i; exact h

theorem snocPt_zero_one' (y : Space 1) (t : ℝ) :
    (snocPt y t : Space 2) (Fin.castSucc 0) = y 0 :=
  congrFun (init_snocPt y t) 0

theorem snocPt_last_one' (y : Space 1) (t : ℝ) :
    (snocPt y t : Space 2) (Fin.last 1) = t :=
  lastCoord_snocPt y t

/-! ## 5. The interval chart: `ccOmega` with constant endpoints is definable -/

/-- The affine graph `w = A + ((y + 1) * (1/2)) * (B - A)` is definable. -/
theorem definable_ccSig_affine (A B : ℝ) :
    S.Definable 2 {q : Space 2 | q 1 = A + ((q 0 + 1) * (1 / 2)) * (B - A)} := by
  have h := definable_poly2_eq' (S := S)
    (MvPolynomial.X 1 - (MvPolynomial.C A + (MvPolynomial.X 0 + MvPolynomial.C 1) *
      MvPolynomial.C (1 / 2) * MvPolynomial.C (B - A)))
  convert h using 2
  ext q
  simp only [mem_ofPred_eq, MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_mul,
    MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]

/-- The `graphOn` of `ccK` is definable. -/
theorem definable_graphOn_ccK :
    S.Definable 2 (graphOn (fun s : Space 1 => ccK (s 0))) := by
  have hset : graphOn (fun s : Space 1 => ccK (s 0)) = {p : Space 2 | p 1 = ccK (p 0)} := by
    ext p
    simp only [graphOn, mem_ofPred_eq, init, lastCoord]
    rw [show (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 from Fin.ext rfl,
      show (Fin.last 1 : Fin 2) = 1 from Fin.ext rfl]
    exact eq_comm
  rw [hset]
  exact definable_ccK_graph (S := S)

/-- `s ↦ ccK (s 0)` is a definable map. -/
theorem dmapOn_ccK : DMapOn S univ (fun s : Space 1 => fun _ : Fin 1 => ccK (s 0)) :=
  dmapOn_of_graphOn (S := S) definable_graphOn_ccK

/-- `s ↦ A + ccSig (s 0) * (B - A)` is a definable map. -/
theorem dmapOn_ccSig_affine (A B : ℝ) :
    DMapOn S univ (fun s : Space 1 => fun _ : Fin 1 => A + ccSig (s 0) * (B - A)) := by
  classical
  set G : Set (Space 2) := {q : Space 2 | q 1 = A + ((q 0 + 1) * (1 / 2)) * (B - A)} with hG
  have hGd : S.Definable 2 G := definable_ccSig_affine (S := S) A B
  have hmem : ∀ (y : Space 1) (t : ℝ),
      snocPt y t ∈ G ↔ t = A + ((y 0 + 1) * (1 / 2)) * (B - A) := by
    intro y t
    have e0 : (snocPt y t : Space 2) 0 = y 0 := by
      rw [show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from Fin.ext rfl]
      exact snocPt_zero_one' y t
    have e1 : (snocPt y t : Space 2) 1 = t := by
      rw [show (1 : Fin 2) = Fin.last 1 from Fin.ext rfl]
      exact snocPt_last_one' y t
    simp only [hG, mem_ofPred_eq, e0, e1]
  have hsub := definable_substitution (S := S) (d := 1) (n := 1) (G := G) hGd
    (φ := fun s : Space 1 => fun _ : Fin 1 => ccK (s 0))
    (graphOf_of_dmapOn_univ (S := S) dmapOn_ccK)
  rw [DMapOn]
  convert hsub using 2
  ext p
  simp only [mem_univ, true_and]
  rw [hmem, snd_eq_last', fun_one_eq_iff, fst_eq_init']
  rw [ccSig]
  constructor <;> intro h <;> rw [h] <;> ring

/-- `ccKinv` is definable on the open interval `(-1,1)`. -/
theorem dmapOn_ccKinv :
    DMapOn S {v : Space 1 | -1 < v 0 ∧ v 0 < 1}
      (fun v : Space 1 => fun _ : Fin 1 => ccKinv (v 0)) := by
  rw [DMapOn]
  have hset : {q : Space (1 + 1) | fst (m := 1) (n := 1) q ∈ {v : Space 1 | -1 < v 0 ∧ v 0 < 1} ∧
      snd (m := 1) (n := 1) q = (fun v : Space 1 => fun _ : Fin 1 => ccKinv (v 0)) (fst (m := 1) (n := 1) q)}
      = {p : Space 2 | -1 < p 0 ∧ p 0 < 1 ∧ p 1 = ccKinv (p 0)} := by
    ext p
    simp only [mem_ofPred_eq]
    rw [fst_eq_init', snd_eq_last', fun_one_eq_iff]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  rw [hset]
  exact definable_ccKinv_graph (S := S)

/-- **The `ccOmega` map with constant endpoints is definable.** -/
theorem dmapOn_ccOmega_const {A B : ℝ} (hA : -1 ≤ A) (hB : B ≤ 1) (hAB : A < B) :
    DMapOn S univ (fun s : Space 1 => fun _ : Fin 1 => ccOmega A B (s 0)) := by
  have hinner : DMapOn S univ (fun s : Space 1 => fun _ : Fin 1 => A + ccSig (s 0) * (B - A)) :=
    dmapOn_ccSig_affine (S := S) A B
  have houter : DMapOn S {v : Space 1 | -1 < v 0 ∧ v 0 < 1}
      (fun v : Space 1 => fun _ : Fin 1 => ccKinv (v 0)) :=
    dmapOn_ccKinv (S := S)
  have hmap : ∀ s ∈ (univ : Set (Space 1)),
      (fun s : Space 1 => fun _ : Fin 1 => A + ccSig (s 0) * (B - A)) s
        ∈ {v : Space 1 | -1 < v 0 ∧ v 0 < 1} := by
    intro s _
    have h := ccOmega_inside (A := A) (B := B) (s := s 0) hA hB hAB
    simp only [mem_ofPred_eq]
    exact abs_lt.1 h
  have hcomp := definableMap_comp (S := S) (D := univ)
    (E := {v : Space 1 | -1 < v 0 ∧ v 0 < 1}) hinner houter hmap
  convert hcomp using 2
  ext s
  rw [ccOmega]


/-! ## 6. The `interval` constructor -/

/-- **The interval cell has a definable chart.** -/
theorem exists_definableCellChart_interval {a b : EReal} (hab : a < b) :
    ∃ c : CellChart 1 1 {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b},
      S.Definable (1 + 1) (graphOf c.φ) := by
  have hA : -1 ≤ ccEK a := (ccEK_mem a).1
  have hB : ccEK b ≤ 1 := (ccEK_mem b).2
  have hAB : ccEK a < ccEK b := ccEK_strictMono hab
  refine ⟨{ φ := fun s => fun _ => ccOmega (ccEK a) (ccEK b) (s 0)
            ψ := fun x => fun _ => ccHinv (ccEK a) (ccEK b) (x 0)
            contφ := by
              refine continuous_pi (fun _ => ?_)
              exact ccOmega_continuous continuous_const continuous_const
                (continuous_apply (0 : Fin 1)) (fun _ => hAB) (fun _ => hA) (fun _ => hB)
            contψ := by
              refine continuousOn_pi.2 (fun _ => ?_)
              refine ccHinv_continuousOn continuousOn_const continuousOn_const
                (continuous_apply (0 : Fin 1)).continuousOn (fun _ _ => hAB)
                (fun x hx => ?_) (fun x hx => ?_)
              · exact ccEK_lt_ccK_of_lt hx.1
              · exact ccK_lt_ccEK_of_lt hx.2
            mapsTo := by
              intro s _
              have hm := ccOmega_mem hA hB hAB (s := s 0)
              exact ⟨lt_of_ccEK_lt_ccK hm.1, lt_of_ccK_lt_ccEK hm.2⟩
            left := fun s => by
              funext i
              rw [Subsingleton.elim i 0]
              exact ccHinv_ccOmega hA hB hAB
            right := fun p hp => by
              funext i
              rw [Subsingleton.elim i 0]
              exact ccOmega_ccHinv hA hB hAB
                (ccEK_lt_ccK_of_lt hp.1) (ccK_lt_ccEK_of_lt hp.2) }, ?_⟩
  exact graphOf_of_dmapOn_univ (dmapOn_ccOmega_const (S := S) hA hB hAB)

/-! ## 7. The `graph` constructor -/

/-- `f ∘ φ` has definable graph, when `f`'s graph over `X` is definable and `φ` maps into `X`. -/
theorem definable_graphOn_comp_sub {d n : ℕ} {X : Set (Space n)} {φ : Space d → Space n}
    {f : Space n → ℝ} (hφ : DMapOn S univ φ) (hmap : ∀ u, φ u ∈ X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) :
    S.Definable (d + 1) (graphOn (fun u : Space d => f (φ u))) := by
  have hsub := definable_substitution (S := S) (d := d) (n := n) (G :=
    {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) hgr
    (φ := φ) (graphOf_of_dmapOn_univ hφ)
  convert hsub using 2
  ext p
  simp only [graphOn, mem_ofPred_eq, init_snocPt, lastCoord_snocPt, fst_eq_init']
  constructor
  · intro h
    exact ⟨hmap _, h.symm⟩
  · rintro ⟨-, h2⟩
    exact h2.symm

/-- **The graph cell has a definable chart**, given one for the base cell. -/
theorem exists_definableCellChart_graph {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (hf : ContinuousOn f X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
    (ih : ∃ c : CellChart n d X, S.Definable (d + n) (graphOf c.φ)) :
    ∃ c : CellChart (n + 1) d
      {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)},
      S.Definable (d + (n + 1)) (graphOf c.φ) := by
  obtain ⟨c', hc'⟩ := ih
  have hφ' : DMapOn S univ c'.φ := dmapOn_univ_of_graphOf hc'
  have hfφ : Continuous (fun u : Space d => f (c'.φ u)) :=
    ContinuousOn.comp_continuous hf c'.contφ (fun u => c'.mapsTo (mem_univ u))
  have hs_def : S.Definable (d + 1) (graphOn (fun u : Space d => f (c'.φ u))) :=
    definable_graphOn_comp_sub hφ' (fun u => c'.mapsTo (mem_univ u)) hgr
  have hdm : DMapOn S univ (fun u : Space d => snocPt (c'.φ u) (f (c'.φ u))) :=
    definable_snocPtPair (S := S) hφ' hs_def
  refine ⟨{ φ := fun u => snocPt (c'.φ u) (f (c'.φ u))
            ψ := fun p => c'.ψ (init p)
            contφ := Continuous.comp continuous_snocPt (c'.contφ.prodMk hfφ)
            contψ := ContinuousOn.comp c'.contψ continuous_init.continuousOn
              (fun p hp => hp.1)
            mapsTo := ?_
            left := ?_
            right := ?_ }, graphOf_of_dmapOn_univ hdm⟩
  · intro u _
    exact ⟨by simpa using c'.mapsTo (mem_univ u), by simp⟩
  · intro u
    show c'.ψ (init (snocPt (c'.φ u) (f (c'.φ u)))) = u
    rw [init_snocPt]
    exact c'.left u
  · intro p hp
    show snocPt (c'.φ (c'.ψ (init p))) (f (c'.φ (c'.ψ (init p)))) = p
    rw [c'.right (init p) hp.1, ← hp.2]
    exact snocPt_init_lastCoord p

end
end CountingOMinimal
#print axioms CountingOMinimal.definable_graphOn_ccK
#print axioms CountingOMinimal.dmapOn_ccSig_affine
#print axioms CountingOMinimal.dmapOn_ccKinv
#print axioms CountingOMinimal.dmapOn_ccOmega_const

/-! ## 8. The assembly: `IsCell.exists_definableCellChart` from the `ivl` constructor -/

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-- **The definable cell chart**, with the `ivl` constructor taken as a hypothesis.

`point`, `interval` and `graph` are proved in this file (`exists_definableCellChart_point`,
`exists_definableCellChart_interval`, `exists_definableCellChart_graph`); the `ivl` step is the
one that needs the compressed (height-changing) chart, since the height-keeping one violates
`CellChart.mapsTo`. -/
theorem IsCell.exists_definableCellChart_of_ivl
    (hivl : ∀ {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal},
      (hf : ContinuousOn f X) → (hg : ContinuousOn g X) →
      (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) = (lastCoord p : EReal)}) →
      (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        g (init p) = (lastCoord p : EReal)}) →
      (hfg : ∀ x ∈ X, f x < g x) →
      (∃ c : CellChart n d X, S.Definable (d + n) (graphOf c.φ)) →
      ∃ c : CellChart (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
        S.Definable ((d + 1) + (n + 1)) (graphOf c.φ)) :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      ∃ c : CellChart n d C, S.Definable (d + n) (graphOf c.φ) := by
  intro n d C hC
  induction hC with
  | point r => exact exists_definableCellChart_point (S := S) r
  | interval a b hab => exact exists_definableCellChart_interval (S := S) hab
  | graph hX hf hd ih => exact exists_definableCellChart_graph (S := S) hf hd ih
  | ivl hX hf hg hfd hgd hfg ih => exact hivl hf hg hfd hgd hfg ih

end
end CountingOMinimal

#print axioms CountingOMinimal.exists_definableCellChart_point
#print axioms CountingOMinimal.exists_definableCellChart_interval
#print axioms CountingOMinimal.exists_definableCellChart_graph
#print axioms CountingOMinimal.IsCell.exists_definableCellChart_of_ivl

/-! ## 9. The obstruction to the height-keeping chart

The `ivl` cell of index one in `Space 1`, i.e. `(0,1)`, with the height-keeping chart of the base
point cell: that chart is the identity of `Space 1`, and it does not map into `(0,1)`.  Hence the
height-keeping chart cannot be a `CellChart` for the `interval`/`ivl` constructors, whose
`mapsTo` field forces `φ '' univ ⊆ C`. -/

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-- The height-keeping chart of `(0,1)` (the identity of `Space 1`) fails `MapsTo univ (0,1)`. -/
theorem heightKeeping_mapsTo_false :
    ¬ MapsTo (fun u : Space 1 => u) univ
      {x : Space 1 | (0 : EReal) < (x 0 : EReal) ∧ (x 0 : EReal) < 1} := by
  intro h
  have h2 : (0 : EReal) < ((fun _ : Fin 1 => (2 : ℝ)) : Space 1) 0 ∧
      (((fun _ : Fin 1 => (2 : ℝ)) : Space 1) 0 : EReal) < 1 :=
    h (mem_univ (fun _ : Fin 1 => (2 : ℝ)))
  have h3 : ((2 : ℝ) : EReal) < ((1 : ℝ) : EReal) := h2.2
  rw [EReal.coe_lt_coe_iff] at h3
  linarith

end
end CountingOMinimal

#print axioms CountingOMinimal.heightKeeping_mapsTo_false

/-! ## 10. Towards the `ivl` constructor: precomposition with `init`, and the EReal composition -/

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-- The index map of `(x, t) ↦ (x, dummy, t)`. -/
theorem coordMap_dropIdx_one {d : ℕ} (p : Space ((d + 1) + 1)) :
    coordMap (dropIdx d 1) p = pair (init (init p)) (fun _ : Fin 1 => lastCoord p) := by
  rw [coordMap_dropIdx, snd_eq_last', fst_eq_init', fst_eq_init']

/-- Precomposition with `init` preserves definability of a real-valued `graphOn`. -/
theorem definable_graphOn_init {d : ℕ} {F : Space d → ℝ}
    (hF : S.Definable (d + 1) (graphOn F)) :
    S.Definable ((d + 1) + 1) (graphOn (fun u : Space (d + 1) => F (init u))) := by
  have hpre := definable_coordMap_preimage S (N := d + 1) (N' := (d + 1) + 1)
    (dropIdx d 1) (A := graphOn F) hF
  convert hpre using 2
  ext p
  rw [mem_ofPred_eq, coordMap_dropIdx_one]
  simp only [graphOn, mem_ofPred_eq, init_pair_one_cell, lastCoord_pair_one_cell]

/-- Precomposition with `init` preserves `DMapOn` for `Space 1`-valued maps. -/
theorem dmapOn_init_comp {d : ℕ} {F : Space d → ℝ}
    (h : DMapOn S univ (fun x : Space d => fun _ : Fin 1 => F x)) :
    DMapOn S univ (fun u : Space (d + 1) => fun _ : Fin 1 => F (init u)) :=
  dmapOn_of_graphOn (S := S) (definable_graphOn_init (S := S) (graphOn_of_dmapOn (S := S) h))

/-- The `graphOn` of `ccEK ∘ f ∘ φ`, i.e. the EReal composition with the compression. -/
theorem definable_erealGraph_comp {n d : ℕ} {X : Set (Space n)} {f : Space n → EReal}
    {φ : Space d → Space n} (hφ : DMapOn S univ φ) (hmap : ∀ u, φ u ∈ X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)}) :
    S.Definable (d + 1) {p : Space (d + 1) | (lastCoord p : EReal) = f (φ (init p))} := by
  have hsub := definable_substitution (S := S) (d := d) (n := n)
    (G := {p : Space (n + 1) | init p ∈ X ∧ f (init p) = (lastCoord p : EReal)}) hgr
    (φ := φ) (graphOf_of_dmapOn_univ hφ)
  convert hsub using 2
  ext p
  simp only [mem_ofPred_eq, init_snocPt, lastCoord_snocPt, fst_eq_init']
  show ((lastCoord p : EReal) = f (φ (init p))) ↔
    (φ (init p) ∈ X ∧ f (φ (init p)) = (lastCoord p : EReal))
  exact ⟨fun h => ⟨hmap _, h.symm⟩, fun h => h.2.symm⟩

/-- `lastCoord = r` is definable. -/
theorem definable_lastCoord_eq' (n : ℕ) (r : ℝ) :
    S.Definable (n + 1) {p : Space (n + 1) | lastCoord p = r} := by
  have h := definable_coordMap_preimage S (N := 1) (N' := n + 1)
    (fun _ : Fin 1 => Fin.last n) (S.definable_point r)
  convert h using 2
  ext p
  simp [coordMap, lastCoord]

end
end CountingOMinimal

#print axioms CountingOMinimal.coordMap_dropIdx_one
#print axioms CountingOMinimal.definable_graphOn_init
#print axioms CountingOMinimal.dmapOn_init_comp
#print axioms CountingOMinimal.definable_erealGraph_comp
#print axioms CountingOMinimal.definable_lastCoord_eq'

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-- **`ccEK ∘ f ∘ φ` is a definable real-valued map.** -/
theorem definable_graphOn_ccEK_comp {n d : ℕ} {X : Set (Space n)} {f : Space n → EReal}
    {φ : Space d → Space n} (hφ : DMapOn S univ φ) (hmap : ∀ u, φ u ∈ X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hne_top : ∀ u, f (φ u) ≠ ⊤) (hne_bot : ∀ u, f (φ u) ≠ ⊥) :
    S.Definable (d + 1) (graphOn (fun u : Space d => ccEK (f (φ u)))) := by
  classical
  set FX : Space d → EReal := fun u => f (φ u) with hFX
  have hFXgr : S.Definable (d + 1) {p : Space (d + 1) | init p ∈ (univ : Set (Space d)) ∧
      (lastCoord p : EReal) = FX (init p)} := by
    have h := definable_erealGraph_comp (S := S) hφ hmap hgr
    convert h using 2
    ext p
    simp [hFX]
  have hbot : S.Definable d {x : Space d | FX x = ⊥} := by
    have h := definable_ereal_bot (S := S) (X := univ) (f := FX) (definable_univ S d) hFXgr
      (fun x _ => hne_top x)
    convert h using 2
    ext x; simp
  have htop : S.Definable d {x : Space d | FX x = ⊤} := by
    have h := definable_ereal_top (S := S) (X := univ) (g := FX) (definable_univ S d) hFXgr
      (fun x _ => hne_bot x)
    convert h using 2
    ext x; simp
  have hreal : S.Definable (d + 1) {p : Space (d + 1) | lastCoord p = (FX (init p)).toReal} := by
    have h := param_definable_ereal_toReal_bot (S := S) (X := univ) (f := FX)
      (definable_univ S d) hFXgr (fun x _ => hne_bot x)
    convert h using 2
    ext p; simp
  have hrealL : S.Definable d {x : Space d | FX x ≠ ⊥ ∧ FX x ≠ ⊤} := by
    have h := S.definable_compl d (S.definable_union d hbot htop)
    convert h using 2
    ext x; simp [not_or]
  have htoReal_graph : S.Definable (d + 1) (graphOn (fun x : Space d => (FX x).toReal)) := by
    convert hreal using 2
    ext p
    simp only [mem_ofPred_eq, graphOn]
    exact eq_comm
  have htoReal : DMapOn S univ (fun x : Space d => fun _ : Fin 1 => (FX x).toReal) :=
    dmapOn_of_graphOn (S := S) htoReal_graph
  have hκcomp : DMapOn S univ (fun x : Space d => fun _ : Fin 1 => ccK ((FX x).toReal)) :=
    definableMap_comp (S := S) (D := univ) (E := univ) htoReal (dmapOn_ccK (S := S))
      (fun x _ => mem_univ x)
  have hκgraph : S.Definable (d + 1) (graphOn (fun x : Space d => ccK ((FX x).toReal))) :=
    graphOn_of_dmapOn (S := S) hκcomp
  set S1 : Set (Space (d + 1)) :=
    {p : Space (d + 1) | init p ∈ {x : Space d | FX x = ⊥} ∧ lastCoord p = -1} with hS1
  set S2 : Set (Space (d + 1)) :=
    {p : Space (d + 1) | init p ∈ {x : Space d | FX x = ⊤} ∧ lastCoord p = 1} with hS2
  set S3 : Set (Space (d + 1)) :=
    {p : Space (d + 1) | init p ∈ {x : Space d | FX x ≠ ⊥ ∧ FX x ≠ ⊤} ∧
      lastCoord p = ccK ((FX (init p)).toReal)} with hS3
  have h1 : S.Definable (d + 1) S1 :=
    lemma_3_1_i_proof S (definable_cylFst S 1 (N := d) hbot)
      (definable_lastCoord_eq' (S := S) d (-1))
  have h2 : S.Definable (d + 1) S2 :=
    lemma_3_1_i_proof S (definable_cylFst S 1 (N := d) htop)
      (definable_lastCoord_eq' (S := S) d 1)
  have h3 : S.Definable (d + 1) S3 := by
    have h := lemma_3_1_i_proof S (definable_cylFst S 1 (N := d) hrealL) hκgraph
    convert h using 2
    ext p
    simp only [hS3, mem_inter_iff, mem_ofPred_eq, graphOn, fst_eq_init']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  have hset : graphOn (fun u : Space d => ccEK (FX u)) = S1 ∪ S2 ∪ S3 := by
    ext p
    simp only [hS1, hS2, hS3, mem_union, mem_inter_iff, mem_ofPred_eq, graphOn, fst_eq_init']
    constructor
    · intro hp
      set r := FX (init p) with hrdef
      have hp' : ccEK r = lastCoord p := hp
      by_cases hb : r = ⊥
      · refine Or.inl (Or.inl ⟨?_, ?_⟩)
        · show FX (init p) = ⊥
          rw [← hrdef]; exact hb
        · show lastCoord p = -1
          rw [← hp', hb]; exact ccEK_bot
      · by_cases ht : r = ⊤
        · refine Or.inl (Or.inr ⟨?_, ?_⟩)
          · show FX (init p) = ⊤
            rw [← hrdef]; exact ht
          · show lastCoord p = 1
            rw [← hp', ht]; exact ccEK_top
        · have hcc : ccEK r = ccK r.toReal := by
            rw [ccEK, if_neg hb, if_neg ht]
          refine Or.inr ⟨?_, ?_⟩
          · show FX (init p) ≠ ⊥ ∧ FX (init p) ≠ ⊤
            rw [← hrdef]; exact ⟨hb, ht⟩
          · show lastCoord p = ccK ((FX (init p)).toReal)
            rw [← hrdef, ← hp', hcc]
    · rintro ((⟨hb, hlast⟩ | ⟨ht, hlast⟩) | ⟨hne, hlast⟩)
      · rw [hb, hlast]; exact ccEK_bot
      · rw [ht, hlast]; exact ccEK_top
      · obtain ⟨hneb, hnet⟩ := hne
        have hcc : ccEK (FX (init p)) = ccK ((FX (init p)).toReal) := by
          rw [ccEK, if_neg hneb, if_neg hnet]
        rw [hcc]
        exact hlast.symm
  rw [hset]
  exact S.definable_union (d + 1) (S.definable_union (d + 1) h1 h2) h3

end
end CountingOMinimal

#print axioms CountingOMinimal.definable_graphOn_ccEK_comp

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-- `{(A,B,s,t) : t = ccOmega A B s, -1 ≤ A < B ≤ 1}` is definable (the variable-endpoint
`ccOmega` graph, which the `ivl` constructor's compressed chart consumes). -/
theorem definable_ccOmega4 :
    S.Definable 4 {p : Space 4 | -1 ≤ p 0 ∧ p 1 ≤ 1 ∧ p 0 < p 1 ∧
      p 3 = ccOmega (p 0) (p 1) (p 2)} := by
  classical
  -- index maps picking the two κ-graph coordinates out of `Space 6`
  set eU : Fin 2 → Fin 6 := fun i => if i = 0 then ⟨2, by omega⟩ else ⟨4, by omega⟩ with heU
  set eW : Fin 2 → Fin 6 := fun i => if i = 0 then ⟨3, by omega⟩ else ⟨5, by omega⟩ with heW
  -- the coordinates of `snocPt (snocPt p u) w`
  have hc : ∀ (p : Space 4) (u w : ℝ) (j : Fin 4),
      snocPt (snocPt p u) w (Fin.castAdd 1 (Fin.castAdd 1 j)) = p j := by
    intro p u w j
    rw [snocPt_apply_castAdd, snocPt_apply_castAdd]
  set H : Set (Space 6) :=
    {q : Space 6 | -1 ≤ q 0} ∩ {q : Space 6 | q 1 ≤ 1} ∩ {q : Space 6 | q 0 < q 1} ∩
      {q : Space 6 | q 4 = ccK (q 2)} ∩ {q : Space 6 | q 5 = ccK (q 3)} ∩
      {q : Space 6 | q 5 = q 0 + ((q 4 + 1) * (1 / 2)) * (q 1 - q 0)} with hHdef
  have hdom1 : S.Definable 6 {q : Space 6 | -1 ≤ q 0} := by
    have h : S.Definable 6 {q : Space 6 | q 0 < -1} := by
      have h := param_definable_poly_lt (S := S) (n := 6) (MvPolynomial.X 0 + MvPolynomial.C 1)
      convert h using 2
      ext q
      simp only [mem_ofPred_eq, MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
      constructor <;> intro h <;> linarith
    have hc := S.definable_compl 6 h
    convert hc using 2
    ext q; simp
  have hdom2 : S.Definable 6 {q : Space 6 | q 1 ≤ 1} := by
    have h : S.Definable 6 {q : Space 6 | 1 < q 1} := by
      have h := param_definable_poly_lt (S := S) (n := 6) (MvPolynomial.C 1 - MvPolynomial.X 1)
      convert h using 2
      ext q
      simp only [mem_ofPred_eq, MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      constructor <;> intro h <;> linarith
    have hc := S.definable_compl 6 h
    convert hc using 2
    ext q; simp
  have hdom3 : S.Definable 6 {q : Space 6 | q 0 < q 1} := by
    have h := param_definable_poly_lt (S := S) (n := 6) (MvPolynomial.X 0 - MvPolynomial.X 1)
    convert h using 2
    ext q
    simp only [mem_ofPred_eq, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    constructor <;> intro h <;> linarith
  have hU : S.Definable 6 {q : Space 6 | q 4 = ccK (q 2)} := by
    have h := definable_coordMap_preimage S (N := 2) (N' := 6) eU
      (A := {p : Space 2 | p 1 = ccK (p 0)}) definable_ccK_graph
    convert h using 2
    ext q
    simp only [mem_ofPred_eq, coordMap_apply, heU]
    constructor
    · intro hq; simpa using hq
    · intro hq; simpa using hq
  have hW : S.Definable 6 {q : Space 6 | q 5 = ccK (q 3)} := by
    have h := definable_coordMap_preimage S (N := 2) (N' := 6) eW
      (A := {p : Space 2 | p 1 = ccK (p 0)}) definable_ccK_graph
    convert h using 2
    ext q
    simp only [mem_ofPred_eq, coordMap_apply, heW]
    constructor
    · intro hq; simpa using hq
    · intro hq; simpa using hq
  have hP : S.Definable 6 {q : Space 6 | q 5 = q 0 + ((q 4 + 1) * (1 / 2)) * (q 1 - q 0)} := by
    have h := param_definable_poly_eq (S := S) (n := 6)
      (MvPolynomial.X 5 - (MvPolynomial.X 0 + (MvPolynomial.X 4 + MvPolynomial.C 1) *
        MvPolynomial.C (1 / 2) * (MvPolynomial.X 1 - MvPolynomial.X 0)))
    convert h using 2
    ext q
    simp only [mem_ofPred_eq, MvPolynomial.eval_sub, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
  have hH : S.Definable 6 H := by
    rw [hHdef]
    exact lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S
      (lemma_3_1_i_proof S (lemma_3_1_i_proof S hdom1 hdom2) hdom3) hU) hW) hP
  have hmem : ∀ (p : Space 4) (u w : ℝ),
      snocPt (snocPt p u) w ∈ H ↔
        (-1 ≤ p 0 ∧ p 1 ≤ 1 ∧ p 0 < p 1) ∧ u = ccK (p 2) ∧ w = ccK (p 3) ∧
          w = p 0 + ((u + 1) * (1 / 2)) * (p 1 - p 0) := by
    intro p u w
    rw [hHdef]
    simp only [mem_inter_iff, mem_ofPred_eq, snocPt_apply_last, hc p u w]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      exact ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
      exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have hp1 : S.Definable 5 {x : Space 5 | ∃ t : ℝ, snocPt x t ∈ H} := S.definable_proj 5 hH
  have hp2 : S.Definable 4
      {p : Space 4 | ∃ t : ℝ, snocPt p t ∈ {x : Space 5 | ∃ t : ℝ, snocPt x t ∈ H}} :=
    S.definable_proj 4 hp1
  have hgoal : {p : Space 4 | -1 ≤ p 0 ∧ p 1 ≤ 1 ∧ p 0 < p 1 ∧
      p 3 = ccOmega (p 0) (p 1) (p 2)}
      = {p : Space 4 | ∃ t : ℝ, snocPt p t ∈ {x : Space 5 | ∃ t : ℝ, snocPt x t ∈ H}} := by
    ext p
    constructor
    · intro h
      have h1 : -1 ≤ p 0 := h.1
      have h2 : p 1 ≤ 1 := h.2.1
      have h3 : p 0 < p 1 := h.2.2.1
      have heq : p 3 = ccOmega (p 0) (p 1) (p 2) := h.2.2.2
      refine ⟨ccK (p 2), ccK (p 3), (hmem p (ccK (p 2)) (ccK (p 3))).mpr ?_⟩
      refine And.intro (And.intro h1 (And.intro h2 h3)) (And.intro rfl (And.intro rfl ?_))
      have hκ0 : ccK (p 3) = p 0 + ((ccK (p 2) + 1) * (1 / 2)) * (p 1 - p 0) := by
        calc ccK (p 3) = ccK (ccOmega (p 0) (p 1) (p 2)) := by rw [heq]
          _ = p 0 + ((ccK (p 2) + 1) * (1 / 2)) * (p 1 - p 0) := by
            rw [ccK_ccOmega h1 h2 h3, ccSig]; ring
      exact hκ0
    · rintro ⟨u, w, hw⟩
      have h1 : -1 ≤ p 0 := ((hmem p u w).mp hw).1.1
      have h2 : p 1 ≤ 1 := ((hmem p u w).mp hw).1.2.1
      have h3 : p 0 < p 1 := ((hmem p u w).mp hw).1.2.2
      have hu : u = ccK (p 2) := ((hmem p u w).mp hw).2.1
      have hw' : w = ccK (p 3) := ((hmem p u w).mp hw).2.2.1
      have heq : w = p 0 + ((u + 1) * (1 / 2)) * (p 1 - p 0) := ((hmem p u w).mp hw).2.2.2
      refine And.intro h1 (And.intro h2 (And.intro h3 ?_))
      have hκ : ccK (p 3) = p 0 + ccSig (p 2) * (p 1 - p 0) := by
        have hκ0 : ccK (p 3) = p 0 + ((ccK (p 2) + 1) * (1 / 2)) * (p 1 - p 0) := by
          calc ccK (p 3) = w := by rw [hw']
            _ = p 0 + ((u + 1) * (1 / 2)) * (p 1 - p 0) := heq
            _ = p 0 + ((ccK (p 2) + 1) * (1 / 2)) * (p 1 - p 0) := by rw [hu]
        rw [hκ0, ccSig]
        ring
      show p 3 = ccKinv (p 0 + ccSig (p 2) * (p 1 - p 0))
      rw [← ccKinv_ccK (p 3), hκ]
  rw [hgoal]
  exact hp2

end
end CountingOMinimal

#print axioms CountingOMinimal.definable_ccOmega4

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 11. Precomposition with `init`, any target dimension -/

/-- Precomposition with `init` preserves `DMapOn`, any target dimension. -/
theorem dmapOn_init_comp_gen {d n : ℕ} {Φ : Space d → Space n} (h : DMapOn S univ Φ) :
    DMapOn S univ (fun u : Space (d + 1) => Φ (init u)) := by
  rw [DMapOn] at h ⊢
  have hpre := definable_coordMap_preimage S (dropIdx d n) h
  have hset : {q : Space ((d + 1) + n) |
      coordMap (dropIdx d n) q ∈ {p : Space (d + n) | fst p ∈ univ ∧ snd p = Φ (fst p)}}
      = {q : Space ((d + 1) + n) | fst q ∈ (univ : Set (Space (d + 1))) ∧
        snd q = Φ (init (fst q))} := by
    ext q
    simp only [mem_ofPred_eq, coordMap_dropIdx, fst_pair, snd_pair, fst_eq_init',
      mem_univ, true_and]
  rw [hset] at hpre
  exact hpre

/-- **`ccEK ∘ f ∘ φ` is a definable real-valued map**, when `f` never takes `⊤`. -/
theorem definable_graphOn_ccEK_comp_of_ne_top {n d : ℕ} {X : Set (Space n)} {f : Space n → EReal}
    {φ : Space d → Space n} (hφ : DMapOn S univ φ) (hmap : ∀ u, φ u ∈ X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hne_top : ∀ u, f (φ u) ≠ ⊤) :
    S.Definable (d + 1) (graphOn (fun u : Space d => ccEK (f (φ u)))) := by
  classical
  set FX : Space d → EReal := fun u => f (φ u) with hFX
  have hFXne : ∀ x : Space d, FX x ≠ ⊤ := fun x h => hne_top x h
  have hFXgr : S.Definable (d + 1) {p : Space (d + 1) | init p ∈ (univ : Set (Space d)) ∧
      (lastCoord p : EReal) = FX (init p)} := by
    have h := definable_erealGraph_comp (S := S) hφ hmap hgr
    convert h using 2
    ext p
    simp [hFX]
  have hbot : S.Definable d {x : Space d | FX x = ⊥} := by
    have h := definable_ereal_bot (S := S) (X := univ) (f := FX) (definable_univ S d) hFXgr
      (fun x _ => hne_top x)
    convert h using 2
    ext x; simp
  have htop : S.Definable d {x : Space d | FX x = ⊤} := by
    have hempty : {x : Space d | FX x = ⊤} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact hne_top x
    rw [hempty]
    exact S.definable_empty d
  have hreal : S.Definable (d + 1) {p : Space (d + 1) | lastCoord p = (FX (init p)).toReal} := by
    have h := param_definable_ereal_toReal_top (S := S) (X := univ) (f := FX)
      (definable_univ S d) hFXgr (fun x _ => hne_top x)
    convert h using 2
    ext p; simp
  have hrealL : S.Definable d {x : Space d | FX x ≠ ⊥ ∧ FX x ≠ ⊤} := by
    have h := S.definable_compl d (S.definable_union d hbot htop)
    convert h using 2
    ext x; simp [not_or]
  have htoReal_graph : S.Definable (d + 1) (graphOn (fun x : Space d => (FX x).toReal)) := by
    convert hreal using 2
    ext p
    simp only [mem_ofPred_eq, graphOn]
    exact eq_comm
  have htoReal : DMapOn S univ (fun x : Space d => fun _ : Fin 1 => (FX x).toReal) :=
    dmapOn_of_graphOn (S := S) htoReal_graph
  have hκcomp : DMapOn S univ (fun x : Space d => fun _ : Fin 1 => ccK ((FX x).toReal)) :=
    definableMap_comp (S := S) (D := univ) (E := univ) htoReal (dmapOn_ccK (S := S))
      (fun x _ => mem_univ x)
  have hκgraph : S.Definable (d + 1) (graphOn (fun x : Space d => ccK ((FX x).toReal))) :=
    graphOn_of_dmapOn (S := S) hκcomp
  set S1 : Set (Space (d + 1)) :=
    {p : Space (d + 1) | init p ∈ {x : Space d | FX x = ⊥} ∧ lastCoord p = -1} with hS1
  set S2 : Set (Space (d + 1)) :=
    {p : Space (d + 1) | init p ∈ {x : Space d | FX x = ⊤} ∧ lastCoord p = 1} with hS2
  set S3 : Set (Space (d + 1)) :=
    {p : Space (d + 1) | init p ∈ {x : Space d | FX x ≠ ⊥ ∧ FX x ≠ ⊤} ∧
      lastCoord p = ccK ((FX (init p)).toReal)} with hS3
  have h1 : S.Definable (d + 1) S1 :=
    lemma_3_1_i_proof S (definable_cylFst S 1 (N := d) hbot)
      (definable_lastCoord_eq' (S := S) d (-1))
  have h2 : S.Definable (d + 1) S2 :=
    lemma_3_1_i_proof S (definable_cylFst S 1 (N := d) htop)
      (definable_lastCoord_eq' (S := S) d 1)
  have h3 : S.Definable (d + 1) S3 := by
    have h := lemma_3_1_i_proof S (definable_cylFst S 1 (N := d) hrealL) hκgraph
    convert h using 2
    ext p
    simp only [hS3, mem_inter_iff, mem_ofPred_eq, graphOn, fst_eq_init']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  have hset : graphOn (fun u : Space d => ccEK (FX u)) = S1 ∪ S2 ∪ S3 := by
    ext p
    simp only [hS1, hS2, hS3, mem_union, mem_inter_iff, mem_ofPred_eq, graphOn, fst_eq_init']
    constructor
    · intro hp
      set r := FX (init p) with hrdef
      have hp' : ccEK r = lastCoord p := hp
      by_cases hb : r = ⊥
      · refine Or.inl (Or.inl ⟨?_, ?_⟩)
        · show FX (init p) = ⊥
          rw [← hrdef]; exact hb
        · show lastCoord p = -1
          rw [← hp', hb]; exact ccEK_bot
      · by_cases ht : r = ⊤
        · exact absurd ht (hFXne (init p))
        · have hcc : ccEK r = ccK r.toReal := by
            rw [ccEK, if_neg hb, if_neg ht]
          refine Or.inr ⟨?_, ?_⟩
          · show FX (init p) ≠ ⊥ ∧ FX (init p) ≠ ⊤
            rw [← hrdef]; exact ⟨hb, ht⟩
          · show lastCoord p = ccK ((FX (init p)).toReal)
            rw [← hrdef, ← hp', hcc]
    · rintro ((⟨hb, hlast⟩ | ⟨ht, hlast⟩) | ⟨hne, hlast⟩)
      · rw [hb, hlast]; exact ccEK_bot
      · exact absurd ht (hFXne (init p))
      · obtain ⟨hneb, hnet⟩ := hne
        have hcc : ccEK (FX (init p)) = ccK ((FX (init p)).toReal) := by
          rw [ccEK, if_neg hneb, if_neg hnet]
        rw [hcc]
        exact hlast.symm
  rw [hset]
  exact S.definable_union (d + 1) (S.definable_union (d + 1) h1 h2) h3

/-- **`ccEK ∘ f ∘ φ` is a definable real-valued map**, when `f` never takes `⊥`. -/
theorem definable_graphOn_ccEK_comp_of_ne_bot {n d : ℕ} {X : Set (Space n)} {f : Space n → EReal}
    {φ : Space d → Space n} (hφ : DMapOn S univ φ) (hmap : ∀ u, φ u ∈ X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hne_bot : ∀ u, f (φ u) ≠ ⊥) :
    S.Definable (d + 1) (graphOn (fun u : Space d => ccEK (f (φ u)))) := by
  classical
  set FX : Space d → EReal := fun u => f (φ u) with hFX
  have hFXne : ∀ x : Space d, FX x ≠ ⊥ := fun x h => hne_bot x h
  have hFXgr : S.Definable (d + 1) {p : Space (d + 1) | init p ∈ (univ : Set (Space d)) ∧
      (lastCoord p : EReal) = FX (init p)} := by
    have h := definable_erealGraph_comp (S := S) hφ hmap hgr
    convert h using 2
    ext p
    simp [hFX]
  have htop : S.Definable d {x : Space d | FX x = ⊤} := by
    have h := definable_ereal_top (S := S) (X := univ) (g := FX) (definable_univ S d) hFXgr
      (fun x _ => hne_bot x)
    convert h using 2
    ext x; simp
  have hbot : S.Definable d {x : Space d | FX x = ⊥} := by
    have hempty : {x : Space d | FX x = ⊥} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact hne_bot x
    rw [hempty]
    exact S.definable_empty d
  have hreal : S.Definable (d + 1) {p : Space (d + 1) | lastCoord p = (FX (init p)).toReal} := by
    have h := param_definable_ereal_toReal_bot (S := S) (X := univ) (f := FX)
      (definable_univ S d) hFXgr (fun x _ => hne_bot x)
    convert h using 2
    ext p; simp
  have hrealL : S.Definable d {x : Space d | FX x ≠ ⊥ ∧ FX x ≠ ⊤} := by
    have h := S.definable_compl d (S.definable_union d hbot htop)
    convert h using 2
    ext x; simp [not_or]
  have htoReal_graph : S.Definable (d + 1) (graphOn (fun x : Space d => (FX x).toReal)) := by
    convert hreal using 2
    ext p
    simp only [mem_ofPred_eq, graphOn]
    exact eq_comm
  have htoReal : DMapOn S univ (fun x : Space d => fun _ : Fin 1 => (FX x).toReal) :=
    dmapOn_of_graphOn (S := S) htoReal_graph
  have hκcomp : DMapOn S univ (fun x : Space d => fun _ : Fin 1 => ccK ((FX x).toReal)) :=
    definableMap_comp (S := S) (D := univ) (E := univ) htoReal (dmapOn_ccK (S := S))
      (fun x _ => mem_univ x)
  have hκgraph : S.Definable (d + 1) (graphOn (fun x : Space d => ccK ((FX x).toReal))) :=
    graphOn_of_dmapOn (S := S) hκcomp
  set S1 : Set (Space (d + 1)) :=
    {p : Space (d + 1) | init p ∈ {x : Space d | FX x = ⊥} ∧ lastCoord p = -1} with hS1
  set S2 : Set (Space (d + 1)) :=
    {p : Space (d + 1) | init p ∈ {x : Space d | FX x = ⊤} ∧ lastCoord p = 1} with hS2
  set S3 : Set (Space (d + 1)) :=
    {p : Space (d + 1) | init p ∈ {x : Space d | FX x ≠ ⊥ ∧ FX x ≠ ⊤} ∧
      lastCoord p = ccK ((FX (init p)).toReal)} with hS3
  have h1 : S.Definable (d + 1) S1 :=
    lemma_3_1_i_proof S (definable_cylFst S 1 (N := d) hbot)
      (definable_lastCoord_eq' (S := S) d (-1))
  have h2 : S.Definable (d + 1) S2 :=
    lemma_3_1_i_proof S (definable_cylFst S 1 (N := d) htop)
      (definable_lastCoord_eq' (S := S) d 1)
  have h3 : S.Definable (d + 1) S3 := by
    have h := lemma_3_1_i_proof S (definable_cylFst S 1 (N := d) hrealL) hκgraph
    convert h using 2
    ext p
    simp only [hS3, mem_inter_iff, mem_ofPred_eq, graphOn, fst_eq_init']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  have hset : graphOn (fun u : Space d => ccEK (FX u)) = S1 ∪ S2 ∪ S3 := by
    ext p
    simp only [hS1, hS2, hS3, mem_union, mem_inter_iff, mem_ofPred_eq, graphOn, fst_eq_init']
    constructor
    · intro hp
      set r := FX (init p) with hrdef
      have hp' : ccEK r = lastCoord p := hp
      by_cases hb : r = ⊥
      · exact absurd hb (hFXne (init p))
      · by_cases ht : r = ⊤
        · refine Or.inl (Or.inr ⟨?_, ?_⟩)
          · show FX (init p) = ⊤
            rw [← hrdef]; exact ht
          · show lastCoord p = 1
            rw [← hp', ht]; exact ccEK_top
        · have hcc : ccEK r = ccK r.toReal := by
            rw [ccEK, if_neg hb, if_neg ht]
          refine Or.inr ⟨?_, ?_⟩
          · show FX (init p) ≠ ⊥ ∧ FX (init p) ≠ ⊤
            rw [← hrdef]; exact ⟨hb, ht⟩
          · show lastCoord p = ccK ((FX (init p)).toReal)
            rw [← hrdef, ← hp', hcc]
    · rintro ((⟨hb, hlast⟩ | ⟨ht, hlast⟩) | ⟨hne, hlast⟩)
      · exact absurd hb (hFXne (init p))
      · rw [ht, hlast]; exact ccEK_top
      · obtain ⟨hneb, hnet⟩ := hne
        have hcc : ccEK (FX (init p)) = ccK ((FX (init p)).toReal) := by
          rw [ccEK, if_neg hneb, if_neg hnet]
        rw [hcc]
        exact hlast.symm
  rw [hset]
  exact S.definable_union (d + 1) (S.definable_union (d + 1) h1 h2) h3

/-! ## 12. The compressed `ivl` chart map is definable -/

/-- **The compressed `ivl` chart map is definable**: with `φ'` the (definable) chart of the base
cell, the chart of the strip is `u ↦ (φ' (init u), ccOmega (κ̂(f (φ' (init u)))) (κ̂(g (φ' (init u)))) (lastCoord u))`
— the height-changing variant forced by `CellChart.mapsTo`. -/
theorem dmapOn_ivl_chart {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    {φ' : Space d → Space n} (hφ' : DMapOn S univ φ') (hmapX : ∀ u, φ' u ∈ X)
    (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      g (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, f x < g x) :
    DMapOn S univ (fun u : Space (d + 1) => snocPt (φ' (init u))
      (ccOmega (ccEK (f (φ' (init u)))) (ccEK (g (φ' (init u)))) (lastCoord u))) := by
  classical
  have hne_top : ∀ u, f (φ' u) ≠ ⊤ := by
    intro u hcon
    have h2 := hfg _ (hmapX u)
    rw [hcon] at h2
    exact absurd h2 not_top_lt
  have hne_bot : ∀ u, g (φ' u) ≠ ⊥ := by
    intro u hcon
    have h2 := hfg _ (hmapX u)
    rw [hcon] at h2
    exact absurd h2 not_lt_bot
  have hA : DMapOn S univ (fun x : Space d => fun _ : Fin 1 => ccEK (f (φ' x))) :=
    dmapOn_of_graphOn (S := S)
      (definable_graphOn_ccEK_comp_of_ne_top (S := S) hφ' hmapX hfd hne_top)
  have hB : DMapOn S univ (fun x : Space d => fun _ : Fin 1 => ccEK (g (φ' x))) :=
    dmapOn_of_graphOn (S := S)
      (definable_graphOn_ccEK_comp_of_ne_bot (S := S) hφ' hmapX hgd hne_bot)
  have hA' : DMapOn S univ
      (fun u : Space (d + 1) => fun _ : Fin 1 => ccEK (f (φ' (init u)))) :=
    dmapOn_init_comp (S := S) hA
  have hB' : S.Definable ((d + 1) + 1)
      (graphOn (fun u : Space (d + 1) => ccEK (g (φ' (init u))))) :=
    definable_graphOn_init (S := S) (graphOn_of_dmapOn (S := S) hB)
  have hAB : DMapOn S univ (fun u : Space (d + 1) =>
      snocPt (fun _ : Fin 1 => ccEK (f (φ' (init u)))) (ccEK (g (φ' (init u))))) :=
    definable_snocPtPair (S := S) hA' hB'
  set φt : Space (d + 1) → Space 3 := fun u =>
    snocPt (snocPt (fun _ : Fin 1 => ccEK (f (φ' (init u))))
      (ccEK (g (φ' (init u))))) (lastCoord u) with hφt
  have htriple : DMapOn S univ φt :=
    definable_snocPtPair (S := S) hAB (definable_graphOn_lastCoord (S := S) d)
  have hheight : S.Definable ((d + 1) + 1)
      (graphOn (fun u : Space (d + 1) =>
        ccOmega (ccEK (f (φ' (init u)))) (ccEK (g (φ' (init u)))) (lastCoord u))) := by
    set G : Set (Space 4) := {q : Space 4 | -1 ≤ (init (init (init q))) 0 ∧
        lastCoord (init (init q)) ≤ 1 ∧
        (init (init (init q))) 0 < lastCoord (init (init q)) ∧
        lastCoord q = ccOmega ((init (init (init q))) 0) (lastCoord (init (init q)))
          (lastCoord (init q))} with hG
    have hGd : S.Definable 4 G := by
      rw [hG]
      convert definable_ccOmega4 (S := S) using 2
      ext q
      have e0 : (init (init (init q))) 0 = q 0 := rfl
      have e1 : lastCoord (init (init q)) = q 1 := rfl
      have e2 : lastCoord (init q) = q 2 := rfl
      have e3 : lastCoord q = q 3 := rfl
      simp only [mem_ofPred_eq, e0, e1, e2, e3]
    have hsub := definable_substitution (S := S) (d := d + 1) (n := 3) (G := G) hGd
      (φ := φt) (graphOf_of_dmapOn_univ htriple)
    have hset : {p : Space ((d + 1) + 1) | snocPt (φt (fst p)) (lastCoord p) ∈ G}
        = graphOn (fun u : Space (d + 1) =>
          ccOmega (ccEK (f (φ' (init u)))) (ccEK (g (φ' (init u)))) (lastCoord u)) := by
      ext p
      have h1 : -1 ≤ ccEK (f (φ' (init (init p)))) := (ccEK_mem _).1
      have h2 : ccEK (g (φ' (init (init p)))) ≤ 1 := (ccEK_mem _).2
      have h3 : ccEK (f (φ' (init (init p)))) < ccEK (g (φ' (init (init p)))) :=
        ccEK_strictMono (hfg _ (hmapX _))
      simp only [mem_ofPred_eq, hG, hφt, graphOn, init_snocPt, lastCoord_snocPt, fst_eq_init']
      exact ⟨fun h => h.2.2.2.symm, fun h => ⟨h1, h2, h3, h.symm⟩⟩
    rw [hset] at hsub
    exact hsub
  exact definable_snocPtPair (S := S) (dmapOn_init_comp_gen (S := S) hφ') hheight

end
end CountingOMinimal

#print axioms CountingOMinimal.dmapOn_init_comp_gen
#print axioms CountingOMinimal.definable_graphOn_ccEK_comp_of_ne_top
#print axioms CountingOMinimal.definable_graphOn_ccEK_comp_of_ne_bot
#print axioms CountingOMinimal.dmapOn_ivl_chart
/-! ## 13. The `ivl` constructor: the full chart -/

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-- **The `ivl` constructor has a definable chart.** -/
theorem exists_definableCellChart_ivl {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      g (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, f x < g x)
    (ih : ∃ c : CellChart n d X, S.Definable (d + n) (graphOf c.φ)) :
    ∃ c : CellChart (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
      S.Definable ((d + 1) + (n + 1)) (graphOf c.φ) := by
  classical
  obtain ⟨c', hc'⟩ := ih
  set A : Space d → ℝ := fun x => ccEK (f (c'.φ x)) with hAdef
  set B : Space d → ℝ := fun x => ccEK (g (c'.φ x)) with hBdef
  have hφ' : DMapOn S univ c'.φ := dmapOn_univ_of_graphOf hc'
  have hmapX : ∀ u, c'.φ u ∈ X := fun u => c'.mapsTo (mem_univ u)
  have hfφ : Continuous (fun u : Space d => f (c'.φ u)) :=
    ContinuousOn.comp_continuous hf c'.contφ (fun u => c'.mapsTo (mem_univ u))
  have hgφ : Continuous (fun u : Space d => g (c'.φ u)) :=
    ContinuousOn.comp_continuous hg c'.contφ (fun u => c'.mapsTo (mem_univ u))
  have hAcont : Continuous A := ccEK_continuous.comp hfφ
  have hBcont : Continuous B := ccEK_continuous.comp hgφ
  have hAB : ∀ u, A u < B u := fun u => ccEK_strictMono (hfg _ (hmapX u))
  have hAm : ∀ u, -1 ≤ A u := fun u => (ccEK_mem _).1
  have hBm : ∀ u, B u ≤ 1 := fun u => (ccEK_mem _).2
  have hAcont' : Continuous (fun u : Space (d + 1) => A (init u)) := hAcont.comp continuous_init
  have hBcont' : Continuous (fun u : Space (d + 1) => B (init u)) := hBcont.comp continuous_init
  have homeg : Continuous (fun u : Space (d + 1) =>
      ccOmega (A (init u)) (B (init u)) (lastCoord u)) :=
    ccOmega_continuous hAcont' hBcont' continuous_lastCoord
      (fun u => hAB (init u)) (fun u => hAm (init u)) (fun u => hBm (init u))
  have hφdef : DMapOn S univ (fun u : Space (d + 1) =>
      snocPt (c'.φ (init u)) (ccOmega (A (init u)) (B (init u)) (lastCoord u))) :=
    dmapOn_ivl_chart (S := S) hφ' hmapX hfd hgd hfg
  refine ⟨{ φ := fun u => snocPt (c'.φ (init u))
              (ccOmega (A (init u)) (B (init u)) (lastCoord u))
            ψ := fun p => snocPt (c'.ψ (init p))
              (ccHinv (A (c'.ψ (init p))) (B (c'.ψ (init p))) (lastCoord p))
            contφ := Continuous.comp continuous_snocPt
              ((Continuous.comp c'.contφ continuous_init).prodMk homeg)
            contψ := ?_
            mapsTo := ?_
            left := ?_
            right := ?_ }, graphOf_of_dmapOn_univ hφdef⟩
  · -- continuity of `ψ` on the strip
    intro p hp
    have h1 : ContinuousOn (fun p : Space (n + 1) => c'.ψ (init p))
        {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)} :=
      ContinuousOn.comp c'.contψ continuous_init.continuousOn (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : Space (n + 1) => A (c'.ψ (init p)))
        {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)} :=
      hAcont.comp_continuousOn h1
    have h3 : ContinuousOn (fun p : Space (n + 1) => B (c'.ψ (init p)))
        {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)} :=
      hBcont.comp_continuousOn h1
    have h4 : ContinuousOn (fun p : Space (n + 1) =>
        ccHinv (A (c'.ψ (init p))) (B (c'.ψ (init p))) (lastCoord p))
        {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)} := by
      refine ccHinv_continuousOn h2 h3 continuous_lastCoord.continuousOn
        (fun p _ => hAB _) (fun p hp => ?_) (fun p hp => ?_)
      · have h1 : c'.φ (c'.ψ (init p)) = init p := c'.right (init p) hp.1
        simp only [hAdef, h1]
        exact ccEK_lt_ccK_of_lt hp.2.1
      · have h1 : c'.φ (c'.ψ (init p)) = init p := c'.right (init p) hp.1
        simp only [hBdef, h1]
        exact ccK_lt_ccEK_of_lt hp.2.2
    exact (Continuous.comp_continuousOn continuous_snocPt (h1.prodMk h4)).continuousWithinAt hp
  · -- `φ` maps into the strip
    intro u _
    have hx : c'.φ (init u) ∈ X := c'.mapsTo (mem_univ (init u))
    have hm := ccOmega_mem (hAm (init u)) (hBm (init u)) (hAB (init u)) (s := lastCoord u)
    have h2 : f (c'.φ (init u)) <
        ((ccOmega (A (init u)) (B (init u)) (lastCoord u) : ℝ) : EReal) :=
      lt_of_ccEK_lt_ccK hm.1
    have h3 : ((ccOmega (A (init u)) (B (init u)) (lastCoord u) : ℝ) : EReal) <
        g (c'.φ (init u)) :=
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
    simp only [init_snocPt, lastCoord_snocPt, c'.left, key, snocPt_init_lastCoord]
  · -- `φ ∘ ψ = id` on the strip
    intro p hp
    have h1 : c'.φ (c'.ψ (init p)) = init p := c'.right (init p) hp.1
    have hlo : A (c'.ψ (init p)) < ccK (lastCoord p) := by
      simp only [hAdef, h1]
      exact ccEK_lt_ccK_of_lt hp.2.1
    have hhi : ccK (lastCoord p) < B (c'.ψ (init p)) := by
      simp only [hBdef, h1]
      exact ccK_lt_ccEK_of_lt hp.2.2
    have key := ccOmega_ccHinv (hAm (c'.ψ (init p))) (hBm (c'.ψ (init p)))
      (hAB (c'.ψ (init p))) hlo hhi
    simp only [init_snocPt, lastCoord_snocPt, h1, key, snocPt_init_lastCoord]

end
end CountingOMinimal

#print axioms CountingOMinimal.exists_definableCellChart_ivl
/-! ## 14. Lemma 1: `IsCell.exists_definableCellChart` -/

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-- **Lemma 1 of the four**: every cell carries a `CellChart` whose chart map is definable. -/
theorem IsCell.exists_definableCellChart :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      ∃ c : CellChart n d C, S.Definable (d + n) (graphOf c.φ) :=
  IsCell.exists_definableCellChart_of_ivl (S := S)
    (fun hf hg hfd hgd hfg ih => exists_definableCellChart_ivl hf hg hfd hgd hfg ih)

/-- The target in `DMapOn` form (what `definable_substitution` / `PiecewiseContinuity` consume). -/
theorem IsCell.exists_dmapOn_chart :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      ∃ φ : Space d → Space n, DMapOn S univ φ ∧
        (∀ u, φ u ∈ C) ∧ (∀ p ∈ C, ∃ u, φ u = p) := by
  intro n d C hC
  obtain ⟨c, hc⟩ := IsCell.exists_definableCellChart (S := S) hC
  exact ⟨c.φ, dmapOn_univ_of_graphOf hc, fun u => c.mapsTo (mem_univ u), c.surjOn⟩

end
end CountingOMinimal

#print axioms CountingOMinimal.exists_definableCellChart_ivl
#print axioms CountingOMinimal.IsCell.exists_definableCellChart
#print axioms CountingOMinimal.IsCell.exists_dmapOn_chart
