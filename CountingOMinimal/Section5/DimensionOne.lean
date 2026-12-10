/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Proposition 5.6 in dimension one, unconditionally

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
IMRN 2014, §5, Proposition 5.6 (p. 4948).

This file proves the **one-dimensional case of Proposition 5.6** outright, for every ambient
dimension and with no Pila--Wilkie, no Lipschitz-parameterization hypothesis and no statement of
`Section5Sets.lean`/`Section5Area.lean`:

* `OneDim.proposition_5_6_dimension_one` — for every `S`, every `n`, every definable bounded
  `A ⊆ ℝⁿ` with `dim S n A = 1` and every `j` with `1 ≤ j ≤ n`, `A` is `(H^j,j)`-rectifiable;
* `OneDim.isHJRctifiable_cell_of_index_one` — a bounded one-dimensional cell in any `ℝⁿ` is
  `(H^1,1)`-rectifiable (this is the `0 < d < n` cell gap of `Section5/Reduction.lean` at
  `d = 1`, in every codimension);
* `OneDim.measure_eq_zero_of_dim_eq_one` — such an `A` is `H^j`-null for `j > 1`.

The mathematical content: a cell of index one is the image of the definable cell chart
`IsCell.exists_dmapOn_chart` from `ℝ`; compose with the semialgebraic compression `ccKinv`,
extend each coordinate by zero outside `(-1,1)`, and apply the one-variable monotonicity theorem
(`exists_breakpoints`) to the finitely many coordinate functions.  On each piece where every
coordinate is monotone or constant, pick signs `σᵢ = ±1` making `σᵢ γᵢ` nondecreasing; the signed
speed `g(t) = t + ∑ᵢ σᵢ γᵢ(t)` is strictly increasing, hence invertible, and `γ ∘ g⁻¹` is
1-Lipschitz in the sup metric — an arclength parametrization without derivatives.  The global
statement then assembles finitely many pieces over a cell decomposition and uses that index-zero
cells are `H^j`-null.

The monotone-slab engine in `namespace CountingOMinimal.MonotoneGraph` is the derivative-free
positive result of the same run: vertical monotonicity plus horizontal Lipschitz control makes a
graph slab an exact Lipschitz image.

Provenance: swarm `smxdwv9oz`, members m4 (monotone-slab engine) and m7 (one-dimensional
theory); assembled here with the repository's header.  Every headline declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section3.Monotonicity
import CountingOMinimal.Section3.Param
import CountingOMinimal.Section3.OpenContinuity
import CountingOMinimal.Section3.DimCell
import CountingOMinimal.Section3.CellChartDefinable
import CountingOMinimal.Section3.CR.Main
open Set Function Metric Bornology
open scoped NNReal ENNReal

namespace CountingOMinimal
namespace MonotoneGraph

noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

/-- The transformed domain `(x, t + f x t)`, for `x ∈ U` and `a < t < b`. -/
def paramDomain (U : Set X) (a b : ℝ) (f : X → ℝ → ℝ) : Set (X × ℝ) :=
  {p | p.1 ∈ U ∧ ∃ t ∈ Ioo a b, p.2 = t + f p.1 t}

/-- The graph of `f` over the slab `U × (a,b)`. -/
def graphSlab (U : Set X) (a b : ℝ) (f : X → ℝ → ℝ) : Set ((X × ℝ) × ℝ) :=
  {q | q.1.1 ∈ U ∧ q.1.2 ∈ Ioo a b ∧ q.2 = f q.1.1 q.1.2}

/-- On the transformed domain, recover the original vertical coordinate by choice. -/
def verticalCoord (U : Set X) (a b : ℝ) (f : X → ℝ → ℝ) (p : X × ℝ) : ℝ := by
  classical
  exact if hp : p ∈ paramDomain U a b f then Classical.choose hp.2 else 0

/-- The new graph parametrization.  If `u = t + f x t`, the graph point is
`(x,t,u-t)`. -/
def graphParam (U : Set X) (a b : ℝ) (f : X → ℝ → ℝ) (p : X × ℝ) : (X × ℝ) × ℝ :=
  ((p.1, verticalCoord U a b f p), p.2 - verticalCoord U a b f p)

variable {U : Set X} {a b : ℝ} {f : X → ℝ → ℝ}

lemma verticalCoord_mem {p : X × ℝ} (hp : p ∈ paramDomain U a b f) :
    verticalCoord U a b f p ∈ Ioo a b := by
  unfold verticalCoord
  rw [dif_pos hp]
  exact (Classical.choose_spec hp.2).1

lemma verticalCoord_eq {p : X × ℝ} (hp : p ∈ paramDomain U a b f) :
    p.2 = verticalCoord U a b f p + f p.1 (verticalCoord U a b f p) := by
  unfold verticalCoord
  rw [dif_pos hp]
  exact (Classical.choose_spec hp.2).2

lemma fst_mem_of_mem_paramDomain {p : X × ℝ} (hp : p ∈ paramDomain U a b f) : p.1 ∈ U :=
  hp.1

/-- Monotonicity in the vertical variable makes `t ↦ t + f x t` strictly monotone,
so the chosen vertical coordinate is unique. -/
lemma verticalCoord_unique {p : X × ℝ} (hp : p ∈ paramDomain U a b f)
    (hmono : MonotoneOn (f p.1) (Ioo a b)) {t : ℝ} (ht : t ∈ Ioo a b)
    (hpt : p.2 = t + f p.1 t) : verticalCoord U a b f p = t := by
  have hs := verticalCoord_mem hp
  have hps := verticalCoord_eq hp
  rcases lt_trichotomy (verticalCoord U a b f p) t with h | h | h
  · have hf' := hmono hs ht h.le
    rw [hpt] at hps
    nlinarith
  · exact h
  · have hf' := hmono ht hs h.le
    rw [hpt] at hps
    nlinarith

/-- The key derivative-free inverse estimate.  It uses only that the two vertical
increments have the same sign. -/
lemma dist_verticalCoord_le {K : NNReal} {p q : X × ℝ}
    (hp : p ∈ paramDomain U a b f) (hq : q ∈ paramDomain U a b f)
    (hmono : ∀ x ∈ U, MonotoneOn (f x) (Ioo a b))
    (hf : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Ioo a b,
      dist (f x t) (f y t) ≤ (K : ℝ) * dist x y) :
    dist (verticalCoord U a b f p) (verticalCoord U a b f q) ≤
      dist p.2 q.2 + (K : ℝ) * dist p.1 q.1 := by
  let t := verticalCoord U a b f p
  let s := verticalCoord U a b f q
  have ht : t ∈ Ioo a b := verticalCoord_mem hp
  have hs : s ∈ Ioo a b := verticalCoord_mem hq
  have hpU : p.1 ∈ U := hp.1
  have hqU : q.1 ∈ U := hq.1
  have hpt : p.2 = t + f p.1 t := verticalCoord_eq hp
  have hqs : q.2 = s + f q.1 s := verticalCoord_eq hq
  have sameSign : |t - s| ≤ |(t - s) + (f q.1 t - f q.1 s)| := by
    rcases le_total t s with hts | hst
    · have h₁ : t - s ≤ 0 := sub_nonpos.mpr hts
      have h₂ : f q.1 t - f q.1 s ≤ 0 :=
        sub_nonpos.mpr (hmono q.1 hqU ht hs hts)
      rw [abs_of_nonpos h₁, abs_of_nonpos (add_nonpos h₁ h₂)]
      linarith
    · have h₁ : 0 ≤ t - s := sub_nonneg.mpr hst
      have h₂ : 0 ≤ f q.1 t - f q.1 s :=
        sub_nonneg.mpr (hmono q.1 hqU hs ht hst)
      rw [abs_of_nonneg h₁, abs_of_nonneg (add_nonneg h₁ h₂)]
      linarith
  have hrel : (t - s) + (f q.1 t - f q.1 s) =
      (p.2 - q.2) - (f p.1 t - f q.1 t) := by
    rw [hpt, hqs]
    ring
  have hhoriz := hf p.1 hpU q.1 hqU t ht
  rw [Real.dist_eq] at hhoriz
  calc
    dist t s = |t - s| := Real.dist_eq _ _
    _ ≤ |(t - s) + (f q.1 t - f q.1 s)| := sameSign
    _ = |(p.2 - q.2) - (f p.1 t - f q.1 t)| := congrArg abs hrel
    _ ≤ |p.2 - q.2| + |f p.1 t - f q.1 t| := abs_sub _ _
    _ ≤ dist p.2 q.2 + (K : ℝ) * dist p.1 q.1 := by
      rw [← Real.dist_eq]
      exact add_le_add le_rfl hhoriz

lemma lipschitzOnWith_graphParam {K : NNReal}
    (hmono : ∀ x ∈ U, MonotoneOn (f x) (Ioo a b))
    (hf : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Ioo a b,
      dist (f x t) (f y t) ≤ (K : ℝ) * dist x y) :
    LipschitzOnWith (2 + K) (graphParam U a b f) (paramDomain U a b f) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  have ht := dist_verticalCoord_le hp hq hmono hf
  have hx : dist p.1 q.1 ≤ dist p q := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hu : dist p.2 q.2 ≤ dist p q := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  have hz : dist (p.2 - verticalCoord U a b f p) (q.2 - verticalCoord U a b f q) ≤
      dist p.2 q.2 + dist (verticalCoord U a b f p) (verticalCoord U a b f q) := by
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
    calc
      |(p.2 - verticalCoord U a b f p) - (q.2 - verticalCoord U a b f q)| =
          |(p.2 - q.2) - (verticalCoord U a b f p - verticalCoord U a b f q)| := by
            congr 1; ring
      _ ≤ |p.2 - q.2| + |verticalCoord U a b f p - verticalCoord U a b f q| :=
        abs_sub _ _
  have hK : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have hpq : (0 : ℝ) ≤ dist p q := dist_nonneg
  rw [graphParam, graphParam, Prod.dist_eq, Prod.dist_eq]
  apply max_le
  · apply max_le
    · simp only
      calc
        dist p.1 q.1 ≤ dist p q := hx
        _ ≤ ((2 + K : NNReal) : ℝ) * dist p q := by
          simp only [NNReal.coe_add, NNReal.coe_ofNat]
          nlinarith
    · simp only
      calc
        dist (verticalCoord U a b f p) (verticalCoord U a b f q) ≤
            dist p.2 q.2 + (K : ℝ) * dist p.1 q.1 := ht
        _ ≤ ((2 + K : NNReal) : ℝ) * dist p q := by
          simp only [NNReal.coe_add, NNReal.coe_ofNat]
          nlinarith
  · simp only
    calc
      dist (p.2 - verticalCoord U a b f p) (q.2 - verticalCoord U a b f q) ≤
          dist p.2 q.2 + dist (verticalCoord U a b f p) (verticalCoord U a b f q) := hz
      _ ≤ ((2 + K : NNReal) : ℝ) * dist p q := by
        simp only [NNReal.coe_add, NNReal.coe_ofNat]
        nlinarith

lemma isBounded_paramDomain (hU : Bornology.IsBounded U) (C : ℝ)
    (hfC : ∀ x ∈ U, ∀ t ∈ Ioo a b, |f x t| ≤ C) :
    Bornology.IsBounded (paramDomain U a b f) := by
  apply (hU.prod (Metric.isBounded_Icc (a - C) (b + C))).subset
  intro p hp
  obtain ⟨t, ht, hpt⟩ := hp.2
  refine ⟨hp.1, ?_⟩
  have hf' := abs_le.mp (hfC p.1 hp.1 t ht)
  change p.2 ∈ Icc (a - C) (b + C)
  rw [hpt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma graphParam_image (hmono : ∀ x ∈ U, MonotoneOn (f x) (Ioo a b)) :
    graphParam U a b f '' paramDomain U a b f = graphSlab U a b f := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have ht := verticalCoord_mem hp
    have heq := verticalCoord_eq hp
    exact ⟨hp.1, ht, by dsimp [graphParam]; linarith⟩
  · intro hq
    rcases hq with ⟨hx, ht, hqval⟩
    let p : X × ℝ := (q.1.1, q.1.2 + f q.1.1 q.1.2)
    have hp : p ∈ paramDomain U a b f := ⟨hx, q.1.2, ht, rfl⟩
    have htau : verticalCoord U a b f p = q.1.2 :=
      verticalCoord_unique hp (hmono q.1.1 hx) ht rfl
    refine ⟨p, hp, ?_⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact htau
    · dsimp [graphParam, p]
      rw [htau]
      linarith

/-- **Derivative-free monotone-slice graph theorem.**  A bounded graph which is
uniformly horizontally Lipschitz and vertically monotone is exactly one Lipschitz
image of a bounded subset of `X × ℝ`, with no differentiability hypothesis. -/
theorem bounded_lipschitz_graphParam {K : NNReal} (hU : Bornology.IsBounded U)
    (hmono : ∀ x ∈ U, MonotoneOn (f x) (Ioo a b))
    (hf : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Ioo a b,
      dist (f x t) (f y t) ≤ (K : ℝ) * dist x y)
    (C : ℝ) (hfC : ∀ x ∈ U, ∀ t ∈ Ioo a b, |f x t| ≤ C) :
    Bornology.IsBounded (paramDomain U a b f) ∧
      LipschitzOnWith (2 + K) (graphParam U a b f) (paramDomain U a b f) ∧
      graphParam U a b f '' paramDomain U a b f = graphSlab U a b f :=
  ⟨isBounded_paramDomain hU C hfC, lipschitzOnWith_graphParam hmono hf,
    graphParam_image hmono⟩

/-! ## Repository coordinates -/

/-- Product of two isometry equivalences (not yet provided under this name by Mathlib). -/
def prodIsometry {X Y Z W : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] [PseudoEMetricSpace W] (e : X ≃ᵢ Y) (e' : Z ≃ᵢ W) :
    (X × Z) ≃ᵢ (Y × W) where
  toEquiv := Equiv.prodCongr e.toEquiv e'.toEquiv
  isometry_toFun := e.isometry.prodMap e'.isometry

/-- `(Space m × ℝ)` and `Space (m+1)`, with their supremum metrics, are isometric. -/
def prodRealIsometry (m : ℕ) : (Space m × ℝ) ≃ᵢ Space (m + 1) :=
  (prodIsometry (IsometryEquiv.refl (Space m))
    (IsometryEquiv.funUnique (Fin 1) ℝ).symm).trans (Fin.appendIsometry m 1)

/-- The corresponding isometry for `((Space m × ℝ) × ℝ)`. -/
def prodGraphIsometry (m : ℕ) : ((Space m × ℝ) × ℝ) ≃ᵢ Space ((m + 1) + 1) :=
  (prodIsometry (prodRealIsometry m) (IsometryEquiv.refl ℝ)).trans (prodRealIsometry (m + 1))

lemma prodRealIsometry_apply (m : ℕ) (x : Space m) (t : ℝ) :
    prodRealIsometry m (x, t) = snocPt x t := by
  change Fin.append x (fun _ : Fin 1 => t) = snocPt x t
  funext i
  refine Fin.addCases (motive := fun i => Fin.append x (fun _ : Fin 1 => t) i = snocPt x t i)
    ?_ ?_ i
  · intro j
    simp [snocPt, Fin.append_left]
  · intro j
    simp [snocPt, Fin.append_right]

lemma prodGraphIsometry_apply (m : ℕ) (x : Space m) (t z : ℝ) :
    prodGraphIsometry m ((x, t), z) = snocPt (snocPt x t) z := by
  change prodRealIsometry (m + 1) (prodRealIsometry m (x, t), z) = _
  rw [prodRealIsometry_apply, prodRealIsometry_apply]

/-- Bounded parameter domain, now in the repository's `Space (m+1)`. -/
def spaceParamDomain {m : ℕ} (U : Set (Space m)) (a b : ℝ) (f : Space m → ℝ → ℝ) :
    Set (Space (m + 1)) :=
  prodRealIsometry m '' paramDomain U a b f

/-- The Lipschitz graph parametrization in `Space` coordinates. -/
def spaceGraphParam {m : ℕ} (U : Set (Space m)) (a b : ℝ) (f : Space m → ℝ → ℝ)
    (q : Space (m + 1)) : Space ((m + 1) + 1) :=
  prodGraphIsometry m (graphParam U a b f ((prodRealIsometry m).symm q))

/-- The graph over a slab, written only with the repository's coordinate operations. -/
def spaceGraphSlab {m : ℕ} (U : Set (Space m)) (a b : ℝ) (f : Space m → ℝ → ℝ) :
    Set (Space ((m + 1) + 1)) :=
  {q | init (init q) ∈ U ∧ lastCoord (init q) ∈ Ioo a b ∧
    lastCoord q = f (init (init q)) (lastCoord (init q))}

lemma isBounded_spaceParamDomain {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space m → ℝ → ℝ} (hU : Bornology.IsBounded U) (C : ℝ)
    (hfC : ∀ x ∈ U, ∀ t ∈ Ioo a b, |f x t| ≤ C) :
    Bornology.IsBounded (spaceParamDomain U a b f) :=
  (prodRealIsometry m).isometry.lipschitzWith.isBounded_image (isBounded_paramDomain hU C hfC)

lemma lipschitzOnWith_spaceGraphParam {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space m → ℝ → ℝ} {K : NNReal}
    (hmono : ∀ x ∈ U, MonotoneOn (f x) (Ioo a b))
    (hf : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Ioo a b,
      dist (f x t) (f y t) ≤ (K : ℝ) * dist x y) :
    LipschitzOnWith (2 + K) (spaceGraphParam U a b f) (spaceParamDomain U a b f) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases hx with ⟨p, hp, rfl⟩
  rcases hy with ⟨q, hq, rfl⟩
  have h := (lipschitzOnWith_graphParam hmono hf).dist_le_mul p hp q hq
  simpa only [spaceGraphParam, IsometryEquiv.symm_apply_apply, IsometryEquiv.dist_eq] using h

lemma spaceGraphParam_image_aux {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space m → ℝ → ℝ} (hmono : ∀ x ∈ U, MonotoneOn (f x) (Ioo a b)) :
    spaceGraphParam U a b f '' spaceParamDomain U a b f =
      prodGraphIsometry m '' graphSlab U a b f := by
  rw [← graphParam_image hmono]
  simp only [spaceGraphParam, spaceParamDomain, Set.image_image,
    IsometryEquiv.symm_apply_apply]

lemma prodGraphIsometry_image_graphSlab {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space m → ℝ → ℝ} :
    prodGraphIsometry m '' graphSlab U a b f = spaceGraphSlab U a b f := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases q with ⟨⟨x, t⟩, v⟩
    rw [prodGraphIsometry_apply]
    simpa only [graphSlab, spaceGraphSlab, Set.mem_setOf_eq, init_snocPt,
      lastCoord_snocPt] using hq
  · intro hz
    refine ⟨((init (init z), lastCoord (init z)), lastCoord z), hz, ?_⟩
    rw [prodGraphIsometry_apply]
    simp only [snocPt_init_last]

lemma spaceGraphParam_image {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space m → ℝ → ℝ} (hmono : ∀ x ∈ U, MonotoneOn (f x) (Ioo a b)) :
    spaceGraphParam U a b f '' spaceParamDomain U a b f = spaceGraphSlab U a b f := by
  rw [spaceGraphParam_image_aux hmono, prodGraphIsometry_image_graphSlab]

/-- **Special case of the graph crux in the exact `IsJRectifiable` vocabulary.**
No derivative, no Pila--Wilkie input, and no null exceptional set occur here. -/
theorem isJRectifiable_spaceGraphSlab {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space m → ℝ → ℝ} {K : NNReal} (hU : Bornology.IsBounded U)
    (hmono : ∀ x ∈ U, MonotoneOn (f x) (Ioo a b))
    (hf : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Ioo a b,
      dist (f x t) (f y t) ≤ (K : ℝ) * dist x y)
    (C : ℝ) (hfC : ∀ x ∈ U, ∀ t ∈ Ioo a b, |f x t| ≤ C) :
    IsJRectifiable (spaceGraphSlab U a b f) (m + 1) :=
  ⟨spaceParamDomain U a b f, 2 + K, spaceGraphParam U a b f,
    isBounded_spaceParamDomain hU C hfC, lipschitzOnWith_spaceGraphParam hmono hf,
    spaceGraphParam_image hmono⟩

/-- Rectifiability is preserved by a globally Lipschitz map, with multiplication of
the two Lipschitz constants. -/
theorem IsJRectifiable.image_lipschitz {n j k : ℕ} {A : Set (Space n)}
    {g : Space n → Space k} {M : NNReal} (hg : LipschitzWith M g)
    (hA : IsJRectifiable A j) : IsJRectifiable (g '' A) j := by
  rcases hA with ⟨B, L, f, hB, hf, rfl⟩
  refine ⟨B, M * L, g ∘ f, hB, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc
      dist ((g ∘ f) x) ((g ∘ f) y) ≤ (M : ℝ) * dist (f x) (f y) :=
        hg.dist_le_mul _ _
      _ ≤ (M : ℝ) * ((L : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hf.dist_le_mul x hx y hy) M.coe_nonneg
      _ = ((M * L : NNReal) : ℝ) * dist x y := by
        simp only [NNReal.coe_mul]
        ring
  · simpa only [Function.comp_apply] using (Set.image_image g f B).symm

/-- Negate the value (last) coordinate of a graph. -/
def negLast {n : ℕ} (q : Space (n + 1)) : Space (n + 1) :=
  snocPt (init q) (-lastCoord q)

lemma lipschitzWith_negLast {n : ℕ} : LipschitzWith 1 (negLast (n := n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [negLast, snocPt, Fin.val_last, Nat.lt_irrefl, dite_false]
    rw [dist_neg_neg]
    exact dist_le_pi_dist p q (Fin.last n)
  · simp only [negLast, snocPt, Fin.val_castSucc, dite_eq_left j.isLt, init]
    exact dist_le_pi_dist p q (Fin.castSucc j)

@[simp] lemma init_negLast {n : ℕ} (q : Space (n + 1)) :
    init (negLast q) = init q := by simp [negLast]
@[simp] lemma lastCoord_negLast {n : ℕ} (q : Space (n + 1)) :
    lastCoord (negLast q) = -lastCoord q := by simp [negLast]
@[simp] lemma negLast_negLast {n : ℕ} (q : Space (n + 1)) :
    negLast (negLast q) = q := by
  simp only [negLast, init_snocPt, lastCoord_snocPt, neg_neg, snocPt_init_last]

lemma negLast_image_spaceGraphSlab {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space m → ℝ → ℝ} :
    negLast '' spaceGraphSlab U a b (fun x t => -f x t) = spaceGraphSlab U a b f := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨hx, ht, hval⟩
    exact ⟨by simpa using hx, by simpa using ht,
      by simp only [lastCoord_negLast, init_negLast]; linarith⟩
  · intro hz
    refine ⟨negLast z, ?_, negLast_negLast z⟩
    rcases hz with ⟨hx, ht, hval⟩
    exact ⟨by simpa using hx, by simpa using ht,
      by simp only [lastCoord_negLast, init_negLast]; linarith⟩

/-- Decreasing-slice version of `isJRectifiable_spaceGraphSlab`. -/
theorem isJRectifiable_spaceGraphSlab_antitone {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space m → ℝ → ℝ} {K : NNReal} (hU : Bornology.IsBounded U)
    (hanti : ∀ x ∈ U, AntitoneOn (f x) (Ioo a b))
    (hf : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Ioo a b,
      dist (f x t) (f y t) ≤ (K : ℝ) * dist x y)
    (C : ℝ) (hfC : ∀ x ∈ U, ∀ t ∈ Ioo a b, |f x t| ≤ C) :
    IsJRectifiable (spaceGraphSlab U a b f) (m + 1) := by
  have hmono : ∀ x ∈ U, MonotoneOn (fun t => -f x t) (Ioo a b) := by
    intro x hx t ht s hs hts
    exact neg_le_neg (hanti x hx ht hs hts)
  have hhoriz : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Ioo a b,
      dist (-f x t) (-f y t) ≤ (K : ℝ) * dist x y := by
    intro x hx y hy t ht
    simpa only [dist_neg_neg] using hf x hx y hy t ht
  have hbound : ∀ x ∈ U, ∀ t ∈ Ioo a b, |-f x t| ≤ C := by
    intro x hx t ht
    simpa only [abs_neg] using hfC x hx t ht
  have hrect := isJRectifiable_spaceGraphSlab hU hmono hhoriz C hbound
  have himage := IsJRectifiable.image_lipschitz (lipschitzWith_negLast (n := m + 1)) hrect
  rwa [negLast_image_spaceGraphSlab] at himage

end
end MonotoneGraph
end CountingOMinimal


namespace CountingOMinimal
namespace OneDim

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Evaluation of the transported Euclidean Hausdorff measure on an arbitrary set. -/
theorem H_apply (n j : ℕ) (A : Set (Space n)) :
    H n j A = MeasureTheory.Measure.euclideanHausdorffMeasure j
      (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [H]
  change (Measure.map (MeasurableEquiv.toLp 2 (Space n)).symm
    (MeasureTheory.Measure.euclideanHausdorffMeasure j : Measure (EuclideanSpace ℝ (Fin n)))) A = _
  rw [MeasurableEquiv.map_apply]
  congr 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x, hx, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    simpa using ha

/-- A `j`-rectifiable set has finite `j`-dimensional Hausdorff measure. -/
theorem IsJRectifiable.measure_ne_top {n j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A j) : H n j A ≠ ⊤ := by
  obtain ⟨B, L, f, hBbdd, hf, rfl⟩ := hA
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let BE : Set (EuclideanSpace ℝ (Fin j)) := eDom.symm '' B
  let fE : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n) :=
    fun x => eCod.symm (f (eDom x))
  have hmaps : MapsTo eDom BE B := by
    rintro x ⟨b, hb, rfl⟩
    simpa [BE] using hb
  have hfcomp : LipschitzOnWith
      (L * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ] Space j)‖₊) (f ∘ eDom) BE :=
    hf.comp eDom.lipschitzWith.lipschitzOnWith hmaps
  have hfE : LipschitzOnWith
      (‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
        (L * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ] Space j)‖₊)) fE BE :=
    eCod.symm.lipschitzWith.comp_lipschitzOnWith hfcomp
  have hBE : Bornology.IsBounded BE := by
    exact eDom.symm.lipschitzWith.isBounded_image hBbdd
  have hdom : (μH[(j : ℝ)] : Measure (EuclideanSpace ℝ (Fin j))) BE ≠ ⊤ := by
    simpa using (hBE.measure_lt_top (μ :=
      (μH[Module.finrank ℝ (EuclideanSpace ℝ (Fin j))] :
        Measure (EuclideanSpace ℝ (Fin j))))).ne
  have hle := hfE.hausdorffMeasure_image_le (d := (j : ℝ)) (by positivity)
  have himg : (μH[(j : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (fE '' BE) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ?_ hle
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)) hdom
  rw [H_apply]
  have himage : (WithLp.toLp 2 '' (f '' B) : Set (EuclideanSpace ℝ (Fin n))) = fE '' BE := by
    simp only [BE, fE, image_image]
    congr 1
  rw [himage, MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    Measure.smul_apply, ENNReal.smul_def]
  exact ENNReal.mul_ne_top (by simp) himg

/-- An exactly `j`-rectifiable set is `(H^j,j)`-rectifiable. -/
theorem IsJRectifiable.isHJRctifiable {n j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A j) : IsHJRctifiable A j := by
  refine ⟨{A}, countable_singleton A, ?_, ?_, ?_, OneDim.IsJRectifiable.measure_ne_top hA⟩
  · intro B hB
    rw [mem_singleton_iff] at hB
    subst B
    exact hA
  · simp
  · simp


/-- The graph of a real function over a subset of its domain, as a subset of `Space 2`. -/
def realGraph (f : ℝ → ℝ) (I : Set ℝ) : Set (Space 2) :=
  (fun t : ℝ => ![t, f t]) '' I

lemma spaceGraphSlab_zero (f : ℝ → ℝ) (a b : ℝ) :
    MonotoneGraph.spaceGraphSlab (Set.univ : Set (Space 0)) a b (fun _ => f) =
      realGraph f (Ioo a b) := by
  ext q
  constructor
  · intro hq
    rcases hq with ⟨-, ht, hval⟩
    change q 0 ∈ Ioo a b at ht
    change q 1 = f (q 0) at hval
    refine ⟨q 0, ht, ?_⟩
    funext i
    fin_cases i <;> simp [hval]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · exact ht
    · rfl

/-- A singleton in any ambient `Space n` is exactly `1`-rectifiable. -/
theorem isJRectifiable_singleton_one {n : ℕ} (p : Space n) :
    IsJRectifiable ({p} : Set (Space n)) 1 := by
  refine ⟨{0}, 0, fun _ => p, Bornology.isBounded_singleton,
    (LipschitzWith.const p).lipschitzOnWith, ?_⟩
  simp

/-- The `(H^j,j)`-rectifiable sets are closed under binary unions. -/
theorem IsHJRctifiable.union {n j : ℕ} {A B : Set (Space n)}
    (hA : IsHJRctifiable A j) (hB : IsHJRctifiable B j) :
    IsHJRctifiable (A ∪ B) j := by
  obtain ⟨T, hTc, hTrect, hAT, hTA, hAfin⟩ := hA
  obtain ⟨U, hUc, hUrect, hBU, hUB, hBfin⟩ := hB
  refine ⟨T ∪ U, hTc.union hUc, ?_, ?_, ?_, measure_union_ne_top hAfin hBfin⟩
  · intro C hC
    rcases hC with hC | hC
    · exact hTrect C hC
    · exact hUrect C hC
  · rw [sUnion_union]
    apply measure_mono_null ?_ (measure_union_null hAT hBU)
    intro x hx
    rcases hx.1 with hxA | hxB
    · exact Or.inl ⟨hxA, fun hxt => hx.2 (Or.inl hxt)⟩
    · exact Or.inr ⟨hxB, fun hxu => hx.2 (Or.inr hxu)⟩
  · rw [sUnion_union]
    apply measure_mono_null ?_ (measure_union_null hTA hUB)
    intro x hx
    rcases hx.1 with hxT | hxU
    · exact Or.inl ⟨hxT, fun hxA => hx.2 (Or.inl hxA)⟩
    · exact Or.inr ⟨hxU, fun hxB => hx.2 (Or.inr hxB)⟩

/-- A bounded monotone graph over a bounded real interval is exactly `1`-rectifiable. -/
theorem isJRectifiable_realGraph_mono {f : ℝ → ℝ} {a b C : ℝ}
    (hmono : MonotoneOn f (Ioo a b))
    (hfC : ∀ t ∈ Ioo a b, |f t| ≤ C) :
    IsJRectifiable (realGraph f (Ioo a b)) 1 := by
  rw [← spaceGraphSlab_zero]
  apply MonotoneGraph.isJRectifiable_spaceGraphSlab (m := 0) (K := 0) (C := C)
  · exact (Set.finite_univ.isBounded : Bornology.IsBounded (Set.univ : Set (Space 0)))
  · intro x hx
    exact hmono
  · intro x hx y hy t ht
    have hxy : x = y := Subsingleton.elim _ _
    subst y
    simp
  · intro x hx
    exact hfC

/-- A bounded antitone graph over a bounded real interval is exactly `1`-rectifiable. -/
theorem isJRectifiable_realGraph_anti {f : ℝ → ℝ} {a b C : ℝ}
    (hanti : AntitoneOn f (Ioo a b))
    (hfC : ∀ t ∈ Ioo a b, |f t| ≤ C) :
    IsJRectifiable (realGraph f (Ioo a b)) 1 := by
  rw [← spaceGraphSlab_zero]
  apply MonotoneGraph.isJRectifiable_spaceGraphSlab_antitone (m := 0) (K := 0) (C := C)
  · exact (Set.finite_univ.isBounded : Bornology.IsBounded (Set.univ : Set (Space 0)))
  · intro x hx
    exact hanti
  · intro x hx y hy t ht
    have hxy : x = y := Subsingleton.elim _ _
    subst y
    simp
  · intro x hx
    exact hfC


/-- Assemble rectifiable graphs on the intervals determined by a finite breakpoint set.
The points of the breakpoint set are included, so the final union is exact. -/
theorem isHJRctifiable_realGraph_of_breakpoint_pieces
    (F : Finset ℝ) {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : ∀ z ∈ F, a < z ∧ z < b)
    (hpieces : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
      IsHJRctifiable (realGraph f (Ioo x y)) 1) :
    IsHJRctifiable (realGraph f (Ioo a b)) 1 := by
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
            IsHJRctifiable (realGraph f (Ioo x y)) 1 := by
          intro x y hax hxy hyz havoid
          apply hpieces x y hax hxy (hyz.trans hzab.2.le)
          intro w hwF hwy
          have hwz : w < z := hwy.2.trans_le hyz
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hwz⟩) hwy
        have hpR : ∀ x y : ℝ, z ≤ x → x < y → y ≤ b →
            (∀ w ∈ FR, ¬ (x < w ∧ w < y)) →
            IsHJRctifiable (realGraph f (Ioo x y)) 1 := by
          intro x y hzx hxy hyb havoid
          apply hpieces x y (hzab.1.le.trans hzx) hxy hyb
          intro w hwF hwy
          have hzw : z < w := hzx.trans_lt hwy.1
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hzw⟩) hwy
        have hL := ih FL hFLss hzab.1 hFL hpL
        have hR := ih FR hFRss hzab.2 hFR hpR
        have hpoint : IsHJRctifiable (realGraph f ({z} : Set ℝ)) 1 := by
          rw [realGraph, Set.image_singleton]
          exact OneDim.IsJRectifiable.isHJRctifiable
            (isJRectifiable_singleton_one ![z, f z])
        have hset : realGraph f (Ioo a b) =
            (realGraph f (Ioo a z) ∪ realGraph f ({z} : Set ℝ)) ∪
              realGraph f (Ioo z b) := by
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
        exact OneDim.IsHJRctifiable.union
          (OneDim.IsHJRctifiable.union hL hpoint) hR
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hpieces
        exact hpieces a b le_rfl hab le_rfl (by simp)


/-- **The one-dimensional graph crux.**  A bounded definable real graph over a
nondegenerate bounded open interval is `(H^1,1)`-rectifiable. -/
theorem isHJRctifiable_realGraph_of_definable
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b C : ℝ} (hab : a < b) (hfC : ∀ t ∈ Ioo a b, |f t| ≤ C) :
    IsHJRctifiable (realGraph f (Ioo a b)) 1 := by
  classical
  obtain ⟨F, hF, hregular⟩ := exists_breakpoints S hf hab
  apply isHJRctifiable_realGraph_of_breakpoint_pieces F hab hF
  intro x y hax hxy hyb havoid
  have hbound : ∀ t ∈ Ioo x y, |f t| ≤ C := by
    intro t ht
    exact hfC t ⟨hax.trans_lt ht.1, ht.2.trans_le hyb⟩
  have hreg := (hregular x y hax hxy hyb havoid).2
  rcases hreg with hconst | hmono | hanti
  · apply OneDim.IsJRectifiable.isHJRctifiable
    apply isJRectifiable_realGraph_mono (C := C) _ hbound
    intro u hu v hv huv
    exact le_of_eq (hconst u hu v hv)
  · exact OneDim.IsJRectifiable.isHJRctifiable
      (isJRectifiable_realGraph_mono hmono.monotoneOn hbound)
  · exact OneDim.IsJRectifiable.isHJRctifiable
      (isJRectifiable_realGraph_anti hanti.antitoneOn hbound)

/-- Boundedness of a real graph gives a uniform absolute bound on its values. -/
lemma exists_abs_bound_of_realGraph_isBounded {f : ℝ → ℝ} {I : Set ℝ}
    (hbdd : Bornology.IsBounded (realGraph f I)) :
    ∃ C : ℝ, ∀ t ∈ I, |f t| ≤ C := by
  have heval : LipschitzWith 1 (fun p : Space 2 => p 1) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa using dist_le_pi_dist p q (1 : Fin 2)
  have hval : Bornology.IsBounded (f '' I) := by
    have hb := heval.isBounded_image hbdd
    have himage : (fun p : Space 2 => p 1) '' realGraph f I = f '' I := by
      ext y
      constructor
      · rintro ⟨p, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨![t, f t], ⟨t, ht, rfl⟩, by simp⟩
    rwa [himage] at hb
  rcases hval.bddAbove with ⟨u, hu⟩
  rcases hval.bddBelow with ⟨l, hl⟩
  refine ⟨max u (-l), fun t ht => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hlow : l ≤ f t := hl ⟨t, ht, rfl⟩
    have hmax : -l ≤ max u (-l) := le_max_right _ _
    linarith
  · exact (hu ⟨t, ht, rfl⟩).trans (le_max_left _ _)

/-- Natural bounded-graph form of the one-dimensional graph crux. -/
theorem isHJRctifiable_realGraph_bounded
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (hab : a < b)
    (hbdd : Bornology.IsBounded (realGraph f (Ioo a b))) :
    IsHJRctifiable (realGraph f (Ioo a b)) 1 := by
  obtain ⟨C, hfC⟩ := exists_abs_bound_of_realGraph_isBounded hbdd
  exact isHJRctifiable_realGraph_of_definable S hf hab hfC


/-- Bounded open intervals with `EReal` endpoints have real endpoints. -/
lemma exists_real_endpoints_of_bdd {l u : EReal} (hlu : l < u)
    (hAbove : BddAbove {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u})
    (hBelow : BddBelow {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u}) :
    ∃ a b : ℝ, l = (a : EReal) ∧ u = (b : EReal) ∧ a < b := by
  obtain ⟨s, hls, hsu⟩ := EReal.exists_between_coe_real hlu
  have hlTop : l ≠ ⊤ := by
    intro h
    subst l
    simp at hlu
  have huBot : u ≠ ⊥ := by
    intro h
    subst u
    simp at hlu
  have hlBot : l ≠ ⊥ := by
    intro hl
    rcases hBelow with ⟨c, hc⟩
    have hlc : l < (c : EReal) := by rw [hl]; simp
    have hmin : l < min (c : EReal) (s : EReal) := lt_min hlc hls
    obtain ⟨t, hlt, htm⟩ := EReal.exists_between_coe_real hmin
    have htT : t ∈ {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u} :=
      ⟨hlt, htm.trans_le (min_le_right _ _) |>.trans hsu⟩
    have htc : t < c := by
      exact_mod_cast htm.trans_le (min_le_left _ _)
    exact (not_lt_of_ge (hc htT)) htc
  have huTop : u ≠ ⊤ := by
    intro hu
    rcases hAbove with ⟨c, hc⟩
    have hcu : (c : EReal) < u := by rw [hu]; simp
    have hmax : max (c : EReal) (s : EReal) < u := max_lt hcu hsu
    obtain ⟨t, hmt, htu⟩ := EReal.exists_between_coe_real hmax
    have htT : t ∈ {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u} :=
      ⟨hls.trans ((le_max_right _ _).trans_lt hmt), htu⟩
    have hct : c < t := by
      exact_mod_cast (le_max_left _ _).trans_lt hmt
    exact (not_lt_of_ge (hc htT)) hct
  let a : ℝ := l.toReal
  let b : ℝ := u.toReal
  have ha : (a : EReal) = l := EReal.coe_toReal hlTop hlBot
  have hb : (b : EReal) = u := EReal.coe_toReal huTop huBot
  refine ⟨a, b, ha.symm, hb.symm, ?_⟩
  rw [← ha, ← hb] at hlu
  exact_mod_cast hlu


/-- Read the zero extension of a function on `Space 1` as a real function. -/
def scalarExtension (X : Set (Space 1)) (f : Space 1 → ℝ) : ℝ → ℝ :=
  fun t => extendReal X f (fun _ : Fin 1 => t)

lemma graphF_scalarExtension (X : Set (Space 1)) (f : Space 1 → ℝ) :
    graphF (scalarExtension X f) = graphOn (extendReal X f) := by
  have hi (p : Space 2) : init p = (fun _ : Fin 1 => p 0) := by
    funext i
    fin_cases i
    rfl
  ext p
  simp only [graphF, graphOn, Set.mem_ofPred_eq, scalarExtension]
  rw [hi p]
  exact eq_comm

lemma realGraph_scalarExtension (X : Set (Space 1)) (f : Space 1 → ℝ) :
    realGraph (scalarExtension X f) {t : ℝ | (fun _ : Fin 1 => t) ∈ X} =
      {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} := by
  have hi (p : Space 2) : init p = (fun _ : Fin 1 => p 0) := by
    funext i
    fin_cases i
    rfl
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    change init (![t, scalarExtension X f t] : Space 2) ∈ X ∧
      lastCoord (![t, scalarExtension X f t] : Space 2) =
        f (init (![t, scalarExtension X f t] : Space 2))
    rw [hi (![t, scalarExtension X f t] : Space 2)]
    refine ⟨ht, ?_⟩
    change extendReal X f (fun _ : Fin 1 => t) = f (fun _ : Fin 1 => t)
    exact extendReal_of_mem ht
  · intro hp
    have hbase : (fun _ : Fin 1 => p 0) ∈ X := by
      rw [← hi p]
      exact hp.1
    refine ⟨p 0, hbase, ?_⟩
    funext i
    fin_cases i
    · rfl
    · change extendReal X f (fun _ : Fin 1 => p 0) = p 1
      rw [extendReal_of_mem hbase]
      rw [← hi p]
      exact hp.2.symm

/-- Rectifiability of a bounded graph cell over an open `EReal` interval. -/
theorem isHJRctifiable_graph_interval_cell
    (S : OMinStructure) {l u : EReal} {f : Space 1 → ℝ} (hlu : l < u)
    (hdef : S.Definable 2
      {p : Space 2 | init p ∈ {x : Space 1 | l < (x 0 : EReal) ∧ (x 0 : EReal) < u} ∧
        lastCoord p = f (init p)})
    (hbdd : Bornology.IsBounded
      {p : Space 2 | init p ∈ {x : Space 1 | l < (x 0 : EReal) ∧ (x 0 : EReal) < u} ∧
        lastCoord p = f (init p)}) :
    IsHJRctifiable
      {p : Space 2 | init p ∈ {x : Space 1 | l < (x 0 : EReal) ∧ (x 0 : EReal) < u} ∧
        lastCoord p = f (init p)} 1 := by
  let X : Set (Space 1) := {x : Space 1 | l < (x 0 : EReal) ∧ (x 0 : EReal) < u}
  let T : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ X}
  let g : ℝ → ℝ := scalarExtension X f
  have hset : {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} =
      realGraph g T := (realGraph_scalarExtension X f).symm
  change S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} at hdef
  change Bornology.IsBounded {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} at hbdd
  change IsHJRctifiable {p : Space 2 | init p ∈ X ∧ lastCoord p = f (init p)} 1
  rw [hset] at hbdd ⊢
  have hXdef : S.Definable 1 X := IsCell.definable S (IsCell.interval l u hlu)
  have hfon : DRealOn S 1 X f := (dRealOn_iff (S := S)).mpr hdef
  have hgOn : S.Definable 2 (graphOn (extendReal X f)) :=
    definable_graphOn_extendReal hXdef hfon
  have hgF : S.Definable 2 (graphF g) := by
    change S.Definable 2 (graphF (scalarExtension X f))
    rw [graphF_scalarExtension]
    exact hgOn
  have heval : LipschitzWith 1 (fun p : Space 2 => p 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa using dist_le_pi_dist p q (0 : Fin 2)
  have hbT : Bornology.IsBounded T := by
    have hb := heval.isBounded_image hbdd
    have himage : (fun p : Space 2 => p 0) '' realGraph g T = T := by
      ext t
      constructor
      · rintro ⟨p, ⟨s, hs, rfl⟩, rfl⟩
        exact hs
      · intro ht
        exact ⟨![t, g t], ⟨t, ht, rfl⟩, rfl⟩
    rwa [himage] at hb
  obtain ⟨a, b, ha, hb, hab⟩ := exists_real_endpoints_of_bdd hlu hbT.bddAbove hbT.bddBelow
  have hT : T = Ioo a b := by
    ext t
    change (l < (t : EReal) ∧ (t : EReal) < u) ↔ t ∈ Ioo a b
    rw [ha, hb]
    exact and_congr EReal.coe_lt_coe_iff EReal.coe_lt_coe_iff
  rw [hT] at hbdd ⊢
  exact isHJRctifiable_realGraph_bounded S hgF hab hbdd

/-- Evaluation of the last coordinate as a point of `Space 1`. -/
def lastSpace (p : Space 2) : Space 1 := fun _ => lastCoord p

/-- Reinsert a fixed base point and a real last coordinate. -/
def verticalParam (x : Space 1) (u : Space 1) : Space 2 := snocPt x (u 0)

lemma lipschitz_lastSpace : LipschitzWith 1 lastSpace := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  rw [Subsingleton.elim i 0]
  simpa [lastSpace] using dist_le_pi_dist p q (1 : Fin 2)

lemma lipschitz_verticalParam (x : Space 1) : LipschitzWith 1 (verticalParam x) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change dist (u 0) (v 0) ≤ dist u v
    exact dist_le_pi_dist u v 0
  · simp [verticalParam, snocPt, Fin.val_castSucc, dite_eq_left j.isLt]

/-- Any bounded subset of `Space 2` lying over a fixed base point is exactly
`1`-rectifiable. -/
theorem isJRectifiable_of_init_eq_const {x : Space 1} {C : Set (Space 2)}
    (hbase : ∀ p ∈ C, init p = x) (hbdd : Bornology.IsBounded C) :
    IsJRectifiable C 1 := by
  let B := lastSpace '' C
  refine ⟨B, 1, verticalParam x, lipschitz_lastSpace.isBounded_image hbdd,
    (lipschitz_verticalParam x).lipschitzOnWith, ?_⟩
  ext p
  constructor
  · rintro ⟨u, ⟨q, hq, rfl⟩, rfl⟩
    have heq : verticalParam x (lastSpace q) = q := by
      rw [verticalParam, lastSpace, ← hbase q hq]
      exact snocPt_init_last q
    rwa [heq]
  · intro hp
    have heq : verticalParam x (lastSpace p) = p := by
      rw [verticalParam, lastSpace, ← hbase p hp]
      exact snocPt_init_last p
    exact ⟨lastSpace p, ⟨p, hp, rfl⟩, heq⟩


/-- **One-dimensional cells in the plane are `(H^1,1)`-rectifiable.** -/
theorem isHJRctifiable_cell_two_of_index_one
    (S : OMinStructure) {C : Set (Space 2)}
    (hC : IsCell S 2 C 1) (hbdd : Bornology.IsBounded C) :
    IsHJRctifiable C 1 := by
  cases hC with
  | graph hX hf hdef =>
      cases hX with
      | interval l u hlu =>
          exact isHJRctifiable_graph_interval_cell S hlu hdef hbdd
      | graph hX₀ hf₀ hd₀ => exact (isCell_zero_false S hX₀).elim
      | ivl hX₀ hf₀ hg₀ hfd₀ hgd₀ hfg₀ => exact (isCell_zero_false S hX₀).elim
  | ivl hX hf hg hfd hgd hfg =>
      cases hX with
      | point r =>
          apply OneDim.IsJRectifiable.isHJRctifiable
          apply isJRectifiable_of_init_eq_const (x := fun _ : Fin 1 => r) _ hbdd
          intro p hp
          funext i
          fin_cases i
          exact hp.1
      | graph hX₀ hf₀ hd₀ => exact (isCell_zero_false S hX₀).elim


/-- The point of `Space 1` with all coordinates equal to `t`. -/
def oneReal (t : ℝ) : Space 1 := fun _ => t

/-- A signed sum of coordinates, with the original parameter added. -/
def signedSpeed {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (t : ℝ) : ℝ :=
  t + ∑ i, σ i * γ t i

/-- Inverse parametrization of a curve by `signedSpeed`. -/
def curveParam {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (I : Set ℝ)
    (u : Space 1) : Space n :=
  γ (Function.invFunOn (signedSpeed σ γ) I (u 0))

lemma lipschitz_oneReal : LipschitzWith 1 oneReal := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one, one_mul]
  change dist (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ≤ dist a b
  rw [dist_pi_const]

lemma signedSpeed_sub {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (s t : ℝ) :
    signedSpeed σ γ t - signedSpeed σ γ s =
      (t - s) + ∑ i, (σ i * γ t i - σ i * γ s i) := by
  simp only [signedSpeed, Finset.sum_sub_distrib]
  ring

lemma coord_dist_le_signedSpeed_sub {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {a b : ℝ} {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Ioo a b)) (i : Fin n) :
    dist (γ t i) (γ s i) ≤ signedSpeed σ γ t - signedSpeed σ γ s := by
  have hdiff (j : Fin n) : 0 ≤ σ j * γ t j - σ j * γ s j :=
    sub_nonneg.mpr (hmono j hs ht hst)
  have heq : |γ t i - γ s i| = σ i * γ t i - σ i * γ s i := by
    have hd := hdiff i
    rcases hσ i with hi | hi
    · simp only [hi, one_mul] at hd ⊢
      exact abs_of_nonneg hd
    · simp only [hi, neg_mul, one_mul] at hd ⊢
      rw [abs_of_nonpos (by linarith : γ t i - γ s i ≤ 0)]
      ring
  rw [Real.dist_eq, heq, signedSpeed_sub]
  have hsingle : σ i * γ t i - σ i * γ s i ≤
      ∑ j, (σ j * γ t j - σ j * γ s j) :=
    Finset.single_le_sum (fun j _ => hdiff j) (Finset.mem_univ i)
  have hnn : 0 ≤ t - s := sub_nonneg.mpr hst
  linarith

lemma strictMonoOn_signedSpeed {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {a b : ℝ}
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Ioo a b)) :
    StrictMonoOn (signedSpeed σ γ) (Ioo a b) := by
  intro s hs t ht hst
  rw [← sub_pos, signedSpeed_sub]
  have hsum : 0 ≤ ∑ i, (σ i * γ t i - σ i * γ s i) := by
    apply Finset.sum_nonneg
    intro i hi
    exact sub_nonneg.mpr (hmono i hs ht hst.le)
  linarith

/-- Boundedness of the signed-speed domain. -/
lemma isBounded_signedSpeed_domain {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {a b C : ℝ} (hC : 0 ≤ C) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hγC : ∀ t ∈ Ioo a b, ∀ i, |γ t i| ≤ C) :
    Bornology.IsBounded (oneReal '' (signedSpeed σ γ '' Ioo a b)) := by
  let M : ℝ := max |a| |b|
  let R : ℝ := M + (n : ℝ) * C
  have ht_abs {t : ℝ} (ht : t ∈ Ioo a b) : |t| ≤ M := by
    have ha : |a| ≤ M := le_max_left _ _
    have hb : |b| ≤ M := le_max_right _ _
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith [ht.1, ht.2]
  have hsigned {t : ℝ} (ht : t ∈ Ioo a b) (i : Fin n) : |σ i * γ t i| ≤ C := by
    rcases hσ i with hi | hi <;> simp [hi, hγC t ht i]
  have hsum {t : ℝ} (ht : t ∈ Ioo a b) :
      |∑ i, σ i * γ t i| ≤ (n : ℝ) * C := by
    calc
      |∑ i, σ i * γ t i| ≤ ∑ i, |σ i * γ t i| := by
        simpa using Finset.abs_sum_le_sum_abs (fun i : Fin n => σ i * γ t i) Finset.univ
      _ ≤ ∑ _i : Fin n, C := Finset.sum_le_sum (fun i _ => hsigned ht i)
      _ = (n : ℝ) * C := by simp [nsmul_eq_mul]
  have hgabs {t : ℝ} (ht : t ∈ Ioo a b) : |signedSpeed σ γ t| ≤ R := by
    calc
      |signedSpeed σ γ t| ≤ |t| + |∑ i, σ i * γ t i| := abs_add_le _ _
      _ ≤ M + (n : ℝ) * C := add_le_add (ht_abs ht) (hsum ht)
      _ = R := rfl
  apply lipschitz_oneReal.isBounded_image
  apply (Metric.isBounded_Icc (-R) R).subset
  rintro y ⟨t, ht, rfl⟩
  exact abs_le.mp (hgabs ht)

lemma curveParam_oneReal {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {a b s : ℝ} (hs : s ∈ Ioo a b)
    (hg : StrictMonoOn (signedSpeed σ γ) (Ioo a b)) :
    curveParam σ γ (Ioo a b) (oneReal (signedSpeed σ γ s)) = γ s := by
  have hmem : Function.invFunOn (signedSpeed σ γ) (Ioo a b) (signedSpeed σ γ s) ∈
      Ioo a b := Function.invFunOn_mem ⟨s, hs, rfl⟩
  have heq := Function.invFunOn_eq (f := signedSpeed σ γ) ⟨s, hs, rfl⟩
  have hrs : Function.invFunOn (signedSpeed σ γ) (Ioo a b) (signedSpeed σ γ s) = s :=
    hg.injOn hmem hs heq
  simp only [curveParam, oneReal]
  rw [hrs]

lemma lipschitzOnWith_curveParam {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {a b : ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Ioo a b)) :
    LipschitzOnWith 1 (curveParam σ γ (Ioo a b))
      (oneReal '' (signedSpeed σ γ '' Ioo a b)) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨v, ⟨s, hs, rfl⟩, rfl⟩ w ⟨z, ⟨t, ht, rfl⟩, rfl⟩
  have hg := strictMonoOn_signedSpeed hmono
  simp only [NNReal.coe_one, one_mul]
  rw [curveParam_oneReal hs hg, curveParam_oneReal ht hg]
  have hdist : dist (oneReal (signedSpeed σ γ s)) (oneReal (signedSpeed σ γ t)) =
      dist (signedSpeed σ γ s) (signedSpeed σ γ t) := by
    change dist (fun _ : Fin 1 => signedSpeed σ γ s)
      (fun _ : Fin 1 => signedSpeed σ γ t) = dist (signedSpeed σ γ s) (signedSpeed σ γ t)
    exact dist_pi_const _ _
  rw [hdist]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  rcases le_total s t with hst | hts
  · have hc := coord_dist_le_signedSpeed_sub hs ht hst hσ hmono i
    have hgs : signedSpeed σ γ s ≤ signedSpeed σ γ t := hg.monotoneOn hs ht hst
    rw [Real.dist_eq (signedSpeed σ γ s) (signedSpeed σ γ t),
      abs_of_nonpos (sub_nonpos.mpr hgs)]
    rw [dist_comm (γ s i) (γ t i)]
    simpa only [neg_sub] using hc
  · have hc := coord_dist_le_signedSpeed_sub ht hs hts hσ hmono i
    have hgs : signedSpeed σ γ t ≤ signedSpeed σ γ s := hg.monotoneOn ht hs hts
    rw [Real.dist_eq (signedSpeed σ γ s) (signedSpeed σ γ t),
      abs_of_nonneg (sub_nonneg.mpr hgs)]
    exact hc

lemma curveParam_image {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {a b : ℝ}
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Ioo a b)) :
    curveParam σ γ (Ioo a b) '' (oneReal '' (signedSpeed σ γ '' Ioo a b)) =
      γ '' Ioo a b := by
  have hg := strictMonoOn_signedSpeed hmono
  ext p
  constructor
  · rintro ⟨u, ⟨v, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
    rw [curveParam_oneReal hs hg]
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨oneReal (signedSpeed σ γ s),
      ⟨signedSpeed σ γ s, ⟨s, hs, rfl⟩, rfl⟩, curveParam_oneReal hs hg⟩

/-- A bounded curve with signed-monotone coordinates is exactly `1`-rectifiable. -/
theorem isJRectifiable_curve_of_signed_monotone {n : ℕ}
    {σ : Fin n → ℝ} {γ : ℝ → Space n} {a b C : ℝ}
    (hC : 0 ≤ C) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Ioo a b))
    (hγC : ∀ t ∈ Ioo a b, ∀ i, |γ t i| ≤ C) :
    IsJRectifiable (γ '' Ioo a b) 1 := by
  refine ⟨oneReal '' (signedSpeed σ γ '' Ioo a b), 1, curveParam σ γ (Ioo a b),
    isBounded_signedSpeed_domain hC hσ hγC, lipschitzOnWith_curveParam hσ hmono,
    curveParam_image hmono⟩


/-- Assemble rectifiable curve images on the intervals determined by breakpoints. -/
theorem isHJRctifiable_curve_of_breakpoint_pieces
    {n : ℕ} (F : Finset ℝ) {γ : ℝ → Space n} {a b : ℝ} (hab : a < b)
    (hF : ∀ z ∈ F, a < z ∧ z < b)
    (hpieces : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
      IsHJRctifiable (γ '' Ioo x y) 1) :
    IsHJRctifiable (γ '' Ioo a b) 1 := by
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
          exact ⟨z, hzF, by simp⟩
        have hFRss : FR ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp⟩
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
            IsHJRctifiable (γ '' Ioo x y) 1 := by
          intro x y hax hxy hyz havoid
          apply hpieces x y hax hxy (hyz.trans hzab.2.le)
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hwy.2.trans_le hyz⟩) hwy
        have hpR : ∀ x y : ℝ, z ≤ x → x < y → y ≤ b →
            (∀ w ∈ FR, ¬ (x < w ∧ w < y)) →
            IsHJRctifiable (γ '' Ioo x y) 1 := by
          intro x y hzx hxy hyb havoid
          apply hpieces x y (hzab.1.le.trans hzx) hxy hyb
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hzx.trans_lt hwy.1⟩) hwy
        have hL := ih FL hFLss hzab.1 hFL hpL
        have hR := ih FR hFRss hzab.2 hFR hpR
        have hpoint : IsHJRctifiable (γ '' ({z} : Set ℝ)) 1 := by
          rw [Set.image_singleton]
          exact OneDim.IsJRectifiable.isHJRctifiable
            (isJRectifiable_singleton_one (γ z))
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
        exact OneDim.IsHJRctifiable.union
          (OneDim.IsHJRctifiable.union hL hpoint) hR
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hpieces
        exact hpieces a b le_rfl hab le_rfl (by simp)

/-- A bounded curve with definable coordinates is `(H^1,1)`-rectifiable over a
bounded open interval. -/
theorem isHJRctifiable_curve_of_definable_coordinates
    (S : OMinStructure) {n : ℕ} {γ : ℝ → Space n}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hγC : ∀ t ∈ Ioo a b, ∀ i, |γ t i| ≤ C) :
    IsHJRctifiable (γ '' Ioo a b) 1 := by
  classical
  choose F hF hregular using fun i => exists_breakpoints S (hγdef i) hab
  let G : Finset ℝ := Finset.univ.biUnion F
  have hG : ∀ z ∈ G, a < z ∧ z < b := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
    exact hF i z hzi
  apply isHJRctifiable_curve_of_breakpoint_pieces G hab hG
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
  exact OneDim.IsJRectifiable.isHJRctifiable
    (isJRectifiable_curve_of_signed_monotone hC hσ hmono hbound)

lemma exists_abs_bound_of_curve_isBounded {n : ℕ} {γ : ℝ → Space n} {I : Set ℝ}
    (hbdd : Bornology.IsBounded (γ '' I)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ I, ∀ i, |γ t i| ≤ C := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨t₀, ht₀⟩ := hI
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Space n)).mp hbdd with ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have hmem : γ t₀ ∈ Metric.closedBall 0 C := hC ⟨t₀, ht₀, rfl⟩
    exact dist_nonneg.trans hmem
  refine ⟨C, hC0, fun t ht i => ?_⟩
  have hd : dist (γ t) 0 ≤ C := hC ⟨t, ht, rfl⟩
  have hi := (dist_le_pi_dist (γ t) 0 i).trans hd
  simpa [Real.dist_eq] using hi

/-- Natural bounded-curve form of the one-dimensional rectifiability theorem. -/
theorem isHJRctifiable_curve_bounded
    (S : OMinStructure) {n : ℕ} {γ : ℝ → Space n}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    IsHJRctifiable (γ '' Ioo a b) 1 := by
  obtain ⟨C, hC, hγC⟩ := exists_abs_bound_of_curve_isBounded hbdd
  exact isHJRctifiable_curve_of_definable_coordinates S hγdef hab hC hγC


/-- A definable `Space 1`-valued map on a domain is a definable real function
on the same domain. -/
lemma dRealOn_of_dmapOn_spaceOne {S : OMinStructure} {D : Set (Space 1)}
    {f : Space 1 → Space 1} (hf : DMapOn S D f) :
    DRealOn S 1 D (fun u => f u 0) := by
  rw [DRealOn]
  have hset : {q : Space 2 | fst (m := 1) (n := 1) q ∈ D ∧
        snd (m := 1) (n := 1) q = f (fst (m := 1) (n := 1) q)} =
      {q : Space 2 | init q ∈ D ∧ f (init q) 0 = lastCoord q} := by
    ext q
    constructor
    · rintro ⟨hD, hval⟩
      have h0 := congrFun hval 0
      refine ⟨?_, ?_⟩
      · simpa [fst_eq_init'] using hD
      · simpa [fst_eq_init', snd_eq_last', lastCoord] using h0.symm
    · rintro ⟨hD, hval⟩
      refine ⟨?_, ?_⟩
      · simpa [fst_eq_init'] using hD
      · funext i
        rw [Subsingleton.elim i 0]
        simpa [fst_eq_init', snd_eq_last', lastCoord] using hval.symm
  rw [← hset]
  exact hf

/-- **Every bounded cell of index one is `(H^1,1)`-rectifiable, in any ambient
 dimension.** -/
theorem isHJRctifiable_cell_of_index_one
    (S : OMinStructure) {n : ℕ} {C : Set (Space n)}
    (hC : IsCell S n C 1) (hbdd : Bornology.IsBounded C) :
    IsHJRctifiable C 1 := by
  classical
  obtain ⟨φ, hφ, hmaps, hsurj⟩ := IsCell.exists_dmapOn_chart (S := S) hC
  let D : Set (Space 1) := {v : Space 1 | -1 < v 0 ∧ v 0 < 1}
  let κ : Space 1 → Space 1 := fun v _ => ccKinv (v 0)
  let Φ : Space 1 → Space n := fun v => φ (κ v)
  have hκ : DMapOn S D κ := dmapOn_ccKinv
  have hΦ : DMapOn S D Φ := definableMap_comp S hκ hφ (fun v hv => Set.mem_univ _)
  have hD : S.Definable 1 D := definable_of_DMapOn S hκ
  let f : Fin n → Space 1 → ℝ := fun i v => Φ v i
  let γ : ℝ → Space n := fun t i => scalarExtension D (f i) t
  have hf (i : Fin n) : DMapOn S D (fun v : Space 1 => (fun _ : Fin 1 => f i v)) := by
    exact definableMap_comp S hΦ (dmapOn_coord S i) (fun v hv => Set.mem_univ _)
  have hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)) := by
    intro i
    change S.Definable 2 (graphF (scalarExtension D (f i)))
    rw [graphF_scalarExtension]
    exact definable_graphOn_extendReal hD (dRealOn_of_dmapOn_spaceOne (hf i))
  have hγ_apply {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : γ t = Φ (oneReal t) := by
    funext i
    exact extendReal_of_mem (show oneReal t ∈ D from ht)
  have himage : γ '' Ioo (-1 : ℝ) 1 = C := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hγ_apply ht]
      exact hmaps (κ (oneReal t))
    · intro hp
      obtain ⟨u, rfl⟩ := hsurj p hp
      let t : ℝ := ccK (u 0)
      have ht : t ∈ Ioo (-1 : ℝ) 1 := by simpa [t] using ccK_mem (u 0)
      refine ⟨t, ht, ?_⟩
      rw [hγ_apply ht]
      change φ (fun _ : Fin 1 => ccKinv (ccK (u 0))) = φ u
      rw [ccKinv_ccK]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
  have hbddγ : Bornology.IsBounded (γ '' Ioo (-1 : ℝ) 1) := by
    rwa [himage]
  have hrect := isHJRctifiable_curve_bounded S hγdef (by norm_num : (-1 : ℝ) < 1) hbddγ
  rwa [himage] at hrect


/-- Nullity passes upwards through Hausdorff dimensions. -/
theorem measure_eq_zero_of_lt {n e j : ℕ} {A : Set (Space n)}
    (hA : H n e A = 0) (hej : e < j) : H n j A = 0 := by
  rw [H_apply]
  rcases MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top hej
    (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) with hzero | htop
  · exact hzero
  · have htop' : H n e A = ⊤ := (H_apply n e A).trans htop
    rw [hA] at htop'
    exact (ENNReal.zero_ne_top htop').elim

/-- A `j`-rectifiable set is null in every larger Hausdorff dimension. -/
theorem IsJRectifiable.higher_measure_eq_zero {n e j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A e) (hej : e < j) : H n j A = 0 := by
  obtain ⟨B, L, f, hBbdd, hf, rfl⟩ := hA
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin e => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let BE : Set (EuclideanSpace ℝ (Fin e)) := eDom.symm '' B
  let fE : EuclideanSpace ℝ (Fin e) → EuclideanSpace ℝ (Fin n) :=
    fun x => eCod.symm (f (eDom x))
  have hmaps : MapsTo eDom BE B := by
    rintro x ⟨b, hb, rfl⟩
    simpa [BE] using hb
  have hfcomp : LipschitzOnWith
      (L * ‖(eDom : EuclideanSpace ℝ (Fin e) →L[ℝ] Space e)‖₊) (f ∘ eDom) BE :=
    hf.comp eDom.lipschitzWith.lipschitzOnWith hmaps
  have hfE : LipschitzOnWith
      (‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
        (L * ‖(eDom : EuclideanSpace ℝ (Fin e) →L[ℝ] Space e)‖₊)) fE BE :=
    eCod.symm.lipschitzWith.comp_lipschitzOnWith hfcomp
  have hdim : dimH (fE '' BE) ≤ (e : ℝ≥0∞) := hfE.dimH_image_le.trans (by
    calc
      dimH BE ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin e))) := dimH_mono (subset_univ _)
      _ = (e : ℝ≥0∞) := by simp [Real.dimH_univ_eq_finrank])
  have hej' : (e : ℝ≥0∞) < (j : ℝ≥0) := by exact_mod_cast hej
  have hraw : (μH[(j : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (fE '' BE) = 0 := by
    apply hausdorffMeasure_of_dimH_lt (d := (j : ℝ≥0))
    exact hdim.trans_lt hej'
  have hnorm : MeasureTheory.Measure.euclideanHausdorffMeasure j (fE '' BE) = 0 := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def, smul_apply, hraw]
    simp
  rw [H_apply]
  have himage : (WithLp.toLp 2 '' (f '' B) : Set (EuclideanSpace ℝ (Fin n))) = fE '' BE := by
    simp only [BE, fE, image_image]
    congr 1
  rw [himage, hnorm]

/-- Higher nullity for `(H^e,e)`-rectifiable sets. -/
theorem IsHJRctifiable.higher_measure_eq_zero {n e j : ℕ} {A : Set (Space n)}
    (hA : IsHJRctifiable A e) (hej : e < j) : H n j A = 0 := by
  obtain ⟨T, hTc, hTrect, hAT, hTA, hfin⟩ := hA
  have hT : H n j (⋃₀ T) = 0 :=
    (measure_sUnion_null_iff hTc).2 fun C hC =>
      OneDim.IsJRectifiable.higher_measure_eq_zero (hTrect C hC) hej
  have hdiff : H n j (A \ ⋃₀ T) = 0 := measure_eq_zero_of_lt hAT hej
  apply measure_mono_null ?_ (measure_union_null hdiff hT)
  intro x hx
  by_cases hxT : x ∈ ⋃₀ T
  · exact Or.inr hxT
  · exact Or.inl ⟨hx, hxT⟩

/-- A null set is rectifiable with the empty covering family. -/
theorem isHJRctifiable_of_measure_eq_zero {n j : ℕ} {A : Set (Space n)}
    (hA : H n j A = 0) : IsHJRctifiable A j := by
  refine ⟨∅, Set.countable_empty, ?_, ?_, ?_, ?_⟩
  · intro B hB
    simp at hB
  · simpa using hA
  · simp
  · simp [hA]

/-- Finite `sUnion` assembly of rectifiable sets. -/
theorem isHJRctifiable_sUnion_finset {n j : ℕ} (D : Finset (Set (Space n)))
    (hD : ∀ A ∈ D, IsHJRctifiable A j) : IsHJRctifiable (⋃₀ (D : Set (Set (Space n)))) j := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      simpa using isHJRctifiable_of_measure_eq_zero (n := n) (j := j)
        (A := (∅ : Set (Space n))) (measure_empty (μ := H n j))
  | @insert A D hAD ih =>
      rw [Finset.coe_insert, sUnion_insert]
      exact OneDim.IsHJRctifiable.union (hD A (Finset.mem_insert_self A D))
        (ih fun B hB => hD B (Finset.mem_insert_of_mem hB))

/-- A cell of index zero has at most one point. -/
theorem IsCell.subsingleton_of_index_eq_zero {S : OMinStructure}
    {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) (hd : d = 0) : C.Subsingleton := by
  induction hC with
  | point r =>
      intro x hx y hy
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact hx.trans hy.symm
  | interval a b hab => omega
  | @graph m X k f hX hf hdef ih =>
      intro p hp q hq
      have hinit : init p = init q := ih hd hp.1 hq.1
      funext i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · change lastCoord p = lastCoord q
        rw [hp.2, hq.2, hinit]
      · change init p l = init q l
        rw [hinit]
  | ivl hX hf hg hfd hgd hfg ih => omega

theorem IsCell.subsingleton_of_index_zero {S : OMinStructure}
    {n : ℕ} {C : Set (Space n)} (hC : IsCell S n C 0) : C.Subsingleton :=
  IsCell.subsingleton_of_index_eq_zero hC rfl

/-- A singleton is `0`-rectifiable. -/
theorem isJRectifiable_singleton_zero {n : ℕ} (p : Space n) :
    IsJRectifiable ({p} : Set (Space n)) 0 := by
  refine ⟨{0}, 0, fun _ => p, Bornology.isBounded_singleton,
    (LipschitzWith.const p).lipschitzOnWith, by simp⟩

/-- Index-zero cells are singletons, hence null in every positive Hausdorff dimension. -/
theorem IsCell.measure_eq_zero_of_index_zero {S : OMinStructure}
    {n j : ℕ} {C : Set (Space n)} (hC : IsCell S n C 0) (hj : 0 < j) : H n j C = 0 := by
  obtain ⟨p, hp⟩ := IsCell.nonempty hC
  have hsub := IsCell.subsingleton_of_index_zero hC
  have hCp : C = {p} := by
    ext x
    simp only [mem_singleton_iff]
    exact ⟨fun hx => hsub hx hp, fun hx => hx ▸ hp⟩
  rw [hCp]
  exact OneDim.IsJRectifiable.higher_measure_eq_zero (isJRectifiable_singleton_zero p) hj

/-- Bounded definable sets of dimension one are null in every higher dimension. -/
theorem measure_eq_zero_of_dim_eq_one
    (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (1 : WithBot ℕ)) {j : ℕ} (hj : 1 < j) (hjn : j ≤ n) :
    H n j A = 0 := by
  classical
  have hn : 0 < n := by omega
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hdef
  let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
  have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
    apply Subset.antisymm
    · intro x hxA
      obtain ⟨C, hCD, hxC⟩ := hDcover x
      have hCA : C ⊆ A := by
        rcases hDadapted C hCD with hCA | hdisj
        · exact hCA
        · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
      exact ⟨C, by simp [E, hCD, hCA], hxC⟩
    · intro x hx
      obtain ⟨C, hCE, hxC⟩ := hx
      exact ((Finset.mem_filter.1 hCE).2) hxC
  rw [hAE]
  apply (measure_sUnion_null_iff E.countable_toSet).2
  intro C hCE
  have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
  obtain ⟨e, hC⟩ := hDcell C hdata.1
  have he : e ≤ 1 := by
    have h := (le_dim_of_cell hC hdata.2).trans_eq hdim
    exact_mod_cast h
  by_cases he1 : e = 1
  · subst e
    exact OneDim.IsHJRctifiable.higher_measure_eq_zero
      (isHJRctifiable_cell_of_index_one S hC (hbdd.subset hdata.2)) hj
  · have he0 : e = 0 := by omega
    subst e
    exact IsCell.measure_eq_zero_of_index_zero hC (by omega)

/-- **Proposition 5.6 in dimension one, without Pila--Wilkie.** -/
theorem proposition_5_6_dimension_one
    (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (1 : WithBot ℕ)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ n → IsHJRctifiable A j := by
  classical
  intro j h1j hjn
  rcases h1j.eq_or_lt with hj | hj
  · subst j
    have hn : 0 < n := by omega
    obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
      theorem36Hypothesis_unconditional (S := S) n hn A hdef
    let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
    have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
      apply Subset.antisymm
      · intro x hxA
        obtain ⟨C, hCD, hxC⟩ := hDcover x
        have hCA : C ⊆ A := by
          rcases hDadapted C hCD with hCA | hdisj
          · exact hCA
          · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
        exact ⟨C, by simp [E, hCD, hCA], hxC⟩
      · intro x hx
        obtain ⟨C, hCE, hxC⟩ := hx
        exact ((Finset.mem_filter.1 hCE).2) hxC
    rw [hAE]
    apply isHJRctifiable_sUnion_finset
    intro C hCE
    have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
    obtain ⟨e, hC⟩ := hDcell C hdata.1
    have he : e ≤ 1 := by
      have h := (le_dim_of_cell hC hdata.2).trans_eq hdim
      exact_mod_cast h
    have hCbdd : Bornology.IsBounded C := hbdd.subset hdata.2
    by_cases he1 : e = 1
    · subst e
      exact isHJRctifiable_cell_of_index_one S hC hCbdd
    · have he0 : e = 0 := by omega
      subst e
      exact isHJRctifiable_of_measure_eq_zero
        (IsCell.measure_eq_zero_of_index_zero hC (by omega))
  · exact isHJRctifiable_of_measure_eq_zero
      (measure_eq_zero_of_dim_eq_one S hdef hbdd hdim hj hjn)

end
end OneDim
end CountingOMinimal

#print axioms CountingOMinimal.OneDim.IsJRectifiable.measure_ne_top
#print axioms CountingOMinimal.OneDim.IsJRectifiable.isHJRctifiable

#print axioms CountingOMinimal.OneDim.isJRectifiable_realGraph_mono
#print axioms CountingOMinimal.OneDim.isJRectifiable_realGraph_anti
#print axioms CountingOMinimal.OneDim.IsHJRctifiable.union

#print axioms CountingOMinimal.OneDim.isHJRctifiable_realGraph_of_breakpoint_pieces

#print axioms CountingOMinimal.OneDim.isHJRctifiable_realGraph_of_definable
#print axioms CountingOMinimal.OneDim.exists_abs_bound_of_realGraph_isBounded
#print axioms CountingOMinimal.OneDim.isHJRctifiable_realGraph_bounded

#print axioms CountingOMinimal.OneDim.exists_real_endpoints_of_bdd

#print axioms CountingOMinimal.OneDim.isHJRctifiable_graph_interval_cell
#print axioms CountingOMinimal.OneDim.isJRectifiable_of_init_eq_const

#print axioms CountingOMinimal.OneDim.isHJRctifiable_cell_two_of_index_one

#print axioms CountingOMinimal.OneDim.isJRectifiable_curve_of_signed_monotone

#print axioms CountingOMinimal.OneDim.isHJRctifiable_curve_of_definable_coordinates
#print axioms CountingOMinimal.OneDim.isHJRctifiable_curve_bounded

#print axioms CountingOMinimal.OneDim.isHJRctifiable_cell_of_index_one

#print axioms CountingOMinimal.OneDim.measure_eq_zero_of_dim_eq_one
#print axioms CountingOMinimal.OneDim.proposition_5_6_dimension_one
