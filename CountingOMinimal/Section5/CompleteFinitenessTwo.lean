/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Proposition 5.6 in dimension two — unconditional, in every ambient dimension

Paper: Barroero–Widmer, IMRN 2014, §5, Proposition 5.6.

The last missing input of `Section5/CurvedBaseReduction.lean` is
`C1FullCellVectorImageTwoExactMeasureFinite S`: finite `H²` for the image of a full-index planar cell
under a `C¹`-definable map into any `Space m`.  This file proves it, and hence the whole of `d = 2`:

* `SingularNullity.c1FullCellVectorImageTwoExactMeasureFinite` — that input, for every structure;
* `SingularNullity.boundedCellTwoExactMeasureFinite` — every bounded 2-cell has finite `H²`;
* `SingularNullity.H_ne_top_of_dim_eq_two` — the finiteness clause for every bounded definable set of
  dimension two;
* **`SingularNullity.proposition_5_6_dimension_two`** — Proposition 5.6 at `d = 2` for **every**
  o-minimal structure and **every** ambient dimension `n`: `(H^j,j)`-rectifiable for all `2 ≤ j ≤ n`.

The argument, which is the one real geometric idea left for `d = 2`:

* on the **rank-two locus** (`ImmersionFiniteness.H_image_ne_top_of_rank_two`) some `2 × 2` minor is
  non-zero, so finitely many maximal-minor charts cover it; each chart is finite-sheeted (fibres are
  intersections with parallel affine planes, uniformly bounded in number by the unconditional fibre
  bound `hasUniformFiniteness_all_unconditional`), so the image is a finite union of graphs over a
  measurable base with bounded derivative, and `Section5/AreaFiniteness.lean` applies.  Note this is
  where the Joukowski obstruction is respected: finiteness of the *sheets*, not global injectivity of a
  minor.
* on the **singular locus** (rank `≤ 1`, i.e. both minors vanish) the image is `H²`-null
  (`H_singularMinorRegion_null`), by the rank theorem — first-height charts for the rank-one points
  plus rational horizontal-slice nullity, and `H_image_eq_zero_of_hasFDerivAt_zero`
  (`Section5/ZeroDerivativeNull.lean`) for the zero-derivative points.

Also included: `isJRectifiableModuloNull_definable_image_cell_noContinuity`, and the nullity machinery
`H_image_eq_zero_of_coordPartial_one_eq_zero`, `H_image_firstHeight_singular_null`,
`H_singularChartRegion_null`, `H_singularMinorRegion_null_of_dmapOn`, `singularVectorImageNullAtTwo`,
plus the rank-two region's definability (`definable_dominantMinorRegion`).

With `Section5/DimensionOne.lean` (`d = 1`, every `n`) this gives Proposition 5.6 unconditionally for
`d ≤ 2` in every ambient dimension.  For `d ≥ 3` the graph case `(G)` of
`Section5/GraphBandAssembly.lean` is still open.

Provenance: swarm `smxg3lrvs`, member m6; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section6.VectorJacobianAtlas
import CountingOMinimal.Section5.InjectiveLayers
import CountingOMinimal.Section5.GeneralGraphFiniteness

namespace CountingOMinimal
namespace ImmersionFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators
open FinitenessTwo VectorJacobianAtlas MCellGeneral DefinableFDeriv

noncomputable section

/-- The determinant of the planar derivative of two output coordinates. -/
def scalarMinor {m : ℕ} (G : Plane → Space m) (a b : Fin m) (p : Plane) : ℝ :=
  coordPartial (fun q => G q a) p 0 * coordPartial (fun q => G q b) p 1 -
    coordPartial (fun q => G q a) p 1 * coordPartial (fun q => G q b) p 0

lemma coordPartial_zero (f : Space 2 → ℝ) (p : Plane) :
    coordPartial f p 0 = (fderiv ℝ f p) ![1, 0] := by
  unfold coordPartial
  apply congrArg
  funext i
  fin_cases i <;> simp [coordDir]

lemma coordPartial_one (f : Space 2 → ℝ) (p : Plane) :
    coordPartial f p 1 = (fderiv ℝ f p) ![0, 1] := by
  unfold coordPartial
  apply congrArg
  funext i
  fin_cases i <;> simp [coordDir]

lemma scalarMinor_eq {m : ℕ} (G : Plane → Space m) (a b : Fin m) (p : Plane) :
    scalarMinor G a b p =
      (fderiv ℝ (fun q => G q a) p) ![1, 0] *
        (fderiv ℝ (fun q => G q b) p) ![0, 1] -
      (fderiv ℝ (fun q => G q a) p) ![0, 1] *
        (fderiv ℝ (fun q => G q b) p) ![1, 0] := by
  simp only [scalarMinor, coordPartial_zero, coordPartial_one]

/-- Definability of products of scalar functions with definable graphs. -/
lemma definable_graphOn_mul' {S : OMinStructure} {n : ℕ} {f g : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (hg : S.Definable (n + 1) (graphOn g)) :
    S.Definable (n + 1) (graphOn (fun x => f x * g x)) := by
  have hG : S.Definable 3 {q : Space 3 | q 0 * q 1 = q 2} := by
    have h := S.semialgebraic 3 (IsSemialgebraic.zero
      (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ))
    convert h using 2
    ext p
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    constructor <;> intro hp <;> linarith
  have hφ := definable_graphOf_pair hf hg
  have h := definable_substitution (S := S) (d := n) (n := 2) hG hφ
  convert h using 2
  ext p
  simp only [mem_ofPred_eq, graphOn]
  rw [snocPt_two_two, snocPt_two_zero, snocPt_two_one, pair_one_zero, pair_one_one,
    fst_eq_init']

lemma definable_graphOn_sub' {S : OMinStructure} {n : ℕ} {f g : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (hg : S.Definable (n + 1) (graphOn g)) :
    S.Definable (n + 1) (graphOn (fun x => f x - g x)) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using
    definable_graphOn_add hf (definable_graphOn_const_mul (S := S) (-1) hg)

lemma definable_graphOn_scalarMinor (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} (hG : S.Definable (2 + m) (graphOf G)) (a b : Fin m) :
    S.Definable 3 (graphOn (scalarMinor G a b)) := by
  apply definable_graphOn_sub'
  · apply definable_graphOn_mul'
    · simpa only [fderivCoord_eq_coordPartial] using
        definable_fderivCoord_apply_graph S (definable_graphOn_coordinate S hG a) 0
    · simpa only [fderivCoord_eq_coordPartial] using
        definable_fderivCoord_apply_graph S (definable_graphOn_coordinate S hG b) 1
  · apply definable_graphOn_mul'
    · simpa only [fderivCoord_eq_coordPartial] using
        definable_fderivCoord_apply_graph S (definable_graphOn_coordinate S hG a) 1
    · simpa only [fderivCoord_eq_coordPartial] using
        definable_fderivCoord_apply_graph S (definable_graphOn_coordinate S hG b) 0

lemma continuousOn_scalarMinor {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    (hB : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (a b : Fin m) :
    ContinuousOn (scalarMinor G a b) B := by
  apply ContinuousOn.sub
  · exact (continuousOn_coordPartial hB (contDiffOn_pi.mp hG a) 0).mul
      (continuousOn_coordPartial hB (contDiffOn_pi.mp hG b) 1)
  · exact (continuousOn_coordPartial hB (contDiffOn_pi.mp hG a) 1).mul
      (continuousOn_coordPartial hB (contDiffOn_pi.mp hG b) 0)

/-- The open subset on which the `(a,b)` minor is nonsingular. -/
def nonsingularRegion {m : ℕ} (G : Plane → Space m) (B : Set Plane)
    (a b : Fin m) : Set Plane := B ∩ {p | 0 < scalarMinor G a b p ^ 2}

lemma mem_nonsingularRegion {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    {a b : Fin m} {p : Plane} :
    p ∈ nonsingularRegion G B a b ↔ p ∈ B ∧ scalarMinor G a b p ≠ 0 := by
  simp only [nonsingularRegion, mem_inter_iff, mem_ofPred_eq, sq_pos_iff]

lemma isOpen_nonsingularRegion {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    (hB : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (a b : Fin m) :
    IsOpen (nonsingularRegion G B a b) := by
  exact isOpen_inter_const_lt hB ((continuousOn_scalarMinor hB hG a b).pow 2) 0

/-- A patch on which one nonzero minor majorizes every minor, in squared form. -/
def dominantMinorRegion {m : ℕ} (G : Plane → Space m) (B : Set Plane)
    (a b : Fin m) : Set Plane :=
  nonsingularRegion G B a b ∩
    {p | ∀ c d, scalarMinor G c d p ^ 2 ≤ scalarMinor G a b p ^ 2}

lemma mem_dominantMinorRegion {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    {a b : Fin m} {p : Plane} :
    p ∈ dominantMinorRegion G B a b ↔
      p ∈ B ∧ scalarMinor G a b p ≠ 0 ∧
        ∀ c d, |scalarMinor G c d p| ≤ |scalarMinor G a b p| := by
  change ((p ∈ B ∧ 0 < scalarMinor G a b p ^ 2) ∧
      ∀ c d, scalarMinor G c d p ^ 2 ≤ scalarMinor G a b p ^ 2) ↔ _
  rw [sq_pos_iff]
  constructor
  · rintro ⟨⟨hpB, hne⟩, hmax⟩
    exact ⟨hpB, hne, fun c d => sq_le_sq.mp (hmax c d)⟩
  · rintro ⟨hpB, hne, hmax⟩
    exact ⟨⟨hpB, hne⟩, fun c d => sq_le_sq.mpr (hmax c d)⟩

lemma subset_nonsingular_of_dominant {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    (a b : Fin m) : dominantMinorRegion G B a b ⊆ nonsingularRegion G B a b :=
  inter_subset_left

lemma definable_dominantMinorRegion (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hG : S.Definable (2 + m) (graphOf G)) (a b : Fin m) :
    S.Definable 2 (dominantMinorRegion G B a b) := by
  have hsq (c d : Fin m) : S.Definable 3 (graphOn (fun p => scalarMinor G c d p ^ 2)) := by
    simpa only [pow_two] using definable_graphOn_mul'
      (definable_graphOn_scalarMinor S hG c d) (definable_graphOn_scalarMinor S hG c d)
  have hnon : S.Definable 2 {p | 0 < scalarMinor G a b p ^ 2} := by
    exact PlanarGraphAssembly.definable_zero_lt_of_graphOn (hsq a b)
  have hnonreg : S.Definable 2 (nonsingularRegion G B a b) := by
    exact lemma_3_1_i_proof S hB hnon
  apply lemma_3_1_i_proof S hnonreg
  rw [show {p | ∀ c d, scalarMinor G c d p ^ 2 ≤ scalarMinor G a b p ^ 2} =
    ⋂ c, ⋂ d, {p | scalarMinor G c d p ^ 2 ≤ scalarMinor G a b p ^ 2} from by
      ext p
      change (∀ c d, scalarMinor G c d p ^ 2 ≤ scalarMinor G a b p ^ 2) ↔ _
      constructor
      · intro h
        exact mem_iInter.mpr fun c => mem_iInter.mpr fun d => h c d
      · intro h c d
        exact mem_iInter.mp (mem_iInter.mp h c) d]
  apply definable_setOf_forall S
  intro c
  apply definable_setOf_forall S
  intro d
  have hdiff : S.Definable 3 (graphOn (fun p =>
      scalarMinor G a b p ^ 2 - scalarMinor G c d p ^ 2)) :=
    definable_graphOn_sub' (hsq a b) (hsq c d)
  have hneg := S.definable_compl 2 (PlanarGraphAssembly.definable_lt_zero_of_graphOn hdiff)
  convert hneg using 2
  ext p
  change scalarMinor G c d p ^ 2 ≤ scalarMinor G a b p ^ 2 ↔
    ¬(scalarMinor G a b p ^ 2 - scalarMinor G c d p ^ 2 < 0)
  constructor
  · intro h hn
    linarith
  · intro h
    have h' : 0 ≤ scalarMinor G a b p ^ 2 - scalarMinor G c d p ^ 2 := not_lt.mp h
    linarith

lemma exists_mem_dominantMinorRegion {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    {p : Plane} (hp : p ∈ B) (hrank : ∃ a b, scalarMinor G a b p ≠ 0) :
    ∃ a b, p ∈ dominantMinorRegion G B a b := by
  classical
  obtain ⟨c, d, hcd⟩ := hrank
  have huniv : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := ⟨(c, d), Finset.mem_univ _⟩
  obtain ⟨⟨a, b⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun z : Fin m × Fin m => scalarMinor G z.1 z.2 p ^ 2) huniv
  have hmax' (e f : Fin m) : scalarMinor G e f p ^ 2 ≤ scalarMinor G a b p ^ 2 :=
    hmax (e, f) (Finset.mem_univ _)
  have hpos : 0 < scalarMinor G a b p ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hcd) (hmax' c d)
  exact ⟨a, b, mem_dominantMinorRegion.mpr
    ⟨hp, (sq_pos_iff.mp hpos), fun e f => sq_le_sq.mp (hmax' e f)⟩⟩

/-- The determinant of the explicit two-by-two continuous linear map. -/
lemma det_mat (a b c d : ℝ) : (mat a b c d).det = a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
  rw [show LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
    (mat a b c d).toLinearMap = !![a,b;c,d] from by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, mat, row]]
  exact Matrix.det_fin_two_of a b c d

lemma dmapOn_coordinatePair (S : OMinStructure) {m : ℕ} {G : Plane → Space m}
    (hG : S.Definable (2 + m) (graphOf G)) (a b : Fin m) :
    DMapOn S univ (coordinatePair G a b) := by
  apply dmapOn_univ_of_graphOf
  have h := definable_graphOf_pair (definable_graphOn_coordinate S hG a)
    (definable_graphOn_coordinate S hG b)
  convert h using 2
  ext p i
  fin_cases i <;> simp [coordinatePair]

lemma contDiffOn_coordinatePair {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    (hG : ContDiffOn ℝ 1 G B) (a b : Fin m) :
    ContDiffOn ℝ 1 (coordinatePair G a b) B := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact contDiffOn_pi.mp hG a
  · exact contDiffOn_pi.mp hG b

lemma fderiv_coordinatePair_det {m : ℕ} {G : Plane → Space m} {p : Plane}
    {a b : Fin m} (ha : DifferentiableAt ℝ (fun q => G q a) p)
    (hb : DifferentiableAt ℝ (fun q => G q b) p) :
    (fderiv ℝ (coordinatePair G a b) p).det = scalarMinor G a b p := by
  rw [(hasFDerivAt_coordinatePair ha hb).fderiv, det_mat, scalarMinor_eq]

lemma lipschitzWith_outputPair {m : ℕ} (a b : Fin m) :
    LipschitzWith 1 (fun p : Space m => (![p a, p b] : Plane)) := by
  apply LipschitzWith.mk_one
  intro p q
  rw [dist_pi_le_iff (by positivity : (0 : ℝ) ≤ dist p q)]
  intro i
  fin_cases i
  · exact dist_le_pi_dist p q a
  · exact dist_le_pi_dist p q b

lemma bounded_coordinatePair_image {m : ℕ} {G : Plane → Space m} {C : Set Plane}
    (a b : Fin m) (hbdd : Bornology.IsBounded (G '' C)) :
    Bornology.IsBounded (coordinatePair G a b '' C) := by
  have h := (lipschitzWith_outputPair a b).isBounded_image hbdd
  convert h using 2
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨G p, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

lemma exists_layers_dominantMinorRegion (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hGdef : S.Definable (2 + m) (graphOf G)) (hBopen : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (a b : Fin m) :
    ∃ (N : ℕ) (L : Fin N → Set Plane),
      (∀ i, S.Definable 2 (L i)) ∧
      (∀ i, L i ⊆ dominantMinorRegion G B a b) ∧
      (∀ i, InjOn (coordinatePair G a b) (L i)) ∧
      dominantMinorRegion G B a b ⊆ ⋃ i, L i := by
  apply CoveringInduction.exists_definable_injective_layers_of_det_ne_zero S (by omega)
    (definable_dominantMinorRegion S hB hGdef a b)
    (dmapOn_coordinatePair S hGdef a b) (subset_nonsingular_of_dominant a b)
    (isOpen_nonsingularRegion hBopen hG a b)
  · exact (contDiffOn_coordinatePair hG a b).mono inter_subset_left
  · intro p hp
    have hpB : p ∈ B := hp.1
    have hpa : DifferentiableAt ℝ (fun q => G q a) p :=
      ((contDiffOn_pi.mp hG a).contDiffAt (hBopen.mem_nhds hpB)).differentiableAt one_ne_zero
    have hpb : DifferentiableAt ℝ (fun q => G q b) p :=
      ((contDiffOn_pi.mp hG b).contDiffAt (hBopen.mem_nhds hpB)).differentiableAt one_ne_zero
    rw [fderiv_coordinatePair_det hpa hpb]
    exact (mem_nonsingularRegion.mp hp).2

/-- The inverse-chart argument on one open cell inside an injective layer of a
maximal-minor patch. -/
lemma H_image_open_subset_dominant_of_injOn {m : ℕ} {G : Plane → Space m}
    {B C L : Set Plane} {a b : Fin m} (hCopen : IsOpen C)
    (hG : ContDiffOn ℝ 1 G B) (hbdd : Bornology.IsBounded (G '' B))
    (hCL : C ⊆ L) (hLR : L ⊆ dominantMinorRegion G B a b)
    (hinj : InjOn (coordinatePair G a b) L) :
    H m 2 (G '' C) ≠ ⊤ := by
  have hCB : C ⊆ B := fun p hp => (mem_dominantMinorRegion.mp (hLR (hCL hp))).1
  apply H_image_ne_top_of_coordinatePair_inverse hCopen (hG.mono hCB)
    (bounded_coordinatePair_image a b (hbdd.subset (image_mono hCB))) (hinj.mono hCL)
  · intro p hp
    rw [← scalarMinor_eq]
    exact (mem_dominantMinorRegion.mp (hLR (hCL hp))).2.1
  · intro p hp k
    rw [← scalarMinor_eq G a b p]
    calc
      |(fderiv ℝ (fun q => G q b) p) ![0, 1] *
            (fderiv ℝ (fun q => G q k) p) ![1, 0] -
          (fderiv ℝ (fun q => G q b) p) ![1, 0] *
            (fderiv ℝ (fun q => G q k) p) ![0, 1]| =
          |scalarMinor G k b p| := by
            congr 1
            simp only [scalarMinor, coordPartial_zero, coordPartial_one]
            ring
      _ ≤ |scalarMinor G a b p| :=
        (mem_dominantMinorRegion.mp (hLR (hCL hp))).2.2 k b
      _ ≤ 2 * |scalarMinor G a b p| := by
        nlinarith [abs_nonneg (scalarMinor G a b p)]
  · intro p hp k
    rw [← scalarMinor_eq G a b p]
    calc
      |(fderiv ℝ (fun q => G q a) p) ![0, 1] *
            (fderiv ℝ (fun q => G q k) p) ![1, 0] -
          (fderiv ℝ (fun q => G q a) p) ![1, 0] *
            (fderiv ℝ (fun q => G q k) p) ![0, 1]| =
          |scalarMinor G k a p| := by
            congr 1
            simp only [scalarMinor, coordPartial_zero, coordPartial_one]
            ring
      _ ≤ |scalarMinor G a b p| :=
        (mem_dominantMinorRegion.mp (hLR (hCL hp))).2.2 k a
      _ ≤ 2 * |scalarMinor G a b p| := by
        nlinarith [abs_nonneg (scalarMinor G a b p)]

/-- Definable images of cells are rectifiable modulo null sets.  This is the
landed C1-chart induction without its unused global continuity hypothesis. -/
theorem isJRectifiableModuloNull_definable_image_cell_noContinuity (S : OMinStructure) :
    ∀ e : ℕ, (∀ k : ℕ, 1 ≤ k → k ≤ e → C1RefinedBase S k) →
      ∀ {m n : ℕ} {X : Set (Space m)}, IsCell S m X e →
        ∀ F : Space m → Space n, S.Definable (m + n) (graphOf F) →
          IsJRectifiableModuloNull (F '' X) e := by
  classical
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
      intro hreg m n X hX F hFdef
      by_cases he : e = 0
      · subst e
        obtain ⟨x, hx⟩ := IsCell.nonempty hX
        have hXx : X = {x} := by
          ext y
          simp only [mem_singleton_iff]
          exact ⟨fun hy => IsCell.subsingleton_of_index_zero hX hy hx,
            fun hy => hy ▸ hx⟩
        rw [hXx, image_singleton]
        exact (isHJRctifiable_singleton_zero (F x)).isJRectifiableModuloNull
      · obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hX
        let G : Space e → Space n := F ∘ c.φ
        have hGdef : S.Definable (e + n) (graphOf G) := by
          have hcomp : DMapOn S univ (fun u => F (c.φ u)) :=
            definableMap_comp S (dmapOn_univ_of_graphOf hcdef)
              (dmapOn_univ_of_graphOf hFdef) (fun u _ => mem_univ (c.φ u))
          exact graphOf_of_dmapOn_univ hcomp
        let fs : Finset (Space e → ℝ) :=
          Finset.univ.image (fun i : Fin n => fun u => G u i)
        have hfs : ∀ f ∈ fs, S.Definable (e + 1) (graphOn f) := by
          intro f hf
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
          exact definable_graphOn_coordinate S hGdef i
        obtain ⟨D, ⟨hDcell, hDdisj, hDcover, -⟩, -, hDcont⟩ :=
          hreg e (by omega) le_rfl ∅ fs (univ : Set (Space e)) (by simp) hfs
            (definable_univ S e)
        let E : Finset (Set (Space n)) := D.image (fun B => G '' B)
        have hErect : ∀ A ∈ E, IsJRectifiableModuloNull A e := by
          intro A hA
          change A ∈ E at hA
          obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨k, hB⟩ := hDcell B hBD
          by_cases hke : k = e
          · subst k
            apply CountableJRectification.isJRectifiableModuloNull
            apply countableJRectification_image_of_contDiffOn
              (IsCell.isOpen_of_index_eq hB rfl)
            apply contDiffOn_pi.mpr
            intro i
            exact hDcont B hBD (fun u => G u i) (Finset.mem_image.mpr
              ⟨i, Finset.mem_univ i, rfl⟩)
          · have hlt : k < e := lt_of_le_of_ne hB.index_le hke
            have hkreg : ∀ l : ℕ, 1 ≤ l → l ≤ k → C1RefinedBase S l :=
              fun l hl hlk => hreg l hl (hlk.trans hlt.le)
            have hrec := ih k hlt hkreg hB G hGdef
            exact isJRectifiableModuloNull_of_measure_eq_zero
              (hrec.higher_measure_eq_zero hlt)
        have hFX : F '' X = ⋃₀ (E : Set (Set (Space n))) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨u, rfl⟩ := c.surjOn x hx
            obtain ⟨B, hBD, huB⟩ := hDcover u
            refine ⟨G '' B, ?_, ⟨u, huB, rfl⟩⟩
            change G '' B ∈ E
            exact Finset.mem_image.mpr ⟨B, hBD, rfl⟩
          · intro hy
            obtain ⟨A, hA, hyA⟩ := hy
            change A ∈ E at hA
            obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨u, huB, rfl⟩ := hyA
            exact ⟨c.φ u, c.mapsTo (mem_univ u), rfl⟩
        rw [hFX]
        exact isJRectifiableModuloNull_sUnion_finset E hErect

/-- A definable injective layer of a maximal-minor patch has finite image.
No global continuity hypothesis is needed on the lower-index cells. -/
lemma H_image_injective_layer_dominant_ne_top (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B L : Set Plane} {a b : Fin m}
    (hL : S.Definable 2 L) (hLR : L ⊆ dominantMinorRegion G B a b)
    (hinj : InjOn (coordinatePair G a b) L)
    (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hbdd : Bornology.IsBounded (G '' B)) :
    H m 2 (G '' L) ≠ ⊤ := by
  classical
  obtain ⟨D, hDcell, -, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) 2 (by omega) L hL
  let E : Finset (Set Plane) := D.filter (fun C => C ⊆ L)
  have hfin : H m 2 (⋃ C ∈ (E : Set (Set Plane)), G '' C) ≠ ⊤ := by
    apply measure_biUnion_ne_top E.finite_toSet
    intro C hCE
    have hdata : C ∈ D ∧ C ⊆ L := Finset.mem_filter.mp hCE
    obtain ⟨e, hC⟩ := hDcell C hdata.1
    by_cases he : e = 2
    · subst e
      exact H_image_open_subset_dominant_of_injOn
        (hC.isOpen_of_index_eq rfl) hG hbdd hdata.2 hLR hinj
    · have helt : e < 2 := lt_of_le_of_ne hC.index_le he
      have hrect := isJRectifiableModuloNull_definable_image_cell_noContinuity
        S e (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hC G hGdef
      rw [hrect.higher_measure_eq_zero helt]
      simp
  apply ne_top_of_le_ne_top hfin (measure_mono ?_)
  rintro q ⟨p, hpL, rfl⟩
  obtain ⟨C, hCD, hpC⟩ := hDcover p
  have hCL : C ⊆ L := by
    rcases hDadapted C hCD with hCL | hdisj
    · exact hCL
    · exact False.elim (Set.disjoint_left.mp hdisj hpC hpL)
  simp only [mem_iUnion]
  exact ⟨C, Finset.mem_filter.mpr ⟨hCD, hCL⟩, p, hpC, rfl⟩

/-- Every maximal-minor patch has finite image, for a total continuous
definable map which is C1 on the open base. -/
lemma H_image_dominantMinorRegion_ne_top (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hbdd : Bornology.IsBounded (G '' B)) (a b : Fin m) :
    H m 2 (G '' dominantMinorRegion G B a b) ≠ ⊤ := by
  classical
  obtain ⟨N, L, hLdef, hLR, hinj, hcover⟩ :=
    exists_layers_dominantMinorRegion S hB hGdef hBopen hG a b
  have hfin : H m 2 (⋃ i, G '' L i) ≠ ⊤ := by
    have h := measure_biUnion_ne_top
      (s := (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)))
      (f := fun i => G '' L i) (by exact (Finset.univ : Finset (Fin N)).finite_toSet)
      (fun i _ => H_image_injective_layer_dominant_ne_top S (hLdef i) (hLR i) (hinj i)
        hG hGdef hbdd)
    simpa using h
  apply ne_top_of_le_ne_top hfin (measure_mono ?_)
  rintro q ⟨p, hp, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hp)
  exact mem_iUnion.mpr ⟨i, p, hi, rfl⟩


/-- Bounded definable planar C1 immersions have finite H^2.
No coordinate projection is assumed injective globally: nonsingular definable
finite-to-one peeling supplies the finitely many injective layers. -/
theorem H_image_ne_top_of_rank_two (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hbdd : Bornology.IsBounded (G '' B))
    (hrank : ∀ p ∈ B, ∃ a b, scalarMinor G a b p ≠ 0) :
    H m 2 (G '' B) ≠ ⊤ := by
  classical
  have hfin : H m 2 (⋃ a, ⋃ b, G '' dominantMinorRegion G B a b) ≠ ⊤ := by
    have h := measure_biUnion_ne_top
      (s := (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)))
      (f := fun a => ⋃ b, G '' dominantMinorRegion G B a b)
      (by exact (Finset.univ : Finset (Fin m)).finite_toSet) (fun a _ => by
        have h' := measure_biUnion_ne_top
          (s := (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)))
          (f := fun b => G '' dominantMinorRegion G B a b)
          (by exact (Finset.univ : Finset (Fin m)).finite_toSet)
          (fun b _ => H_image_dominantMinorRegion_ne_top S hB hBopen hG hGdef hbdd a b)
        simpa using h')
    simpa using h
  apply ne_top_of_le_ne_top hfin (measure_mono ?_)
  rintro q ⟨p, hp, rfl⟩
  obtain ⟨a, b, hpR⟩ := exists_mem_dominantMinorRegion hp (hrank p hp)
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, p, hpR, rfl⟩⟩


/-- The rank-two regular locus: some coordinate-pair minor is nonzero. -/
def regularRegion {m : ℕ} (G : Plane → Space m) (B : Set Plane) : Set Plane :=
  ⋃ a, ⋃ b, nonsingularRegion G B a b

lemma mem_regularRegion {m : ℕ} {G : Plane → Space m} {B : Set Plane} {p : Plane} :
    p ∈ regularRegion G B ↔ p ∈ B ∧ ∃ a b, scalarMinor G a b p ≠ 0 := by
  constructor
  · intro hp
    obtain ⟨a, hp⟩ := mem_iUnion.mp hp
    obtain ⟨b, hp⟩ := mem_iUnion.mp hp
    exact ⟨(mem_nonsingularRegion.mp hp).1, a, b, (mem_nonsingularRegion.mp hp).2⟩
  · rintro ⟨hpB, a, b, hab⟩
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_nonsingularRegion.mpr ⟨hpB, hab⟩⟩⟩

lemma regularRegion_subset {m : ℕ} (G : Plane → Space m) (B : Set Plane) :
    regularRegion G B ⊆ B := by
  intro p hp
  exact (mem_regularRegion.mp hp).1

lemma isOpen_regularRegion {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    (hB : IsOpen B) (hG : ContDiffOn ℝ 1 G B) : IsOpen (regularRegion G B) := by
  apply isOpen_iUnion
  intro a
  apply isOpen_iUnion
  intro b
  exact isOpen_nonsingularRegion hB hG a b

lemma definable_nonsingularRegion (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hG : S.Definable (2 + m) (graphOf G)) (a b : Fin m) :
    S.Definable 2 (nonsingularRegion G B a b) := by
  apply lemma_3_1_i_proof S hB
  apply PlanarGraphAssembly.definable_zero_lt_of_graphOn
  simpa only [pow_two] using definable_graphOn_mul'
    (definable_graphOn_scalarMinor S hG a b) (definable_graphOn_scalarMinor S hG a b)

lemma definable_regularRegion (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hG : S.Definable (2 + m) (graphOf G)) : S.Definable 2 (regularRegion G B) := by
  apply definable_iUnion_fintype S
  intro a
  apply definable_iUnion_fintype S
  intro b
  exact definable_nonsingularRegion S hB hG a b

/-- Full C1 finiteness reduced exactly to nullity of the singular image. -/
theorem H_image_ne_top_of_singular_null (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hbdd : Bornology.IsBounded (G '' B))
    (hsing : H m 2 (G '' (B \ regularRegion G B)) = 0) :
    H m 2 (G '' B) ≠ ⊤ := by
  have hreg : H m 2 (G '' regularRegion G B) ≠ ⊤ := by
    apply H_image_ne_top_of_rank_two S (definable_regularRegion S hB hGdef)
      (isOpen_regularRegion hBopen hG) (hG.mono (regularRegion_subset G B)) hGdef
      (hbdd.subset (image_mono (regularRegion_subset G B)))
    intro p hp
    exact (mem_regularRegion.mp hp).2
  apply ne_top_of_le_ne_top (measure_union_ne_top hreg (by rw [hsing]; simp)) (measure_mono ?_)
  rintro q ⟨p, hp, rfl⟩
  by_cases hpR : p ∈ regularRegion G B
  · exact Or.inl ⟨p, hpR, rfl⟩
  · exact Or.inr ⟨p, ⟨hp, hpR⟩, rfl⟩

#print axioms CountingOMinimal.ImmersionFiniteness.H_image_ne_top_of_singular_null

/-- Zero extension of a map defined on `B`. -/
def zeroExtend {m : ℕ} (B : Set Plane) (G : Plane → Space m) : Plane → Space m :=
  piecewiseMap B G 0

lemma zeroExtend_of_mem {m : ℕ} {B : Set Plane} {G : Plane → Space m}
    {p : Plane} (hp : p ∈ B) : zeroExtend B G p = G p := by
  exact piecewiseMap_of_mem hp

lemma dmapOn_zeroExtend (S : OMinStructure) {m : ℕ} {B : Set Plane}
    {G : Plane → Space m} (hB : S.Definable 2 B) (hG : DMapOn S B G) :
    DMapOn S univ (zeroExtend B G) := by
  exact definableMap_piecewise S hG (dmapOn_const S (S.definable_compl 2 hB) 0)

lemma contDiffOn_zeroExtend {m : ℕ} {B : Set Plane} {G : Plane → Space m}
    (hG : ContDiffOn ℝ 1 G B) : ContDiffOn ℝ 1 (zeroExtend B G) B := by
  exact hG.congr (fun _ hp => zeroExtend_of_mem hp)

lemma zeroExtend_image {m : ℕ} (B : Set Plane) (G : Plane → Space m) :
    zeroExtend B G '' B = G '' B := by
  apply image_congr
  intro p hp
  exact zeroExtend_of_mem hp

lemma scalarMinor_zeroExtend {m : ℕ} {B : Set Plane} {G : Plane → Space m}
    (hBopen : IsOpen B) {p : Plane} (hp : p ∈ B) (a b : Fin m) :
    scalarMinor (zeroExtend B G) a b p = scalarMinor G a b p := by
  have he (k : Fin m) : (fun q => zeroExtend B G q k) =ᶠ[nhds p] (fun q => G q k) := by
    filter_upwards [hBopen.mem_nhds hp] with q hq
    rw [zeroExtend_of_mem hq]
  have hd (k : Fin m) : fderiv ℝ (fun q => zeroExtend B G q k) p =
      fderiv ℝ (fun q => G q k) p := (he k).fderiv_eq
  simp only [scalarMinor, coordPartial, hd]

/-- Restricted-map form of the immersion theorem. -/
theorem H_image_ne_top_of_rank_two_of_dmapOn (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (hGdef : DMapOn S B G)
    (hbdd : Bornology.IsBounded (G '' B))
    (hrank : ∀ p ∈ B, ∃ a b, scalarMinor G a b p ≠ 0) :
    H m 2 (G '' B) ≠ ⊤ := by
  rw [← zeroExtend_image B G]
  apply H_image_ne_top_of_rank_two S hB hBopen (contDiffOn_zeroExtend hG)
    (graphOf_of_dmapOn_univ (dmapOn_zeroExtend S hB hGdef))
  · simpa only [zeroExtend_image] using hbdd
  · intro p hp
    obtain ⟨a, b, hab⟩ := hrank p hp
    exact ⟨a, b, by rwa [scalarMinor_zeroExtend hBopen hp]⟩

lemma regularRegion_zeroExtend {m : ℕ} {B : Set Plane} {G : Plane → Space m}
    (hBopen : IsOpen B) : regularRegion (zeroExtend B G) B = regularRegion G B := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpB, a, b, hab⟩ := mem_regularRegion.mp hp
    rw [scalarMinor_zeroExtend hBopen hpB] at hab
    exact mem_regularRegion.mpr ⟨hpB, a, b, hab⟩
  · intro hp
    obtain ⟨hpB, a, b, hab⟩ := mem_regularRegion.mp hp
    exact mem_regularRegion.mpr ⟨hpB, a, b, by rwa [scalarMinor_zeroExtend hBopen hpB]⟩

/-- Singular-null reduction with only on-base definability. -/
theorem H_image_ne_top_of_singular_null_of_dmapOn (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (hGdef : DMapOn S B G)
    (hbdd : Bornology.IsBounded (G '' B))
    (hsing : H m 2 (G '' (B \ regularRegion G B)) = 0) :
    H m 2 (G '' B) ≠ ⊤ := by
  rw [← zeroExtend_image B G]
  apply H_image_ne_top_of_singular_null S hB hBopen (contDiffOn_zeroExtend hG)
    (graphOf_of_dmapOn_univ (dmapOn_zeroExtend S hB hGdef))
  · simpa only [zeroExtend_image] using hbdd
  · rw [regularRegion_zeroExtend hBopen]
    have himage : zeroExtend B G '' (B \ regularRegion G B) =
        G '' (B \ regularRegion G B) := by
      apply image_congr
      intro p hp
      exact zeroExtend_of_mem hp.1
    rwa [himage]

/-- The only remaining dimension-two input on this route: the image of the
locus where every coordinate-pair Jacobian vanishes is H^2-null. -/
def SingularVectorImageNullAtTwo (S : OMinStructure) : Prop :=
  ∀ {m : ℕ} {B : Set Plane} {G : Plane → Space m}, IsCell S 2 B 2 →
    ContDiffOn ℝ 1 G B → DMapOn S B G → Bornology.IsBounded (G '' B) →
      H m 2 (G '' (B \ regularRegion G B)) = 0

/-- The full planar vector-image residual follows from singular nullity. -/
theorem c1FullCellVectorImageTwoExactMeasureFinite_of_singularNull
    (S : OMinStructure) (hsing : SingularVectorImageNullAtTwo S) :
    CurvedBaseReduction.C1FullCellVectorImageTwoExactMeasureFinite S := by
  intro m B G hB hG hGdef hbdd
  exact H_image_ne_top_of_singular_null_of_dmapOn S
    (IsCell.definable S hB) (hB.isOpen_of_index_eq rfl) hG hGdef hbdd
    (hsing hB hG hGdef hbdd)

/-- Proposition 5.6 in dimension two, from the single singular-nullity input. -/
theorem proposition_5_6_dimension_two_of_singularNull
    (S : OMinStructure) (hsing : SingularVectorImageNullAtTwo S)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j :=
  CurvedBaseReduction.proposition_5_6_dimension_two_of_c1FullCellVector S
    (c1FullCellVectorImageTwoExactMeasureFinite_of_singularNull S hsing) hdef hbdd hdim

#print axioms CountingOMinimal.ImmersionFiniteness.H_image_ne_top_of_singular_null_of_dmapOn
#print axioms CountingOMinimal.ImmersionFiniteness.c1FullCellVectorImageTwoExactMeasureFinite_of_singularNull
#print axioms CountingOMinimal.ImmersionFiniteness.proposition_5_6_dimension_two_of_singularNull

#print axioms CountingOMinimal.ImmersionFiniteness.H_image_ne_top_of_rank_two_of_dmapOn
#print axioms CountingOMinimal.ImmersionFiniteness.isJRectifiableModuloNull_definable_image_cell_noContinuity

#print axioms CountingOMinimal.ImmersionFiniteness.H_image_ne_top_of_rank_two
#print axioms CountingOMinimal.ImmersionFiniteness.H_image_dominantMinorRegion_ne_top
#print axioms CountingOMinimal.ImmersionFiniteness.definable_dominantMinorRegion

end
end ImmersionFiniteness
end CountingOMinimal



namespace CountingOMinimal
namespace SingularNullity

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Topology ContDiff BigOperators
open FinitenessTwo VectorJacobianAtlas MCellGeneral DefinableFDeriv

noncomputable section

lemma dmapOn_congr_on' {S : OMinStructure} {d n : ℕ} {D : Set (Space d)}
    {f g : Space d → Space n} (h : DMapOn S D f) (heq : ∀ x ∈ D, f x = g x) :
    DMapOn S D g := by
  have hset : {q : Space (d + n) | fst q ∈ D ∧ snd q = f (fst q)} =
      {q : Space (d + n) | fst q ∈ D ∧ snd q = g (fst q)} := by
    ext q
    by_cases hq : fst q ∈ D
    · simp only [mem_ofPred_eq, hq, true_and, heq _ hq]
    · simp only [mem_ofPred_eq, hq, false_and]
  change S.Definable (d + n) {q : Space (d + n) | fst q ∈ D ∧ snd q = g (fst q)}
  rw [← hset]
  exact h


lemma fderiv_apply_coordDir (j i : Fin 2) (p : Plane) :
    fderiv ℝ (fun q : Plane => q j) p (coordDir i) = if j = i then 1 else 0 := by
  change (fderiv ℝ (ContinuousLinearMap.proj j : Plane →L[ℝ] ℝ) p) (coordDir i) = _
  rw [(ContinuousLinearMap.proj j : Plane →L[ℝ] ℝ).hasFDerivAt.fderiv]
  fin_cases j <;> fin_cases i <;> simp [coordDir]

/-- A region on which one first partial is nonzero. -/
def nonzeroDerivativeRegion {m : ℕ} (G : Plane → Space m) (B : Set Plane)
    (a : Fin m) (i : Fin 2) : Set Plane :=
  B ∩ {p | 0 < coordPartial (fun q => G q a) p i ^ 2}

lemma mem_nonzeroDerivativeRegion {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    {a : Fin m} {i : Fin 2} {p : Plane} :
    p ∈ nonzeroDerivativeRegion G B a i ↔
      p ∈ B ∧ coordPartial (fun q => G q a) p i ≠ 0 := by
  simp only [nonzeroDerivativeRegion, mem_inter_iff, mem_ofPred_eq, sq_pos_iff]

lemma definable_coordPartial_graph (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} (hG : S.Definable (2 + m) (graphOf G))
    (a : Fin m) (i : Fin 2) :
    S.Definable 3 (graphOn (fun p => coordPartial (fun q => G q a) p i)) := by
  simpa only [fderivCoord_eq_coordPartial] using
    definable_fderivCoord_apply_graph S (definable_graphOn_coordinate S hG a) i

lemma definable_nonzeroDerivativeRegion (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hG : S.Definable (2 + m) (graphOf G)) (a : Fin m) (i : Fin 2) :
    S.Definable 2 (nonzeroDerivativeRegion G B a i) := by
  apply lemma_3_1_i_proof S hB
  apply PlanarGraphAssembly.definable_zero_lt_of_graphOn
  simpa only [pow_two] using ImmersionFiniteness.definable_graphOn_mul'
    (definable_coordPartial_graph S hG a i) (definable_coordPartial_graph S hG a i)

lemma isOpen_nonzeroDerivativeRegion {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    (hB : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (a : Fin m) (i : Fin 2) :
    IsOpen (nonzeroDerivativeRegion G B a i) := by
  exact isOpen_inter_const_lt hB
    ((continuousOn_coordPartial hB (contDiffOn_pi.mp hG a) i).pow 2) 0

/-- The other source coordinate in the plane. -/
def otherCoord : Fin 2 → Fin 2 := ![1, 0]

/-- The part where all output first partials vanish. -/
def zeroDerivativeRegion {m : ℕ} (G : Plane → Space m) (B : Set Plane) : Set Plane :=
  B \ ⋃ a, ⋃ i, nonzeroDerivativeRegion G B a i

lemma mem_zeroDerivativeRegion {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    {p : Plane} :
    p ∈ zeroDerivativeRegion G B ↔
      p ∈ B ∧ ∀ a i, coordPartial (fun q => G q a) p i = 0 := by
  constructor
  · intro hp
    refine ⟨hp.1, fun a i => ?_⟩
    by_contra hne
    exact hp.2 (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨i,
      mem_nonzeroDerivativeRegion.mpr ⟨hp.1, hne⟩⟩⟩)
  · rintro ⟨hpB, hz⟩
    refine ⟨hpB, ?_⟩
    intro hn
    obtain ⟨a, hn⟩ := mem_iUnion.mp hn
    obtain ⟨i, hn⟩ := mem_iUnion.mp hn
    exact (mem_nonzeroDerivativeRegion.mp hn).2 (hz a i)

lemma definable_zeroDerivativeRegion (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hG : S.Definable (2 + m) (graphOf G)) : S.Definable 2 (zeroDerivativeRegion G B) := by
  rw [show zeroDerivativeRegion G B = B ∩ (⋃ a, ⋃ i, nonzeroDerivativeRegion G B a i)ᶜ from by
    ext p
    simp only [zeroDerivativeRegion, mem_inter_iff, mem_compl_iff, mem_diff]]
  apply lemma_3_1_i_proof S hB
  apply S.definable_compl
  apply definable_iUnion_fintype S
  intro a
  apply definable_iUnion_fintype S
  intro i
  exact definable_nonzeroDerivativeRegion S hB hG a i

/-- Equality on a vertical segment on which every second-coordinate
partial derivative vanishes. -/
lemma eqOn_vertical_of_coordPartial_one_eq_zero {m : ℕ} {K : Plane → Space m}
    {V : Set Plane} (hVopen : IsOpen V) (hKdiff : DifferentiableOn ℝ K V)
    (hzero : ∀ q ∈ V, ∀ k, coordPartial (fun r => K r k) q 1 = 0)
    {q : Plane} {r : ℝ} {k : Fin m}
    (hseg : ∀ s ∈ uIcc (q 1) r, Function.update q 1 s ∈ V) :
    K q k = K (Function.update q 1 r) k := by
  have hderiv (s : ℝ) (hs : s ∈ uIcc (q 1) r) :
      HasDerivWithinAt (fun u => K (Function.update q 1 u) k) 0 (uIcc (q 1) r) s := by
    have hsV := hseg s hs
    have hKd : HasFDerivAt (fun z => K z k) (fderiv ℝ (fun z => K z k) (Function.update q 1 s))
        (Function.update q 1 s) := by
      exact (((differentiableOn_pi.mp hKdiff k) _ hsV).differentiableAt
        (hVopen.mem_nhds hsV)).hasFDerivAt
    have hc := hKd.comp_hasDerivAt s (hasDerivAt_updateLine_at q 1 s)
    have hz : fderiv ℝ (fun z => K z k) (Function.update q 1 s) (coordDir 1) = 0 :=
      hzero _ hsV k
    rw [hz] at hc
    exact hc.hasDerivWithinAt
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hderiv
    (fun _ _ => by simp) (convex_uIcc (q 1) r) (left_mem_uIcc) (right_mem_uIcc)
  have heq : K (Function.update q 1 r) k - K (Function.update q 1 (q 1)) k = 0 := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa using hle
  rw [Function.update_eq_self] at heq
  exact (sub_eq_zero.mp heq).symm


lemma dependent_of_minor_zero {a₀ a₁ k₀ k₁ v₀ v₁ : ℝ}
    (ha : a₀ ≠ 0 ∨ a₁ ≠ 0) (hminor : a₀ * k₁ - a₁ * k₀ = 0)
    (hv : a₀ * v₀ + a₁ * v₁ = 0) : k₀ * v₀ + k₁ * v₁ = 0 := by
  rcases ha with ha | ha
  · have hz : a₀ * (k₀ * v₀ + k₁ * v₁) = 0 := by
      calc
        a₀ * (k₀ * v₀ + k₁ * v₁) =
            k₀ * (a₀ * v₀ + a₁ * v₁) + (a₀ * k₁ - a₁ * k₀) * v₁ := by ring
        _ = 0 := by rw [hv, hminor]; ring
    exact (mul_eq_zero.mp hz).resolve_left ha
  · have hz : a₁ * (k₀ * v₀ + k₁ * v₁) = 0 := by
      calc
        a₁ * (k₀ * v₀ + k₁ * v₁) =
            k₁ * (a₀ * v₀ + a₁ * v₁) - (a₀ * k₁ - a₁ * k₀) * v₀ := by ring
        _ = 0 := by rw [hv, hminor]; ring
    exact (mul_eq_zero.mp hz).resolve_left ha

/-- The planar map with first output `f` and second output one source coordinate. -/
def firstHeight (f : Plane → ℝ) (j : Fin 2) (p : Plane) : Plane := ![f p, p j]

lemma firstHeight_zero (f : Plane → ℝ) (j : Fin 2) (p : Plane) :
    firstHeight f j p 0 = f p := rfl
lemma firstHeight_one (f : Plane → ℝ) (j : Fin 2) (p : Plane) :
    firstHeight f j p 1 = p j := by
  simp [firstHeight]

lemma contDiffOn_firstHeight {f : Plane → ℝ} {C : Set Plane}
    (hf : ContDiffOn ℝ 1 f C) (j : Fin 2) :
    ContDiffOn ℝ 1 (firstHeight f j) C := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact hf
  · exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) j).contDiffOn

lemma graphOf_firstHeight (S : OMinStructure) {f : Plane → ℝ}
    (hf : S.Definable 3 (graphOn f)) (j : Fin 2) :
    S.Definable 4 (graphOf (firstHeight f j)) := by
  have h := definable_graphOf_pair hf (by simpa using graphOn_of_dmapOn (S := S) (dmapOn_coord S j))
  convert h using 2
  ext p i
  fin_cases i <;> simp [firstHeight]

/-- Parametrization of the horizontal slice at height `r`. -/
def horizontalParam (r : ℝ) (z : Space 1) : Plane :=
  Function.update (Function.update (0 : Plane) 1 r) 0 (z 0)

lemma horizontalParam_zero (r : ℝ) (z : Space 1) : horizontalParam r z 0 = z 0 := by
  simp [horizontalParam]

lemma horizontalParam_one (r : ℝ) (z : Space 1) : horizontalParam r z 1 = r := by
  simp [horizontalParam]

lemma horizontalParam_of_real (q : Plane) (r : ℝ) :
    horizontalParam r (fun _ => q 0) = Function.update q 1 r := by
  funext i
  fin_cases i
  · simp [horizontalParam]
  · simp [horizontalParam]

lemma dmapOn_horizontalParam (S : OMinStructure) (r : ℝ) :
    DMapOn S univ (horizontalParam r) := by
  exact DefinableFDeriv.dmapOn_update_fixed S (Function.update (0 : Plane) 1 r) 0

/-- The parameter domain of the horizontal slice. -/
def horizontalDomain (V : Set Plane) (r : ℝ) : Set (Space 1) :=
  {z | horizontalParam r z ∈ V}

lemma definable_horizontalDomain (S : OMinStructure) {V : Set Plane}
    (hV : S.Definable 2 V) (r : ℝ) : S.Definable 1 (horizontalDomain V r) := by
  have h := definableMap_preimage S (dmapOn_horizontalParam S r) hV
  convert h using 2
  ext z
  simp [horizontalDomain]

lemma dmapOn_horizontalParam_on_domain (S : OMinStructure) {V : Set Plane}
    (hV : S.Definable 2 V) (r : ℝ) :
    DMapOn S (horizontalDomain V r) (horizontalParam r) := by
  exact definableMap_restrict S (definable_horizontalDomain S hV r)
    (dmapOn_horizontalParam S r) (subset_univ _)

/-- The actual horizontal slice in the plane. -/
def horizontalSlice (V : Set Plane) (r : ℝ) : Set Plane :=
  horizontalParam r '' horizontalDomain V r

/-- Definable parametrized slices have null H^2-image under any definable map.
No continuity or boundedness is required. -/
lemma H_horizontalSlice_null (S : OMinStructure) {m : ℕ} {K : Plane → Space m}
    {V : Set Plane} (hV : S.Definable 2 V) (hKdef : DMapOn S V K) (r : ℝ) :
    H m 2 (K '' horizontalSlice V r) = 0 := by
  classical
  let γ : Space 1 → Space m := fun z => K (horizontalParam r z)
  have hγ : DMapOn S (horizontalDomain V r) γ := by
    exact definableMap_comp S (dmapOn_horizontalParam_on_domain S hV r) hKdef
      (fun z hz => hz)
  let γ₀ : Space 1 → Space m := piecewiseMap (horizontalDomain V r) γ 0
  have hγ₀ : DMapOn S univ γ₀ := by
    exact definableMap_piecewise S hγ
      (dmapOn_const S (S.definable_compl 1 (definable_horizontalDomain S hV r)) 0)
  obtain ⟨D, hDcell, -, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) 1 (by omega)
      (horizontalDomain V r) (definable_horizontalDomain S hV r)
  have hnull : H m 2 (⋃ C ∈ (D : Set (Set (Space 1))), γ₀ '' C) = 0 := by
    apply (measure_biUnion_null_iff D.countable_toSet).2
    intro C hCD
    obtain ⟨e, hC⟩ := hDcell C hCD
    have he : e < 2 := by
      have hle := hC.index_le
      omega
    have hrect := ImmersionFiniteness.isJRectifiableModuloNull_definable_image_cell_noContinuity
      S e (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk)
      hC γ₀ (graphOf_of_dmapOn_univ hγ₀)
    exact hrect.higher_measure_eq_zero he
  apply measure_mono_null ?_ hnull
  rintro y ⟨q, hq, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hq
  obtain ⟨C, hCD, hzC⟩ := hDcover z
  have hCdom : C ⊆ horizontalDomain V r := by
    rcases hDadapted C hCD with hCdom | hdisj
    · exact hCdom
    · exact False.elim (Set.disjoint_left.mp hdisj hzC hz)
  refine mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCD, z, hzC, ?_⟩⟩
  rw [show γ₀ z = γ z from piecewiseMap_of_mem (hCdom hzC)]

/-- A definable differentiable map with zero second-coordinate derivative on an
open planar domain has H^2-null image. -/
theorem H_image_eq_zero_of_coordPartial_one_eq_zero (S : OMinStructure)
    {m : ℕ} {K : Plane → Space m} {V : Set Plane}
    (hV : S.Definable 2 V) (hVopen : IsOpen V) (hKdef : DMapOn S V K)
    (hKdiff : DifferentiableOn ℝ K V)
    (hzero : ∀ q ∈ V, ∀ k, coordPartial (fun r => K r k) q 1 = 0) :
    H m 2 (K '' V) = 0 := by
  classical
  apply measure_mono_null (show K '' V ⊆ ⋃ r : ℚ, K '' horizontalSlice V r from ?_)
    (measure_iUnion_null (fun r => H_horizontalSlice_null S hV hKdef (r : ℝ)))
  intro y hy
  obtain ⟨q, hqV, rfl⟩ := hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen q hqV
  obtain ⟨r, hqr, hrε⟩ := exists_rat_btwn (show q 1 < q 1 + ε by linarith)
  have hseg : ∀ s ∈ uIcc (q 1) (r : ℝ), Function.update q 1 s ∈ V := by
    intro s hs
    apply hball
    rw [Metric.mem_ball]
    have hd : dist (Function.update q 1 s) q ≤ |s - q 1| := by
      rw [dist_pi_le_iff (abs_nonneg _)]
      intro i
      fin_cases i
      · simp
      · exact le_of_eq (Real.dist_eq _ _)
    have habs : |(r : ℝ) - q 1| < ε := by
      rw [abs_of_pos (by linarith : 0 < (r : ℝ) - q 1)]
      linarith
    exact lt_of_le_of_lt (hd.trans (Set.abs_sub_left_of_mem_uIcc hs)) habs
  have hrmem : Function.update q 1 (r : ℝ) ∈ V := hseg (r : ℝ) right_mem_uIcc
  have heq : K q = K (Function.update q 1 (r : ℝ)) := by
    funext k
    exact eqOn_vertical_of_coordPartial_one_eq_zero hVopen hKdiff hzero hseg
  rw [heq]
  apply mem_iUnion.mpr
  refine ⟨r, Function.update q 1 (r : ℝ), ?_, rfl⟩
  refine ⟨fun _ => q 0, ?_, horizontalParam_of_real q (r : ℝ)⟩
  change horizontalParam (r : ℝ) (fun _ => q 0) ∈ V
  rwa [horizontalParam_of_real q (r : ℝ)]

#print axioms CountingOMinimal.SingularNullity.H_image_eq_zero_of_coordPartial_one_eq_zero

/-- The all-first-partials-zero image is H^2-null, by cell decomposition and
vertical-slice constancy on every full-index cell. -/
lemma H_zeroDerivativeRegion_null (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G)) :
    H m 2 (G '' zeroDerivativeRegion G B) = 0 := by
  classical
  obtain ⟨D, hDcell, -, hDcover, hDadapted⟩ := theorem36Hypothesis_unconditional
    (S := S) 2 (by omega) (zeroDerivativeRegion G B) (definable_zeroDerivativeRegion S hB hGdef)
  let E : Finset (Set Plane) := D.filter (fun C => C ⊆ zeroDerivativeRegion G B)
  have hnull : H m 2 (⋃ C ∈ (E : Set (Set Plane)), G '' C) = 0 := by
    apply (measure_biUnion_null_iff E.countable_toSet).2
    intro C hCE
    have hdata : C ∈ D ∧ C ⊆ zeroDerivativeRegion G B := Finset.mem_filter.mp hCE
    obtain ⟨e, hC⟩ := hDcell C hdata.1
    by_cases he : e = 2
    · subst e
      have hCopen : IsOpen C := hC.isOpen_of_index_eq rfl
      have hCdef : S.Definable 2 C := IsCell.definable S hC
      have hCsub : C ⊆ B := fun p hp => (mem_zeroDerivativeRegion.mp (hdata.2 hp)).1
      apply H_image_eq_zero_of_coordPartial_one_eq_zero S hCdef hCopen
        (definableMap_restrict S hCdef (dmapOn_univ_of_graphOf hGdef) (subset_univ _))
        (hG.differentiableOn_one.mono hCsub)
      intro p hp k
      exact (mem_zeroDerivativeRegion.mp (hdata.2 hp)).2 k 1
    · have helt : e < 2 := by
        have hle := hC.index_le
        omega
      have hrect := ImmersionFiniteness.isJRectifiableModuloNull_definable_image_cell_noContinuity
        S e (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hC G hGdef
      exact hrect.higher_measure_eq_zero helt
  apply measure_mono_null ?_ hnull
  rintro q ⟨p, hp, rfl⟩
  obtain ⟨C, hCD, hpC⟩ := hDcover p
  have hCsub : C ⊆ zeroDerivativeRegion G B := by
    rcases hDadapted C hCD with hsub | hdisj
    · exact hsub
    · exact False.elim (Set.disjoint_left.mp hdisj hpC hp)
  exact mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hCD, hCsub⟩, p, hpC, rfl⟩⟩

@[simp] lemma coordinatePair_firstHeight (f : Plane → ℝ) (j : Fin 2) :
    coordinatePair (firstHeight f j) 0 1 = firstHeight f j := by
  funext p i
  fin_cases i <;> rfl


lemma fderiv_firstHeight_det_ne_zero {m : ℕ} {G : Plane → Space m}
    {B : Set Plane} (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    {a : Fin m} {i : Fin 2} {p : Plane} (hp : p ∈ nonzeroDerivativeRegion G B a i) :
    (fderiv ℝ (firstHeight (fun q => G q a) (otherCoord i)) p).det ≠ 0 := by
  have hpB := (mem_nonzeroDerivativeRegion.mp hp).1
  have hne := (mem_nonzeroDerivativeRegion.mp hp).2
  have hfa : DifferentiableAt ℝ (fun q => firstHeight (fun r => G r a) (otherCoord i) q 0) p := by
    have h := ((contDiffOn_pi.mp hG a).contDiffAt (hBopen.mem_nhds hpB)).differentiableAt one_ne_zero
    simpa [firstHeight] using h
  have hfb : DifferentiableAt ℝ (fun q => firstHeight (fun r => G r a) (otherCoord i) q 1) p := by
    have hc : ContDiffAt ℝ 1 (fun q : Plane => q (otherCoord i)) p :=
      (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) (otherCoord i)).contDiffAt
    have h := hc.differentiableAt one_ne_zero
    simpa [firstHeight] using h
  have heq := ImmersionFiniteness.fderiv_coordinatePair_det hfa hfb
  rw [coordinatePair_firstHeight] at heq
  rw [heq]
  fin_cases i <;>
    simp [ImmersionFiniteness.scalarMinor, firstHeight, otherCoord, coordPartial,
      fderiv_apply_coordDir] at hne ⊢ <;> assumption

/-- The locus on which every coordinate-pair minor vanishes. -/
def singularMinorRegion {m : ℕ} (G : Plane → Space m) (B : Set Plane) : Set Plane :=
  B \ ImmersionFiniteness.regularRegion G B

lemma mem_singularMinorRegion {m : ℕ} {G : Plane → Space m} {B : Set Plane}
    {p : Plane} : p ∈ singularMinorRegion G B ↔
      p ∈ B ∧ ∀ a b, ImmersionFiniteness.scalarMinor G a b p = 0 := by
  constructor
  · intro hp
    refine ⟨hp.1, fun a b => ?_⟩
    by_contra hne
    exact hp.2 (ImmersionFiniteness.mem_regularRegion.mpr ⟨hp.1, a, b, hne⟩)
  · rintro ⟨hpB, hz⟩
    refine ⟨hpB, ?_⟩
    intro hr
    obtain ⟨-, a, b, hab⟩ := ImmersionFiniteness.mem_regularRegion.mp hr
    exact hab (hz a b)

lemma definable_singularMinorRegion (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hG : S.Definable (2 + m) (graphOf G)) : S.Definable 2 (singularMinorRegion G B) := by
  rw [show singularMinorRegion G B = B ∩ (ImmersionFiniteness.regularRegion G B)ᶜ from by
    ext p
    simp only [singularMinorRegion, mem_inter_iff, mem_compl_iff, mem_diff]]
  exact lemma_3_1_i_proof S hB (S.definable_compl 2
    (ImmersionFiniteness.definable_regularRegion S hB hG))

/-- One singular first-height chart patch. -/
def singularChartRegion {m : ℕ} (G : Plane → Space m) (B : Set Plane)
    (a : Fin m) (i : Fin 2) : Set Plane :=
  singularMinorRegion G B ∩ nonzeroDerivativeRegion G B a i

lemma definable_singularChartRegion (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hG : S.Definable (2 + m) (graphOf G)) (a : Fin m) (i : Fin 2) :
    S.Definable 2 (singularChartRegion G B a i) := by
  exact lemma_3_1_i_proof S (definable_singularMinorRegion S hB hG)
    (definable_nonzeroDerivativeRegion S hB hG a i)

lemma exists_layers_singularChartRegion (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G)) (a : Fin m) (i : Fin 2) :
    ∃ (N : ℕ) (L : Fin N → Set Plane),
      (∀ l, S.Definable 2 (L l)) ∧
      (∀ l, L l ⊆ singularChartRegion G B a i) ∧
      (∀ l, InjOn (firstHeight (fun q => G q a) (otherCoord i)) (L l)) ∧
      singularChartRegion G B a i ⊆ ⋃ l, L l := by
  let f : Plane → ℝ := fun q => G q a
  let P : Plane → Plane := firstHeight f (otherCoord i)
  apply CoveringInduction.exists_definable_injective_layers_of_det_ne_zero S (by omega)
    (definable_singularChartRegion S hB hGdef a i)
    (dmapOn_univ_of_graphOf (graphOf_firstHeight S (definable_graphOn_coordinate S hGdef a)
      (otherCoord i))) inter_subset_right (isOpen_nonzeroDerivativeRegion hBopen hG a i)
  · exact (contDiffOn_firstHeight (contDiffOn_pi.mp hG a) (otherCoord i)).mono
      (fun p hp => (mem_nonzeroDerivativeRegion.mp hp).1)
  · intro p hp
    exact fderiv_firstHeight_det_ne_zero hBopen hG hp

/-- Nullity on an open injective first-height chart when every additional
output has zero Jacobian minor against the chart function. -/
lemma H_image_firstHeight_singular_null (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {f : Plane → ℝ} {C : Set Plane} (j : Fin 2)
    (hC : S.Definable 2 C) (hCopen : IsOpen C) (hG : ContDiffOn ℝ 1 G C)
    (hf : ContDiffOn ℝ 1 f C) (hGdef : S.Definable (2 + m) (graphOf G))
    (hfdef : S.Definable 3 (graphOn f))
    (hinj : InjOn (firstHeight f j) C)
    (hdet : ∀ p ∈ C, (fderiv ℝ (firstHeight f j) p).det ≠ 0)
    (hpartial : ∀ p ∈ C,
      (fderiv ℝ f p) ![1, 0] ≠ 0 ∨ (fderiv ℝ f p) ![0, 1] ≠ 0)
    (hsing : ∀ p ∈ C, ∀ k,
      (fderiv ℝ f p) ![1, 0] * (fderiv ℝ (fun q => G q k) p) ![0, 1] -
        (fderiv ℝ f p) ![0, 1] * (fderiv ℝ (fun q => G q k) p) ![1, 0] = 0) :
    H m 2 (G '' C) = 0 := by
  classical
  let P : Plane → Plane := coordinatePair (firstHeight f j) 0 1
  have hP : P = firstHeight f j := by
    exact coordinatePair_firstHeight f j
  have hPcont : ContDiffOn ℝ 1 P C := by
    rw [hP]
    exact contDiffOn_firstHeight hf j
  have hPdef : S.Definable (2 + 2) (graphOf P) := by
    rw [hP]
    exact graphOf_firstHeight S hfdef j
  have hPinj : InjOn P C := by simpa [hP] using hinj
  have hPdet : ∀ p ∈ C, (fderiv ℝ P p).det ≠ 0 := by simpa [hP] using hdet
  have hPδ : ∀ p ∈ C,
      (fderiv ℝ (fun q => firstHeight f j q 0) p) ![1, 0] *
          (fderiv ℝ (fun q => firstHeight f j q 1) p) ![0, 1] -
        (fderiv ℝ (fun q => firstHeight f j q 0) p) ![0, 1] *
          (fderiv ℝ (fun q => firstHeight f j q 1) p) ![1, 0] ≠ 0 := by
    intro p hp
    rw [← ImmersionFiniteness.scalarMinor_eq]
    have hfa : DifferentiableAt ℝ (fun q => firstHeight f j q 0) p := by
      have h := (hf.contDiffAt (hCopen.mem_nhds hp)).differentiableAt one_ne_zero
      simpa [firstHeight] using h
    have hfb : DifferentiableAt ℝ (fun q => firstHeight f j q 1) p := by
      have hc : ContDiffAt ℝ 1 (fun q : Plane => q j) p :=
        (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) j).contDiffAt
      have h := hc.differentiableAt one_ne_zero
      simpa [firstHeight] using h
    rw [← ImmersionFiniteness.fderiv_coordinatePair_det hfa hfb]
    exact hPdet p hp
  let V : Set Plane := P '' C
  have hVopen : IsOpen V := by
    exact isOpen_image_coordinatePair hCopen hPcont hPδ
  have hVdef : S.Definable 2 V := by
    have h := definableMap_image S hC (dmapOn_univ_of_graphOf hPdef)
    simpa [V] using h
  let K : Plane → Space m := fun q => G (preimageOn P C q)
  have hbij : BijOn P C V := by
    refine ⟨?_, hPinj, ?_⟩
    · intro p hp
      exact ⟨p, hp, rfl⟩
    · intro q hq
      exact hq
  have hinv₀ : DMapOn S V (Function.invFunOn P C) := by
    exact lemma_3_8_iii_invFunOn S (definableMap_restrict S hC
      (dmapOn_univ_of_graphOf hPdef) (subset_univ _)) hbij
  have hinv : DMapOn S V (preimageOn P C) := by
    apply dmapOn_congr_on' hinv₀
    intro q hq
    symm
    apply hPinj (preimageOn_mem hq) (Function.invFunOn_mem hq)
    rw [preimageOn_apply hq, Function.invFunOn_eq hq]
  have hKdef : DMapOn S V K := by
    exact definableMap_comp S hinv (dmapOn_univ_of_graphOf hGdef)
      (fun q hq => mem_univ _)
  have hKfd (k : Fin m) (p : Plane) (hp : p ∈ C) :
      HasFDerivAt (fun q => K q k)
        ((fderiv ℝ (fun q => G q k) p) ∘L
          ((minorEquiv
            ((fderiv ℝ (fun q => firstHeight f j q 0) p) ![1, 0])
            ((fderiv ℝ (fun q => firstHeight f j q 0) p) ![0, 1])
            ((fderiv ℝ (fun q => firstHeight f j q 1) p) ![1, 0])
            ((fderiv ℝ (fun q => firstHeight f j q 1) p) ![0, 1])
            (by simpa [P] using hPδ p hp)).symm :
            Plane →L[ℝ] Plane)) (P p) := by
    have hout : HasFDerivAt (fun q => G q k) (fderiv ℝ (fun q => G q k) p) p := by
      exact (((contDiffOn_pi.mp hG k).contDiffAt (hCopen.mem_nhds hp)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hinvder := hasFDerivAt_preimageOn_coordinatePair (G := firstHeight f j)
      (a := 0) (b := 1) hCopen hPcont hPinj hp (hPδ p hp)
    have hpinv : preimageOn P C (P p) = p := preimageOn_image hPinj hp
    have hout' : HasFDerivAt (fun q => G q k) (fderiv ℝ (fun q => G q k) p)
        (preimageOn P C (P p)) := by rwa [hpinv]
    have hc := hout'.comp (P p) hinvder
    simpa [K, Function.comp_def] using hc
  have hKdiff : DifferentiableOn ℝ K V := by
    apply differentiableOn_pi.mpr
    intro k q hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hKfd k p hp).differentiableAt.differentiableWithinAt
  have hzero : ∀ q ∈ V, ∀ k, coordPartial (fun r => K r k) q 1 = 0 := by
    rintro q hq k
    obtain ⟨p, hp, rfl⟩ := hq
    rw [ImmersionFiniteness.coordPartial_one, (hKfd k p hp).fderiv]
    let E := minorEquiv
      ((fderiv ℝ (fun q => firstHeight f j q 0) p) ![1, 0])
      ((fderiv ℝ (fun q => firstHeight f j q 0) p) ![0, 1])
      ((fderiv ℝ (fun q => firstHeight f j q 1) p) ![1, 0])
      ((fderiv ℝ (fun q => firstHeight f j q 1) p) ![0, 1])
      (by simpa [P] using hPδ p hp)
    let v : Plane := E.symm ![0, 1]
    change (fderiv ℝ (fun q => G q k) p) (E.symm ![0, 1]) = 0
    rw [FinitenessTwo.eq_row_partials (fderiv ℝ (fun q => G q k) p)]
    change (fderiv ℝ (fun q => G q k) p ![1, 0]) * v 0 +
      (fderiv ℝ (fun q => G q k) p ![0, 1]) * v 1 = 0
    apply dependent_of_minor_zero (hpartial p hp) (by simpa using hsing p hp k)
    have hEv := E.apply_symm_apply ![0, 1]
    change mat _ _ _ _ v = ![0, 1] at hEv
    have h0 := congrFun hEv 0
    simpa [mat_apply, firstHeight, v] using h0
  rw [show G '' C = K '' V from by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨P p, ⟨p, hp, rfl⟩, by simp [K, preimageOn_image hPinj hp]⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, by simp [K, preimageOn_image hPinj hp]⟩]
  exact H_image_eq_zero_of_coordPartial_one_eq_zero S hVdef hVopen hKdef hKdiff hzero

#print axioms CountingOMinimal.SingularNullity.H_image_firstHeight_singular_null

lemma H_injective_layer_singularChart_null (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B L : Set Plane} {a : Fin m} {i : Fin 2}
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hLdef : S.Definable 2 L) (hLR : L ⊆ singularChartRegion G B a i)
    (hinj : InjOn (firstHeight (fun q => G q a) (otherCoord i)) L) :
    H m 2 (G '' L) = 0 := by
  classical
  obtain ⟨D, hDcell, -, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) 2 (by omega) L hLdef
  let E : Finset (Set Plane) := D.filter (fun C => C ⊆ L)
  have hnull : H m 2 (⋃ C ∈ (E : Set (Set Plane)), G '' C) = 0 := by
    apply (measure_biUnion_null_iff E.countable_toSet).2
    intro C hCE
    have hdata : C ∈ D ∧ C ⊆ L := Finset.mem_filter.mp hCE
    obtain ⟨e, hC⟩ := hDcell C hdata.1
    by_cases he : e = 2
    · subst e
      have hCopen : IsOpen C := hC.isOpen_of_index_eq rfl
      have hCdef : S.Definable 2 C := IsCell.definable S hC
      have hCB : C ⊆ B := fun p hp =>
        (mem_nonzeroDerivativeRegion.mp (hLR (hdata.2 hp)).2).1
      apply H_image_firstHeight_singular_null S (otherCoord i) hCdef hCopen
        (hG.mono hCB) ((contDiffOn_pi.mp hG a).mono hCB) hGdef
        (definable_graphOn_coordinate S hGdef a) (hinj.mono hdata.2)
      · intro p hp
        exact fderiv_firstHeight_det_ne_zero hBopen hG (hLR (hdata.2 hp)).2
      · intro p hp
        have hne := (mem_nonzeroDerivativeRegion.mp (hLR (hdata.2 hp)).2).2
        fin_cases i
        · refine Or.inl ?_
          rw [← ImmersionFiniteness.coordPartial_zero]
          convert hne using 1
          exact congrArg (fun l : Fin 2 => coordPartial (fun x => G x a) p l) (Fin.ext rfl)
        · refine Or.inr ?_
          rw [← ImmersionFiniteness.coordPartial_one]
          convert hne using 1
          exact congrArg (fun l : Fin 2 => coordPartial (fun x => G x a) p l) (Fin.ext rfl)
      · intro p hp k
        rw [← ImmersionFiniteness.scalarMinor_eq]
        exact (mem_singularMinorRegion.mp (hLR (hdata.2 hp)).1).2 a k
    · have helt : e < 2 := by
        have hle := hC.index_le
        omega
      have hrect := ImmersionFiniteness.isJRectifiableModuloNull_definable_image_cell_noContinuity
        S e (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hC G hGdef
      exact hrect.higher_measure_eq_zero helt
  apply measure_mono_null ?_ hnull
  rintro q ⟨p, hpL, rfl⟩
  obtain ⟨C, hCD, hpC⟩ := hDcover p
  have hCL : C ⊆ L := by
    rcases hDadapted C hCD with hCL | hdisj
    · exact hCL
    · exact False.elim (Set.disjoint_left.mp hdisj hpC hpL)
  exact mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hCD, hCL⟩, p, hpC, rfl⟩⟩

/-- Every singular first-height chart patch has H^2-null image. -/
lemma H_singularChartRegion_null (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G)) (a : Fin m) (i : Fin 2) :
    H m 2 (G '' singularChartRegion G B a i) = 0 := by
  classical
  obtain ⟨N, L, hLdef, hLR, hinj, hcover⟩ :=
    exists_layers_singularChartRegion S hB hBopen hG hGdef a i
  apply measure_mono_null (show G '' singularChartRegion G B a i ⊆ ⋃ l, G '' L l from ?_)
    (measure_iUnion_null (fun l => H_injective_layer_singularChart_null S hBopen hG hGdef
      (hLdef l) (hLR l) (hinj l)))
  rintro q ⟨p, hp, rfl⟩
  obtain ⟨l, hl⟩ := mem_iUnion.mp (hcover hp)
  exact mem_iUnion.mpr ⟨l, p, hl, rfl⟩

#print axioms CountingOMinimal.SingularNullity.H_singularChartRegion_null

/-- The complete singular-locus nullity theorem for planar C1 definable maps. -/
theorem H_singularMinorRegion_null (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G)) :
    H m 2 (G '' singularMinorRegion G B) = 0 := by
  classical
  have hzero := H_zeroDerivativeRegion_null S hB hBopen hG hGdef
  have hcharts : H m 2 (⋃ a, ⋃ i, G '' singularChartRegion G B a i) = 0 := by
    apply measure_iUnion_null
    intro a
    apply measure_iUnion_null
    intro i
    exact H_singularChartRegion_null S hB hBopen hG hGdef a i
  apply measure_mono_null (show G '' singularMinorRegion G B ⊆
    G '' zeroDerivativeRegion G B ∪ ⋃ a, ⋃ i, G '' singularChartRegion G B a i from ?_)
    (measure_union_null hzero hcharts)
  rintro q ⟨p, hp, rfl⟩
  by_cases hn : ∃ a i, coordPartial (fun q => G q a) p i ≠ 0
  · obtain ⟨a, i, hne⟩ := hn
    right
    apply mem_iUnion.mpr
    refine ⟨a, mem_iUnion.mpr ⟨i, p, ?_, rfl⟩⟩
    exact ⟨hp, mem_nonzeroDerivativeRegion.mpr ⟨(mem_singularMinorRegion.mp hp).1, hne⟩⟩
  · left
    push_neg at hn
    exact ⟨p, mem_zeroDerivativeRegion.mpr ⟨(mem_singularMinorRegion.mp hp).1, hn⟩, rfl⟩

/-- On-base definability form, using the definable zero extension on the open base. -/
theorem H_singularMinorRegion_null_of_dmapOn (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B) (hGdef : DMapOn S B G) :
    H m 2 (G '' singularMinorRegion G B) = 0 := by
  have h := H_singularMinorRegion_null S hB hBopen
    (ImmersionFiniteness.contDiffOn_zeroExtend hG)
    (graphOf_of_dmapOn_univ (ImmersionFiniteness.dmapOn_zeroExtend S hB hGdef))
  have hregion : singularMinorRegion (ImmersionFiniteness.zeroExtend B G) B =
      singularMinorRegion G B := by
    simp only [singularMinorRegion, ImmersionFiniteness.regularRegion_zeroExtend hBopen]
  rw [hregion] at h
  have himage : ImmersionFiniteness.zeroExtend B G '' singularMinorRegion G B =
      G '' singularMinorRegion G B := by
    apply image_congr
    intro p hp
    exact ImmersionFiniteness.zeroExtend_of_mem (mem_singularMinorRegion.mp hp).1
  rwa [himage] at h

/-- The named singular input is unconditional. -/
theorem singularVectorImageNullAtTwo (S : OMinStructure) :
    ImmersionFiniteness.SingularVectorImageNullAtTwo S := by
  intro m B G hB hG hGdef hbdd
  exact H_singularMinorRegion_null_of_dmapOn S (IsCell.definable S hB)
    (hB.isOpen_of_index_eq rfl) hG hGdef

/-- The full planar vector-image residual, unconditionally. -/
theorem c1FullCellVectorImageTwoExactMeasureFinite (S : OMinStructure) :
    CurvedBaseReduction.C1FullCellVectorImageTwoExactMeasureFinite S :=
  ImmersionFiniteness.c1FullCellVectorImageTwoExactMeasureFinite_of_singularNull S
    (singularVectorImageNullAtTwo S)

/-- Proposition 5.6 at dimension two, every ambient dimension and every o-minimal structure. -/
theorem proposition_5_6_dimension_two (S : OMinStructure)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j :=
  ImmersionFiniteness.proposition_5_6_dimension_two_of_singularNull S
    (singularVectorImageNullAtTwo S) hdef hbdd hdim

#print axioms CountingOMinimal.SingularNullity.H_singularMinorRegion_null
#print axioms CountingOMinimal.SingularNullity.H_singularMinorRegion_null_of_dmapOn
#print axioms CountingOMinimal.SingularNullity.singularVectorImageNullAtTwo
#print axioms CountingOMinimal.SingularNullity.c1FullCellVectorImageTwoExactMeasureFinite
#print axioms CountingOMinimal.SingularNullity.proposition_5_6_dimension_two

/-- Every bounded cell of index two has finite exact-dimensional Hausdorff measure. -/
theorem boundedCellTwoExactMeasureFinite (S : OMinStructure) :
    BoundedCellTwoExactMeasureFinite S :=
  CurvedBaseReduction.boundedCellTwoExactMeasureFinite_of_c1FullCellVector S
    (c1FullCellVectorImageTwoExactMeasureFinite S)

/-- The finiteness clause of Proposition 5.2/5.6 at exact dimension two. -/
theorem H_ne_top_of_dim_eq_two (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (2 : WithBot ℕ)) : H n 2 A ≠ ⊤ := by
  have hn : 2 ≤ n := by
    have h := dim_le_rank (S := S) n A
    rw [hdim] at h
    exact_mod_cast h
  obtain ⟨_, _, _, _, _, hfin⟩ := proposition_5_6_dimension_two S hdef hbdd hdim 2 le_rfl hn
  exact hfin

#print axioms CountingOMinimal.SingularNullity.boundedCellTwoExactMeasureFinite
#print axioms CountingOMinimal.SingularNullity.H_ne_top_of_dim_eq_two

end
end SingularNullity
end CountingOMinimal
