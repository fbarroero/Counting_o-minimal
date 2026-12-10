/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the band case is not needed — every proper-index cell is a graph up to a permutation

Paper: Barroero–Widmer, IMRN 2014, §5, Proposition 5.6.

`Section5/GraphBandAssembly.lean` reduced Proposition 5.6 to two geometric facts: graphs (G) and bands
(B).  This file **eliminates (B)**:

* `graphUpToPerm_ereBand` — a band between `EReal` endpoints is a graph up to a coordinate permutation
  (pull both endpoints through the inverse graph chart, then swap the last two coordinates);
* `graphUpToPerm_of_isCell_of_index_lt` — by induction on the cell constructors, **every cell of index
  `d < n` in `Space n` is, up to a coordinate permutation, a graph over an extended cell of the same
  index `d`**;
* `boundedCellMeasureFiniteAt_of_graphCell`, `boundedCellMeasureFiniteAt_iff_graphCell` — bounded-cell
  finiteness at `d` is *equivalent* to the graph-cell statement at `d` (indices `0` and `n` are
  handled by the landed base cases);
* **`proposition_5_6_of_graphOnly`** — Proposition 5.6, verbatim and in arbitrary `d`, `n`, from the
  graph case alone (`∀ d, BoundedGraphMeasureFiniteAt S d`);
* `H_ne_top_of_dim_eq_of_graphOnly`, and the `_fromTwo` variants for a two-level induction.

So Proposition 5.6 in complete generality now rests on a single statement: **(G)**, finiteness of
`H^d` for a bounded definable scalar graph over a definable base of dimension `d` in *any* ambient
space `Space m`.  Everything about bands, and all the assembly, is proved.

Provenance: swarm `smxg3lrvs`, member m7; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.GeneralGraphFiniteness
import CountingOMinimal.Section5.MCellDecomposition
import CountingOMinimal.Section5.GraphBandAssembly

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

open PlanarGraphAssembly

/-- A cell parameter space, with the one-point parameter space in `Space 0` added. -/
def ParameterCell (S : OMinStructure) : (n : ℕ) → Set (Space n) → ℕ → Prop
  | 0, X, d => X = Set.univ ∧ d = 0
  | _ + 1, X, d => IsCell S (_ + 1) X d

lemma parameterCell_of_isCell {S : OMinStructure} {n d : ℕ} {X : Set (Space n)}
    (hX : IsCell S n X d) : ParameterCell S n X d := by
  cases n with
  | zero => cases hX
  | succ n => exact hX

lemma ParameterCell.isCell_of_pos {S : OMinStructure} {n d : ℕ} {X : Set (Space n)}
    (hX : ParameterCell S n X d) (hd : 0 < d) : IsCell S n X d := by
  cases n with
  | zero => simp [ParameterCell] at hX; omega
  | succ n => exact hX

lemma ParameterCell.definable {S : OMinStructure} {n d : ℕ} {X : Set (Space n)}
    (hX : ParameterCell S n X d) : S.Definable n X := by
  cases n with
  | zero => simp [ParameterCell] at hX; rw [hX.1]; exact definable_univ S 0
  | succ n => exact IsCell.definable S hX

/-- Extending an extended parameter cell by an EReal band stays an extended cell. -/
lemma ParameterCell.ereBand {S : OMinStructure} {n d : ℕ} {X : Set (Space n)}
    (hX : ParameterCell S n X d) {F G : Space n → EReal}
    (hFc : ContinuousOn F X) (hGc : ContinuousOn G X)
    (hFd : S.Definable (n + 1) {p | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)})
    (hGd : S.Definable (n + 1) {p | init p ∈ X ∧ G (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, F x < G x) :
    ParameterCell S (n + 1) (Ruled.ereBand X F G) (d + 1) := by
  cases n with
  | zero =>
      simp only [ParameterCell] at hX ⊢
      obtain ⟨rfl, rfl⟩ := hX
      have hset : Ruled.ereBand Set.univ F G =
          {x : Space 1 | F 0 < (x 0 : EReal) ∧ (x 0 : EReal) < G 0} := by
        ext x
        simp only [Ruled.ereBand, mem_ofPred_eq, mem_univ, true_and]
        have hi : init x = (0 : Space 0) := Subsingleton.elim _ _
        rw [hi]
        rfl
      rw [hset]
      exact IsCell.interval (F 0) (G 0) (hfg 0 (mem_univ _))
  | succ n =>
      exact IsCell.ivl hX hFc hGc hFd hGd hfg

/-- A set is a scalar graph over an extended parameter cell, up to a coordinate permutation. -/
def GraphUpToPerm (S : OMinStructure) : (n : ℕ) → Set (Space n) → ℕ → Prop
  | 0, _, _ => False
  | m + 1, C, d =>
      ∃ (X : Set (Space m)) (f : Space m → ℝ) (σ : Equiv.Perm (Fin (m + 1))),
        ParameterCell S m X d ∧ ContinuousOn f X ∧
          permIso σ '' C = PlanarGraphAssembly.graphOver X f

/-- Extending a permutation by the identity on the last coordinate. -/
lemma permIso_snocPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Space n) (t : ℝ) :
    permIso (MCellGeneral.snocPerm σ) (snocPt x t) = snocPt (permIso σ x) t := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [MCellGeneral.permIso_apply_general, MCellGeneral.snocPerm_symm]
  · simp [MCellGeneral.permIso_apply_general, MCellGeneral.snocPerm_symm, snocPt]

/-- The transposition of the last two of `n+2` coordinates. -/
def swapLastTwoPerm (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap (Fin.last (n + 1)) (Fin.castSucc (Fin.last n))

lemma permIso_swapLastTwo_apply {n : ℕ} (u : Space n) (a t : ℝ) :
    permIso (swapLastTwoPerm n) (snocPt (snocPt u a) t) = snocPt (snocPt u t) a := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [swapLastTwoPerm, MCellGeneral.permIso_apply_general, snocPt]
  · refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [swapLastTwoPerm, MCellGeneral.permIso_apply_general, snocPt]
    · have hne1 : (Fin.castSucc (Fin.castSucc i) : Fin (n + 2)) ≠ Fin.last (n + 1) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      have hne2 : (Fin.castSucc (Fin.castSucc i) : Fin (n + 2)) ≠
          Fin.castSucc (Fin.last n) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      simp [swapLastTwoPerm, MCellGeneral.permIso_apply_general,
        Equiv.swap_apply_of_ne_of_ne hne1 hne2, snocPt]

lemma permIso_trans_apply {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : Space n) :
    permIso (σ.trans τ) p = permIso τ (permIso σ p) := by
  funext i
  simp [MCellGeneral.permIso_apply_general]

lemma permIso_symm_left {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Space n) :
    permIso σ.symm (permIso σ p) = p := by
  funext i
  simp [MCellGeneral.permIso_apply_general]

lemma permIso_symm_right {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Space n) :
    permIso σ (permIso σ.symm p) = p := by
  funext i
  simp [MCellGeneral.permIso_apply_general]

/-- A coordinate permutation is a definable map on the whole space. -/
lemma definable_graphOf_permIso (S : OMinStructure) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    S.Definable (n + n) (graphOf (permIso σ : Space n → Space n)) := by
  have h := definable_setOf_forall S
    (fun i : Fin n => {p : Space (n + n) |
      p (Fin.natAdd n i) = p (Fin.castAdd n (σ.symm i))})
    (fun i : Fin n => S.definable_eq (n + n) (Fin.natAdd n i)
      (Fin.castAdd n (σ.symm i)))
  convert h using 1
  ext p
  simp only [mem_ofPred_eq, graphOf, Set.mem_iInter]
  change permIso σ (fun i : Fin n => p (Fin.castAdd n i)) =
    (fun i : Fin n => p (Fin.natAdd n i)) ↔ _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [MCellGeneral.permIso_apply_general]
  exact eq_comm

lemma dmapOn_permIso (S : OMinStructure) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    DMapOn S Set.univ (permIso σ : Space n → Space n) :=
  dmapOn_univ_of_graphOf (definable_graphOf_permIso S σ)

/-- Restricted precomposition with `init` preserves definable maps. -/
lemma dmapOn_init_comp_on {S : OMinStructure} {d n : ℕ}
    {D : Set (Space d)} {Φ : Space d → Space n} (hΦ : DMapOn S D Φ) :
    DMapOn S {u : Space (d + 1) | init u ∈ D} (fun u => Φ (init u)) := by
  rw [DMapOn] at hΦ ⊢
  have hpre := definable_coordMap_preimage S (dropIdx d n) hΦ
  convert hpre using 2
  ext q
  simp only [mem_ofPred_eq, coordMap_dropIdx, fst_pair, snd_pair, fst_eq_init']

/-- Pull back an `EReal` endpoint graph along a restricted chart. -/
lemma definable_ereGraph_pullback_on {S : OMinStructure} {n : ℕ}
    {D : Set (Space n)} {X : Set (Space (n + 1))}
    {Φ : Space n → Space (n + 1)} (hΦ : DMapOn S D Φ)
    (hmap : Set.MapsTo Φ D X) {F : Space (n + 1) → EReal}
    (hFd : S.Definable (n + 2) {p | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)}) :
    S.Definable (n + 1) {p | init p ∈ D ∧ F (Φ (init p)) = (lastCoord p : EReal)} := by
  let E : Set (Space (n + 1)) := {q | init q ∈ D}
  let Ψ : Space (n + 1) → Space (n + 2) :=
    fun q => snocPt (Φ (init q)) (lastCoord q)
  have hΦinit : DMapOn S E (fun q => Φ (init q)) := dmapOn_init_comp_on hΦ
  have hΨ : DMapOn S E Ψ :=
    definable_snocPtPair hΦinit (definable_graphOn_lastCoord (S := S) n)
  have hpre := definableMap_preimage S hΨ hFd
  convert hpre using 2
  ext q
  simp only [mem_ofPred_eq]
  change _ ↔ (init q ∈ D ∧ snocPt (Φ (init q)) (lastCoord q) ∈
    {p | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)})
  simp only [mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
  constructor
  · rintro ⟨hq, hF⟩
    exact ⟨hq, hmap hq, hF⟩
  · rintro ⟨hq, -, hF⟩
    exact ⟨hq, hF⟩

/-- A band over a graph-up-to-permutation is again a graph-up-to-permutation. -/
lemma graphUpToPerm_ereBand {S : OMinStructure} {n d : ℕ}
    {X : Set (Space (n + 1))} (hXdef : S.Definable (n + 1) X)
    (hrep : GraphUpToPerm S (n + 1) X d) {F G : Space (n + 1) → EReal}
    (hFc : ContinuousOn F X) (hGc : ContinuousOn G X)
    (hFd : S.Definable (n + 2) {p | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)})
    (hGd : S.Definable (n + 2) {p | init p ∈ X ∧ G (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, F x < G x) :
    GraphUpToPerm S (n + 2) (Ruled.ereBand X F G) (d + 1) := by
  simp only [GraphUpToPerm] at hrep ⊢
  obtain ⟨D, f, σ, hD, hf, hσ⟩ := hrep
  let Φ : Space n → Space (n + 1) := fun u => permIso σ.symm (snocPt u (f u))
  have hgr : S.Definable (n + 1) (PlanarGraphAssembly.graphOver D f) := by
    rw [← hσ]
    exact definable_permIso_image hXdef σ
  have hγ : DMapOn S D (fun u => snocPt u (f u)) :=
    dmapOn_snocPt_graph hD.definable hgr
  have hΦ : DMapOn S D Φ := by
    exact definableMap_comp S hγ (dmapOn_permIso S σ.symm) (fun _ _ => mem_univ _)
  have hΦperm (u : Space n) : permIso σ (Φ u) = snocPt u (f u) := by
    exact permIso_symm_right σ _
  have hmap : Set.MapsTo Φ D X := by
    intro u hu
    have hq : snocPt u (f u) ∈ PlanarGraphAssembly.graphOver D f := by
      exact ⟨by simpa using hu, by simp⟩
    rw [← hσ] at hq
    obtain ⟨x, hx, hxq⟩ := hq
    have heq : Φ u = x := by
      apply (permIso σ).injective
      rw [hΦperm, hxq]
    rwa [heq]
  have hγcont : ContinuousOn (fun u => snocPt u (f u)) D := by
    exact continuous_snocPt.comp_continuousOn (continuousOn_id.prodMk hf)
  have hΦcont : ContinuousOn Φ D := by
    exact ContinuousOn.comp (permIso σ.symm).continuous.continuousOn hγcont
      (fun _ _ => mem_univ _)
  have hFmap : ContinuousOn (fun u => F (Φ u)) D := hFc.comp hΦcont hmap
  have hGmap : ContinuousOn (fun u => G (Φ u)) D := hGc.comp hΦcont hmap
  have hFmapd : S.Definable (n + 1)
      {p | init p ∈ D ∧ F (Φ (init p)) = (lastCoord p : EReal)} :=
    definable_ereGraph_pullback_on hΦ hmap hFd
  have hGmapd : S.Definable (n + 1)
      {p | init p ∈ D ∧ G (Φ (init p)) = (lastCoord p : EReal)} :=
    definable_ereGraph_pullback_on hΦ hmap hGd
  have hmapfg : ∀ u ∈ D, F (Φ u) < G (Φ u) := by
    intro u hu
    exact hfg _ (hmap hu)
  let E : Set (Space (n + 1)) := Ruled.ereBand D (fun u => F (Φ u)) (fun u => G (Φ u))
  have hE : ParameterCell S (n + 1) E (d + 1) :=
    hD.ereBand hFmap hGmap hFmapd hGmapd hmapfg
  have hEcont : ContinuousOn (fun q => f (init q)) E := by
    exact hf.comp continuous_init.continuousOn (fun q hq => hq.1)
  refine ⟨E, (fun q => f (init q)),
    (MCellGeneral.snocPerm σ).trans (swapLastTwoPerm n), hE, hEcont, ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hmem : permIso σ (init p) ∈ PlanarGraphAssembly.graphOver D f := by
      rw [← hσ]
      exact ⟨init p, hp.1, rfl⟩
    let u : Space n := init (permIso σ (init p))
    have huD : u ∈ D := hmem.1
    have hval : lastCoord (permIso σ (init p)) = f u := hmem.2
    have hrepr : permIso σ (init p) = snocPt u (f u) := by
      rw [← hval, snocPt_init_lastCoord]
    have hΦx : Φ u = init p := by
      apply (permIso σ).injective
      rw [hΦperm, ← hrepr]
    rw [show p = snocPt (init p) (lastCoord p) from (snocPt_init_lastCoord p).symm,
      permIso_trans_apply, permIso_snocPerm_apply, hrepr, permIso_swapLastTwo_apply]
    simp only [PlanarGraphAssembly.graphOver, mem_ofPred_eq, init_snocPt,
      lastCoord_snocPt]
    constructor
    · simp only [E, Ruled.ereBand, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
      have hlow := hp.2.1
      have hhigh := hp.2.2
      rw [← hΦx] at hlow hhigh
      exact ⟨huD, hlow, hhigh⟩
    · simp
  · intro hq
    let z : Space (n + 1) := init q
    let u : Space n := init z
    let t : ℝ := lastCoord z
    have hz : z ∈ E := hq.1
    have huD : u ∈ D := hz.1
    have htF : F (Φ u) < (t : EReal) := hz.2.1
    have htG : (t : EReal) < G (Φ u) := hz.2.2
    have hlast : lastCoord q = f u := hq.2
    have hp : snocPt (Φ u) t ∈ Ruled.ereBand X F G := by
      exact ⟨by simpa using hmap huD, by simpa using htF, by simpa using htG⟩
    refine ⟨snocPt (Φ u) t, hp, ?_⟩
    have hq_eq : q = snocPt (snocPt u t) (f u) := by
      calc
        q = snocPt (init q) (lastCoord q) := (snocPt_init_lastCoord q).symm
        _ = snocPt z (f u) := by rw [hlast]
        _ = snocPt (snocPt u t) (f u) := by rw [snocPt_init_lastCoord z]
    rw [permIso_trans_apply, permIso_snocPerm_apply, hΦperm,
      permIso_swapLastTwo_apply]
    exact hq_eq.symm

lemma permIso_refl_apply {n : ℕ} (p : Space n) :
    permIso (Equiv.refl (Fin n)) p = p := by
  funext i
  simp [MCellGeneral.permIso_apply_general]

lemma permIso_refl_image {n : ℕ} (A : Set (Space n)) :
    permIso (Equiv.refl (Fin n)) '' A = A := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [permIso_refl_apply]
  · intro hp
    exact ⟨p, hp, permIso_refl_apply p⟩

lemma graphOver_zero_const (r : ℝ) :
    PlanarGraphAssembly.graphOver (Set.univ : Set (Space 0)) (fun _ => r) =
      {x : Space 1 | x 0 = r} := by
  ext x
  simp [PlanarGraphAssembly.graphOver, lastCoord]

/-- Every proper-index cell is a graph, up to a coordinate permutation, over an extended cell
of the same index. -/
theorem graphUpToPerm_of_isCell_of_index_lt {S : OMinStructure} {n d : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C d) (hd : d < n) :
    GraphUpToPerm S n C d := by
  induction hC with
  | point r =>
      simp only [GraphUpToPerm]
      refine ⟨Set.univ, (fun _ => r), Equiv.refl _, ⟨rfl, rfl⟩, continuousOn_const, ?_⟩
      rw [permIso_refl_image, graphOver_zero_const]
  | interval a b hab => omega
  | @graph n X d f hX hf hgr ih =>
      simp only [GraphUpToPerm]
      exact ⟨X, f, Equiv.refl _, parameterCell_of_isCell hX, hf, permIso_refl_image _⟩
  | @ivl n X d F G hX hFc hGc hFd hGd hfg ih =>
      have hdX : d < n := by omega
      have hrep := ih hdX
      cases n with
      | zero => cases hX
      | succ k =>
          exact graphUpToPerm_ereBand (IsCell.definable S hX) hrep hFc hGc hFd hGd hfg

/-- Graph finiteness, only for graphs whose bases are cells of the same index. -/
def BoundedGraphCellMeasureFiniteAt (S : OMinStructure) (d : ℕ) : Prop :=
  ∀ {m : ℕ} {X : Set (Space m)} {f : Space m → ℝ}, IsCell S m X d →
    ContinuousOn f X →
    S.Definable (m + 1) (PlanarGraphAssembly.graphOver X f) →
    Bornology.IsBounded (PlanarGraphAssembly.graphOver X f) →
    H (m + 1) d (PlanarGraphAssembly.graphOver X f) ≠ ⊤

/-- Graph finiteness in the higher-codimension form immediately gives its cell-base form. -/
theorem boundedGraphCellMeasureFiniteAt_of_graphMeasureFiniteAt (S : OMinStructure)
    (hG : ∀ d, BoundedGraphMeasureFiniteAt S d) (d : ℕ) :
    BoundedGraphCellMeasureFiniteAt S d := by
  intro m X f hX hf hgr hbdd
  exact hG d (IsCell.definable S hX) (dim_cell hX) hf hgr hbdd

/-- **The band case is redundant.** Cell-basis graph finiteness at each index proves finiteness
for every bounded cell. Full-index cells use the unconditional top-dimensional rectification;
proper-index cells are transported along the graph representation above. -/
theorem boundedCellMeasureFiniteAt_of_graphCell (S : OMinStructure) {d : ℕ}
    (hG : BoundedGraphCellMeasureFiniteAt S d) :
    BoundedCellMeasureFiniteAt S d := by
  intro n C hC hbdd
  by_cases hd0 : d = 0
  · subst d
    exact boundedCellMeasureFiniteAt_zero S hC hbdd
  by_cases hdn : d = n
  · subst d
    exact (isHJRctifiable_top_of_isBounded hbdd).measure_ne_top'
  have hdlt : d < n := lt_of_le_of_ne hC.index_le hdn
  have hrep := graphUpToPerm_of_isCell_of_index_lt hC hdlt
  cases n with
  | zero => cases hC
  | succ m =>
      simp only [GraphUpToPerm] at hrep
      obtain ⟨X, f, σ, hX, hf, hσ⟩ := hrep
      have hXcell : IsCell S m X d := hX.isCell_of_pos (Nat.pos_of_ne_zero hd0)
      have hgr : S.Definable (m + 1) (PlanarGraphAssembly.graphOver X f) := by
        rw [← hσ]
        exact definable_permIso_image (IsCell.definable S hC) σ
      have hbddgr : Bornology.IsBounded (PlanarGraphAssembly.graphOver X f) := by
        rw [← hσ]
        exact (permIso σ).isometry.lipschitzWith.isBounded_image hbdd
      have hfin := hG hXcell hf hgr hbddgr
      rw [← hσ, H_permIso_image] at hfin
      exact hfin

/-- The converse is just the graph constructor of a cell. -/
theorem boundedGraphCellMeasureFiniteAt_of_cell (S : OMinStructure) {d : ℕ}
    (hC : BoundedCellMeasureFiniteAt S d) : BoundedGraphCellMeasureFiniteAt S d := by
  intro m X f hX hf hgr hbdd
  exact hC (IsCell.graph hX hf hgr) hbdd

/-- Exact fixed-index reduction: graph cells are the only remaining cell case. -/
theorem boundedCellMeasureFiniteAt_iff_graphCell (S : OMinStructure) (d : ℕ) :
    BoundedCellMeasureFiniteAt S d ↔ BoundedGraphCellMeasureFiniteAt S d :=
  ⟨boundedGraphCellMeasureFiniteAt_of_cell S, boundedCellMeasureFiniteAt_of_graphCell S⟩

/-- `(T)` from graph finiteness on cell bases alone, with no separate band hypothesis. -/
theorem H_ne_top_of_dim_eq_of_graphCell (S : OMinStructure)
    (hG : ∀ d, BoundedGraphCellMeasureFiniteAt S d) {n d : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (d : WithBot ℕ)) : H n d A ≠ ⊤ :=
  H_ne_top_of_dim_eq_of_cellMeasureFiniteAt S
    (boundedCellMeasureFiniteAt_of_graphCell S (hG d)) hdef hbdd hdim

/-- Proposition 5.6 from graph finiteness on cell bases alone. -/
theorem proposition_5_6_of_graphCell (S : OMinStructure)
    (hG : ∀ d, BoundedGraphCellMeasureFiniteAt S d) {n d : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_cellMeasureFiniteAt_all S
    (fun d => boundedCellMeasureFiniteAt_of_graphCell S (hG d)) hdef hbdd hdim

/-- The landed zero-dimensional cell case, in graph-only form. -/
theorem boundedGraphCellMeasureFiniteAt_zero (S : OMinStructure) :
    BoundedGraphCellMeasureFiniteAt S 0 :=
  boundedGraphCellMeasureFiniteAt_of_cell S (boundedCellMeasureFiniteAt_zero S)

/-- The landed one-dimensional cell case, in graph-only form. -/
theorem boundedGraphCellMeasureFiniteAt_one (S : OMinStructure) :
    BoundedGraphCellMeasureFiniteAt S 1 :=
  boundedGraphCellMeasureFiniteAt_of_cell S (boundedCellMeasureFiniteAt_one S)

/-- Geometric graph inputs are needed only from index two upward. -/
def BoundedGraphCellMeasureFiniteFromTwo (S : OMinStructure) : Prop :=
  ∀ d : ℕ, 2 ≤ d → BoundedGraphCellMeasureFiniteAt S d

theorem boundedGraphCellMeasureFiniteAt_of_fromTwo (S : OMinStructure)
    (hG : BoundedGraphCellMeasureFiniteFromTwo S) (d : ℕ) :
    BoundedGraphCellMeasureFiniteAt S d := by
  by_cases hd : 2 ≤ d
  · exact hG d hd
  · have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl
    · exact boundedGraphCellMeasureFiniteAt_zero S
    · exact boundedGraphCellMeasureFiniteAt_one S

/-- `(T)` from graph-cell inputs only at indices at least two. -/
theorem H_ne_top_of_dim_eq_of_graphCell_fromTwo (S : OMinStructure)
    (hG : BoundedGraphCellMeasureFiniteFromTwo S) {n d : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (d : WithBot ℕ)) : H n d A ≠ ⊤ :=
  H_ne_top_of_dim_eq_of_graphCell S (boundedGraphCellMeasureFiniteAt_of_fromTwo S hG)
    hdef hbdd hdim

/-- Proposition 5.6 from graph-cell inputs only at indices at least two. -/
theorem proposition_5_6_of_graphCell_fromTwo (S : OMinStructure)
    (hG : BoundedGraphCellMeasureFiniteFromTwo S) {n d : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_graphCell S (boundedGraphCellMeasureFiniteAt_of_fromTwo S hG)
    hdef hbdd hdim

/-- `(T)` from the original, arbitrary-definable-base graph hypotheses alone. -/
theorem H_ne_top_of_dim_eq_of_graphOnly (S : OMinStructure)
    (hG : ∀ d, BoundedGraphMeasureFiniteAt S d) {n d : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (d : WithBot ℕ)) : H n d A ≠ ⊤ :=
  H_ne_top_of_dim_eq_of_graphCell S
    (boundedGraphCellMeasureFiniteAt_of_graphMeasureFiniteAt S hG) hdef hbdd hdim

/-- Proposition 5.6 from the original graph hypotheses alone. -/
theorem proposition_5_6_of_graphOnly (S : OMinStructure)
    (hG : ∀ d, BoundedGraphMeasureFiniteAt S d) {n d : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_graphCell S
    (boundedGraphCellMeasureFiniteAt_of_graphMeasureFiniteAt S hG) hdef hbdd hdim

end

end CountingOMinimal

#print axioms CountingOMinimal.graphUpToPerm_ereBand
#print axioms CountingOMinimal.graphUpToPerm_of_isCell_of_index_lt
#print axioms CountingOMinimal.boundedCellMeasureFiniteAt_of_graphCell
#print axioms CountingOMinimal.boundedCellMeasureFiniteAt_iff_graphCell
#print axioms CountingOMinimal.H_ne_top_of_dim_eq_of_graphCell
#print axioms CountingOMinimal.proposition_5_6_of_graphCell
#print axioms CountingOMinimal.H_ne_top_of_dim_eq_of_graphCell_fromTwo
#print axioms CountingOMinimal.proposition_5_6_of_graphCell_fromTwo
#print axioms CountingOMinimal.H_ne_top_of_dim_eq_of_graphOnly
#print axioms CountingOMinimal.proposition_5_6_of_graphOnly
