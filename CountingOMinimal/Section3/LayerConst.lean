/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# A layer description forces the fibre cardinality to be constant on the cell

Member `m4` of swarm `smdxd1yjce`, direction `d5` (target rectification).

`HasLayerDescr S C A` (`Section3/Step36.lean`) asks for finitely many continuous definable
level functions `t 0 < ⋯ < t (k-1)` on the base cell `C`, such that every piece of the
layered cylinder — the graphs of the `t i` and the open regions between consecutive levels —
is inside `A` or disjoint from `A`.  The pieces cover `C × ℝ` (`cylPieces_cover`) and are
pairwise disjoint (`cylPieces_disjoint`), so for `A` lying over `C`:

* a region piece is an open interval in each fibre, hence cannot be inside `A` when the fibres
  of `A` are finite,
* so `A_x` is exactly the set of values `t i x` over the indices `i` whose graph lies in `A`,

and since the `t i x` are pairwise distinct (`StrictMono` in the index, at each `x ∈ C`), the
cardinality of the fibre is the *same finite number* for every `x ∈ C`:

* `fibSet_eq_finset_image_of_hasLayerDescr` — the fibre over `x` is the image of one fixed
  finite index set (`fibSet` is the fibre as a subset of `ℝ`, `Section3/FibreCard.lean`);
* `fibCard_eq_of_hasLayerDescr` — hence `fibCard` is constant on `C`;
* `exists_fibCard_le_of_hasLayerDescr` — and bounded by the number of levels.

Consequently the statement `IntervalLayer` of `Section3/Step36.lean`, which asks for a layer
description of an *arbitrary* definable `A` over the *whole* interval cell `eivl l u`
whenever `A` lies over that cell, is **false**, and false for the simplest possible reason:
the fibre cardinality of a definable `A ⊆ ℝ²` need not be constant on an interval cell
(the coincidence example of the paper: `{y = 0} ∪ {y = x}` has one point of fibre at `x = 0`
and two points elsewhere).  `not_intervalLayer` proves `¬ IntervalLayer S` for *every*
o-minimal structure `S`, with the semialgebraic set
`stepSet = {y = 0} ∪ {x = 0, y = 1}` (fibre `{0,1}` over `x = 0`, fibre `{0}` elsewhere) as
the counterexample.

The correct statement of the layer description is therefore over the cells of a *finite
partition of the base* (that is `IsCellPartitionAdapted` together with `HasLayerDescr` on each
cell, the form consumed by `exists_isCellPartitionAdapted_succ`), not over a single arbitrary
cell; see `ncard_fiber_le_card_of_adapted` (`Section3/CellFibre.lean`) for the corresponding
positive result at the level of an adapted partition.

No `sorry`, no `axiom`, no `native_decide`.
-/
import CountingOMinimal.Section3.Step36
import CountingOMinimal.Section3.FibreCard

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. The regions of a layered cylinder are infinite in every fibre -/

/-- The `j`-th region of a strictly increasing `k`-tuple of levels is infinite: it is the open
interval between two consecutive levels (possibly unbounded at the ends). -/
theorem gapSetBC_infinite {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) (j : Fin (k + 1)) :
    (gapSetBC a j).Infinite := by
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real (decompEndLeft_lt_decompEndRight a ha j)
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hs2
  have hsr : s < r := EReal.coe_lt_coe_iff.mp hr1
  refine Infinite.mono ?_ (Set.infinite_coe_iff.mp (Set.Ioo.infinite hsr))
  intro t ht
  obtain ⟨ht1, ht2⟩ := ht
  exact ⟨lt_trans hs1 (EReal.coe_lt_coe_iff.mpr ht1),
    lt_trans (EReal.coe_lt_coe_iff.mpr ht2) hr2⟩

/-! ## 2. Bookkeeping for `Space 2` and for `fibSet` -/

theorem snocPt_fin_two_zero {x : Space 1} {y : ℝ} : (snocPt x y) 0 = x 0 := by
  simp [snocPt]

theorem snocPt_fin_two_one {x : Space 1} {y : ℝ} : (snocPt x y) 1 = y := by
  simp [snocPt]

theorem mem_fibSet_iff {Z : Set (Space 2)} {t y : ℝ} :
    y ∈ fibSet (Z := Z) t ↔ snocPt (fun _ : Fin 1 => t) y ∈ Z := Iff.rfl

/-- The fibre of `fibSet` at a point `x` of the base, as a set of last coordinates. -/
theorem fibSet_eq_setOf {Z : Set (Space 2)} (x : Space 1) :
    fibSet (Z := Z) (x 0) = {y : ℝ | snocPt x y ∈ Z} := by
  rw [fibSet, spaceOne_ext]

/-! ## 3. The fibre of a layered description -/

/-- **The fibre of `A` over `x ∈ C` is the image of a fixed finite set of indices** under the
level functions, for a layer description `HasLayerDescr S C A` of a set with finite fibres lying
over `C`. -/
theorem exists_finset_fibSet_eq_of_hasLayerDescr {C : Set (Space 1)} {A : Set (Space 2)}
    (hfin : ∀ t : ℝ, (fibSet (Z := A) t).Finite)
    (h : HasLayerDescr S C A) :
    ∃ (k : ℕ) (t : Fin k → Space 1 → ℝ) (s : Finset (Fin k)),
      (∀ x ∈ C, fibSet (Z := A) (x 0) = (↑(s.image (fun i => t i x)) : Set ℝ)) ∧
        (∀ x ∈ C, fibCard (Z := A) (x 0) = s.card) := by
  classical
  obtain ⟨k, t, hcont, hdefG, ht, hpart⟩ := h
  set s : Finset (Fin k) := Finset.univ.filter (fun i => cylGraph C t i ⊆ A) with hsdef
  have hmem_s : ∀ i : Fin k, i ∈ s ↔ cylGraph C t i ⊆ A := by
    intro i
    rw [hsdef, Finset.mem_filter]
    simp
  have hkey : ∀ x ∈ C, fibSet (Z := A) (x 0) = (↑(s.image (fun i => t i x)) : Set ℝ) := by
    intro x hx
    rw [fibSet_eq_setOf]
    apply Set.Subset.antisymm
    · intro y hy
      have hpA : snocPt x y ∈ A := hy
      obtain ⟨Q, hQ, hmem⟩ :=
        cylPieces_cover ht (p := snocPt x y) (by rw [init_snocPt]; exact hx)
      have hQsub : Q ⊆ A := by
        rcases hpart Q hQ with h' | h'
        · exact h'
        · exact absurd hpA (Set.disjoint_left.mp h' hmem)
      rcases mem_cylPieces.mp hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have hy' : lastCoord (snocPt x y) = t i (init (snocPt x y)) := hmem.2
        rw [lastCoord_snocPt, init_snocPt] at hy'
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_coe.mp ((hmem_s i).mpr hQsub), hy'.symm⟩)
      · exfalso
        have hgap : (gapSetBC (fun i => t i x) j).Infinite := gapSetBC_infinite (ht x hx) j
        have hsubgap : gapSetBC (fun i => t i x) j ⊆ fibSet (Z := A) (x 0) := by
          rw [fibSet_eq_setOf]
          intro z hz
          exact hQsub ⟨by rw [init_snocPt]; exact hx, by rwa [lastCoord_snocPt, init_snocPt]⟩
        exact hgap ((hfin (x 0)).subset hsubgap)
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact (hmem_s i).mp (Finset.mem_coe.mp hi)
        ⟨by rw [init_snocPt]; exact hx, by rw [lastCoord_snocPt, init_snocPt]⟩
  refine ⟨k, t, s, hkey, fun x hx => ?_⟩
  rw [fibCard, hkey x hx, Set.ncard_coe_finset]
  refine Finset.card_image_of_injOn ?_
  intro i _ j _ hij
  have hst : StrictMono (fun i => t i x) := ht x hx
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (ne_of_lt (hst hlt))
  · exact heq
  · exact absurd hij.symm (ne_of_lt (hst hgt))

/-- **The fibre cardinality is constant on the base cell** of a layer description, when the
fibres of `A` are finite and `A` lies over the cell. -/
theorem fibCard_eq_of_hasLayerDescr {C : Set (Space 1)} {A : Set (Space 2)}
    (hfin : ∀ t : ℝ, (fibSet (Z := A) t).Finite)
    (h : HasLayerDescr S C A) {x x' : Space 1} (hx : x ∈ C) (hx' : x' ∈ C) :
    fibCard (Z := A) (x 0) = fibCard (Z := A) (x' 0) := by
  obtain ⟨k, t, s, -, hconst⟩ := exists_finset_fibSet_eq_of_hasLayerDescr hfin h
  rw [hconst x hx, hconst x' hx']

/-- A layer description bounds the fibre cardinality on the cell by its number of levels. -/
theorem exists_fibCard_le_of_hasLayerDescr {C : Set (Space 1)} {A : Set (Space 2)}
    (hfin : ∀ t : ℝ, (fibSet (Z := A) t).Finite)
    (h : HasLayerDescr S C A) :
    ∃ M : ℕ, ∀ x ∈ C, fibCard (Z := A) (x 0) ≤ M := by
  obtain ⟨k, t, s, -, hconst⟩ := exists_finset_fibSet_eq_of_hasLayerDescr hfin h
  exact ⟨s.card, fun x hx => by rw [hconst x hx]⟩

/-! ## 4. The counterexample: `IntervalLayer` is false -/

/-- The two-sheeted set `{y = 0} ∪ {(0,1)}`: its fibre over `x = 0` has two points and its
fibre over every other `x` has one point.  It is the simplest definable set whose fibre
cardinality is not constant on the base. -/
def stepSet : Set (Space 2) :=
  {p : Space 2 | p 1 = 0} ∪ {p : Space 2 | p 0 = 0 ∧ p 1 = 1}

theorem isSemialgebraic_inter {n : ℕ} {A B : Set (Space n)}
    (hA : IsSemialgebraic n A) (hB : IsSemialgebraic n B) : IsSemialgebraic n (A ∩ B) := by
  have hu : IsSemialgebraic n (Aᶜ ∪ Bᶜ) := IsSemialgebraic.union (IsSemialgebraic.compl hA)
    (IsSemialgebraic.compl hB)
  have hc : IsSemialgebraic n (Aᶜ ∪ Bᶜ)ᶜ := IsSemialgebraic.compl hu
  rwa [compl_union, compl_compl, compl_compl] at hc

theorem isSemialgebraic_stepSet : IsSemialgebraic 2 stepSet := by
  have h1 : IsSemialgebraic 2 {p : Space 2 | p 1 = 0} := by
    have h := IsSemialgebraic.zero (n := 2) (MvPolynomial.X 1)
    simpa using h
  have h2 : IsSemialgebraic 2 {p : Space 2 | p 0 = 0} := by
    have h := IsSemialgebraic.zero (n := 2) (MvPolynomial.X 0)
    simpa using h
  have h3 : IsSemialgebraic 2 {p : Space 2 | p 1 = 1} := by
    have h := IsSemialgebraic.zero (n := 2) (MvPolynomial.X 1 - MvPolynomial.C 1)
    simpa [sub_eq_zero] using h
  exact IsSemialgebraic.union h1 (isSemialgebraic_inter h2 h3)

theorem stepSet_definable : S.Definable 2 stepSet := S.semialgebraic 2 isSemialgebraic_stepSet

/-- The fibre of `stepSet` over a parameter `t`. -/
theorem fibSet_stepSet (t : ℝ) :
    fibSet (Z := stepSet) t = {y : ℝ | y = 0 ∨ (t = 0 ∧ y = 1)} := by
  ext y
  simp [fibSet, stepSet, snocPt_fin_two_zero, snocPt_fin_two_one]

theorem stepSet_finite_fibres (t : ℝ) : (fibSet (Z := stepSet) t).Finite := by
  rw [fibSet_stepSet]
  refine Set.Finite.subset ((Set.finite_singleton (1 : ℝ)).insert 0) ?_
  intro y hy
  rcases hy with rfl | ⟨-, rfl⟩
  · exact Set.mem_insert_iff.mpr (Or.inl rfl)
  · exact Set.mem_insert_iff.mpr (Or.inr rfl)

theorem stepSet_fibCard_zero : fibCard (Z := stepSet) 0 = 2 := by
  have hset : fibSet (Z := stepSet) 0 = (↑({0, 1} : Finset ℝ) : Set ℝ) := by
    rw [fibSet_stepSet]
    ext y
    simp
  rw [fibCard, hset, Set.ncard_coe_finset]
  simp

theorem stepSet_fibCard_half : fibCard (Z := stepSet) (1 / 2) = 1 := by
  have hset : fibSet (Z := stepSet) ((1 : ℝ) / 2) = {0} := by
    rw [fibSet_stepSet]
    ext y
    norm_num
  rw [fibCard, hset, Set.ncard_singleton]

/-- `IntervalLayer` requires a layer description over the whole cell, in particular a
*constant* fibre cardinality, which `stepSet` over `ℝ = eivl ⊥ ⊤` does not have. -/
theorem not_hasLayerDescr_stepSet (h : HasLayerDescr S (eivl (⊥ : EReal) ⊤) stepSet) : False := by
  have hx0 : (fun _ : Fin 1 => (0 : ℝ)) ∈ eivl (⊥ : EReal) (⊤ : EReal) := by simp [eivl]
  have hx1 : (fun _ : Fin 1 => ((1 : ℝ) / 2)) ∈ eivl (⊥ : EReal) (⊤ : EReal) := by simp [eivl]
  have hEq := fibCard_eq_of_hasLayerDescr (S := S) stepSet_finite_fibres h hx0 hx1
  rw [stepSet_fibCard_zero, stepSet_fibCard_half] at hEq
  exact absurd hEq (by norm_num)

/-- **The second target form of the task is false**: for *every* o-minimal structure `S` there
is a definable `A ⊆ ℝ²` lying over the interval cell `eivl ⊥ ⊤ = ℝ` whose fibre cardinality is
not constant, so no layer description over that cell exists. -/
theorem not_intervalLayer (S : OMinStructure) : ¬ IntervalLayer S := by
  intro hIL
  have hsub : ∀ p ∈ stepSet, init p ∈ eivl (⊥ : EReal) (⊤ : EReal) := by
    intro p hp
    simp [eivl]
  exact not_hasLayerDescr_stepSet (S := S)
    (hIL (⊥ : EReal) ⊤ bot_lt_top stepSet stepSet_definable hsub)


/-! ## 5. The repaired target: layer descriptions over a finite cover of the base -/

theorem spaceOne_ext' {x : Space 1} : (fun _ : Fin 1 => x 0) = x := by
  funext i
  rw [Subsingleton.elim i 0]

theorem fun_eq_fin_one {f g : Space 1} : f = g ↔ f 0 = g 0 := by
  constructor
  · intro h; rw [h]
  · intro h; funext i; rw [Subsingleton.elim i 0]; exact h

theorem injective_coord_one : Injective (fun x : Space 1 => x 0) := fun x y h => by
  rw [fun_eq_fin_one]; exact h

theorem fiber_finite_iff_fibSet {Z : Set (Space 2)} (x : Space 1) :
    (fiber (m := 1) (n := 1) Z x).Finite ↔ (fibSet (Z := Z) (x 0)).Finite := by
  rw [fibSet_eq_image (Z := Z) (x 0), ← spaceOne_ext' (x := x)]
  exact ⟨fun h => h.image _, fun h => Set.Finite.of_finite_image h (f := fun y : Space 1 => y 0)
    (fun a _ b _ hab => by rw [fun_eq_fin_one]; exact hab)⟩

theorem ncard_fiber_eq_fibCard (Z : Set (Space 2)) (x : Space 1) :
    (fiber (m := 1) (n := 1) Z x).ncard = fibCard (Z := Z) (x 0) := by
  rw [fibCard, fibSet_eq_image (Z := Z) (x 0), ← spaceOne_ext' (x := x),
    Set.ncard_image_of_injective _ injective_coord_one]

/-- **The target statement `u1`** of the task, as a proposition depending on the structure. -/
def FibreBoundLC (S : OMinStructure) : Prop :=
  ∀ (A : Set (Space 2)), S.Definable 2 A →
    (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M

/-- **The repaired form of the layer description**: instead of one arbitrary cell `eivl l u`
(which is impossible, see `not_intervalLayer`), finitely many base sets covering `Space 1`, each
carrying a layer description of the whole `A`.  This is the form consumed by the induction step
`exists_isCellPartitionAdapted_succ`, with the base sets being the cells of a partition. -/
def LayerOnFinitePartition (S : OMinStructure) : Prop :=
  ∀ (A : Set (Space 2)), S.Definable 2 A →
    (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
    ∃ D : Finset (Set (Space 1)),
      (∀ x : Space 1, ∃ C ∈ D, x ∈ C) ∧ (∀ C ∈ D, HasLayerDescr S C A)

/-- **The repaired target implies uniform finiteness.**  Each base set of the finite cover
contributes a uniform bound by the layer description (`exists_fibCard_le_of_hasLayerDescr`), and
the finitely many bounds are combined with `Finset.sup`. -/
theorem fibreBound_of_layerOnFinitePartition (h : LayerOnFinitePartition S) : FibreBoundLC S := by
  classical
  intro A hA hfin
  obtain ⟨D, hcov, hlayer⟩ := h A hA hfin
  have hfin' : ∀ t : ℝ, (fibSet (Z := A) t).Finite := fun t =>
    (fiber_finite_iff_fibSet (Z := A) (fun _ : Fin 1 => t)).mp (hfin _)
  choose M hM using fun C : {C // C ∈ D} =>
    exists_fibCard_le_of_hasLayerDescr (S := S) (A := A) hfin' (hlayer C C.2)
  refine ⟨D.attach.sup M, fun x => ?_⟩
  obtain ⟨C, hC, hx⟩ := hcov x
  rw [ncard_fiber_eq_fibCard]
  exact le_trans (hM ⟨C, hC⟩ x hx) (Finset.le_sup (f := M) (Finset.mem_attach D ⟨C, hC⟩))

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.gapSetBC_infinite
#print axioms CountingOMinimal.exists_finset_fibSet_eq_of_hasLayerDescr
#print axioms CountingOMinimal.fibCard_eq_of_hasLayerDescr
#print axioms CountingOMinimal.exists_fibCard_le_of_hasLayerDescr
#print axioms CountingOMinimal.stepSet_definable
#print axioms CountingOMinimal.not_hasLayerDescr_stepSet
#print axioms CountingOMinimal.not_intervalLayer
#print axioms CountingOMinimal.ncard_fiber_eq_fibCard
#print axioms CountingOMinimal.fibreBound_of_layerOnFinitePartition
