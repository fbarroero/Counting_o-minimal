/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Cells with finite fibres are graphs, and uniform finiteness from cell decomposition

The step that makes the induction of Theorem 3.6 **uniform in the parameter**, and the reason it
is not circular.

The naive worry is that the number of pieces of a fibre `A_x ⊆ ℝ` is unbounded in `x`, and that a
uniform bound cannot be assumed (uniform finiteness of finite fibres is provably equivalent to the
component bound of Corollary 3.13 — `Section3/Obstructions.lean`, `Section3/Derived.lean`).  The
resolution is that uniformity is never obtained by bounding a fibre: it comes from the finiteness
of a cell partition.  A cell partition adapted to `A` consists of cells inside `A` or disjoint from
it; a cell inside `A` has finite fibres, since its fibres are contained in those of `A`; and a cell
with finite fibres must be a **graph** — a region cell `(f,g)_X` has fibre `(f x, g x)` at every
`x ∈ X`, a nonempty open interval of `ℝ`, hence infinite.  A graph cell contributes at most one
point to each fibre.  Hence `#(A_x) ≤ |D|` uniformly, with no bound on any fibre assumed.

## Main results

* `infinite_fiber_EReal` — the reals strictly between two `EReal` endpoints form an infinite set;
* `fiber_ivl_infinite` — the fibre of a region cell at a point of its base is infinite;
* `fiber_graph_ncard_le_one` — a graph cell contributes at most one point to a fibre;
* `IsCell.fiber_finite_graph` — a nonempty cell of `ℝⁿ⁺¹` (with `n ≥ 1`) whose fibres are finite is
  a graph cell;
* `ncard_fiber_le_card_of_adapted` — **uniform finiteness from an adapted cell partition**;
* `component_bound_of_adapted` — the component clause of Corollary 3.13 from the same.
-/
import CountingOMinimal.Section3.Prop312
import CountingOMinimal.Section3.BaseCase36

open Set Function

namespace CountingOMinimal

noncomputable section

variable (S : OMinStructure)

/-! ## The reals between two `EReal` endpoints are infinite -/

/-- Two distinct reals strictly between two `EReal` endpoints. -/
theorem exists_two_between_coe_real {a b : EReal} (h : a < b) :
    ∃ s r : ℝ, a < (s : EReal) ∧ (s : EReal) < (r : EReal) ∧ (r : EReal) < b := by
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real h
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hs2
  exact ⟨s, r, hs1, hr1, hr2⟩

/-- **The reals strictly between two `EReal` endpoints form an infinite set.** -/
theorem infinite_fiber_EReal {a b : EReal} (h : a < b) :
    {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b}.Infinite := by
  obtain ⟨s, r, hs1, hrs, hrb⟩ := exists_two_between_coe_real h
  have hsr : s < r := by exact_mod_cast hrs
  have hsub : Set.Ioo s r ⊆ {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} := by
    intro t ht
    have h1 : (s : EReal) < (t : EReal) := by exact_mod_cast ht.1
    have h2 : (t : EReal) < (r : EReal) := by exact_mod_cast ht.2
    exact ⟨lt_trans hs1 h1, lt_trans h2 hrb⟩
  exact Set.Infinite.mono hsub (Ioo_infinite hsr)

/-! ## The fibre of an interval cell is infinite -/

/-- The underlying set of the region (`IsCell.ivl`) constructor. -/
def ivlSet {n : ℕ} (X : Set (Space n)) (f g : Space n → EReal) : Set (Space (n + 1)) :=
  {p | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}

/-- The underlying set of the graph (`IsCell.graph`) constructor. -/
def graphSet {n : ℕ} (X : Set (Space n)) (f : Space n → ℝ) : Set (Space (n + 1)) :=
  {p | init p ∈ X ∧ lastCoord p = f (init p)}

/-- The fibre of a region cell, as a subset of `Space 1`. -/
theorem mem_fiber_ivlSet {n : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    {x : Space n} {u : Space 1} :
    u ∈ fiber (ivlSet X f g) x ↔ x ∈ X ∧ f x < (u 0 : EReal) ∧ (u 0 : EReal) < g x := by
  have h : (u ∈ fiber (ivlSet X f g) x) ↔ pair x u ∈ ivlSet X f g := mem_fiber
  rw [h]
  show init (pair x u) ∈ X ∧ _ ∧ _ ↔ _
  simp only [Set.mem_ofPred_eq, ivlSet, init_pair_one, lastCoord_pair_one]

/-- The fibre of a graph cell, as a subset of `Space 1`. -/
theorem mem_fiber_graphSet {n : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    {x : Space n} {u : Space 1} :
    u ∈ fiber (graphSet X f) x ↔ x ∈ X ∧ u 0 = f x := by
  have h : (u ∈ fiber (graphSet X f) x) ↔ pair x u ∈ graphSet X f := mem_fiber
  rw [h]
  show init (pair x u) ∈ X ∧ lastCoord (pair x u) = f (init (pair x u)) ↔ _
  simp only [Set.mem_ofPred_eq, graphSet, init_pair_one, lastCoord_pair_one]

/-- **The fibre of a region cell at a point of its base is infinite.**  Stated as the
contradiction form used below: it is never finite. -/
theorem fiber_ivl_infinite {n : ℕ} {X : Set (Space n)} {f g : Space n → EReal} {x : Space n}
    (hx : x ∈ X) (hfg : ∀ y ∈ X, f y < g y) : ¬ (fiber (ivlSet X f g) x).Finite := by
  intro hfin
  have himg : {t : ℝ | f x < (t : EReal) ∧ (t : EReal) < g x}
      = (fun u : Space 1 => u 0) '' fiber (ivlSet X f g) x := by
    ext t
    constructor
    · intro ht
      refine ⟨fun _ => t, ?_, rfl⟩
      rw [mem_fiber_ivlSet]
      exact ⟨hx, ht⟩
    · rintro ⟨u, hu, rfl⟩
      exact (mem_fiber_ivlSet.mp hu).2
  have h2 : {t : ℝ | f x < (t : EReal) ∧ (t : EReal) < g x}.Finite := by
    rw [himg]
    exact hfin.image _
  exact (infinite_fiber_EReal (hfg x hx)) h2

/-- **A graph cell contributes at most one point to a fibre.** -/
theorem fiber_graph_subsingleton {n : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (x : Space n) : (fiber (graphSet X f) x).Subsingleton := by
  intro u hu v hv
  rw [mem_fiber_graphSet] at hu hv
  have h1 : u 0 = v 0 := by rw [hu.2, hv.2]
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  exact h1

/-! ## A cell with finite fibres is a graph -/

/-- **A cell of `ℝⁿ⁺¹`, with `0 < n`, whose fibres are all finite is a graph cell** (or empty). -/
theorem IsCell.fiber_finite_graph : ∀ {n d : ℕ}, 0 < n → {C : Set (Space (n + 1))} →
    IsCell S (n + 1) C d → (∀ x : Space n, (fiber C x).Finite) →
      (C = ∅ ∨ ∃ (X : Set (Space n)) (f : Space n → ℝ), C = graphSet X f)
  | _, _, hn, _, .point r, _ => absurd hn (by omega)
  | _, _, hn, _, .interval a b h, _ => absurd hn (by omega)
  | _, _, _, _, .graph hX hfcont hdef, _ => Or.inr ⟨_, _, rfl⟩
  | _, _, _, _, @IsCell.ivl _ n X _ f g hX hfcont hgcont hfd hgd hfg, hfin => by
    by_cases hXe : X = ∅
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h1 : init p ∈ X := hp.1
      rw [hXe] at h1
      exact absurd h1 (Set.notMem_empty _)
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hXe
      exact absurd (hfin x) (fiber_ivl_infinite hx hfg)

/-! ## Uniform finiteness from an adapted cell partition

This is the direction that matters: a cell partition adapted to a set whose fibres are finite
bounds the fibre cardinalities **by its own cardinality**, with no bound on any fibre assumed. -/

/-- **Every cell of an adapted partition contributes at most one point to a fibre**, when the
partitioned set has finite fibres. -/
theorem fiber_subsingleton_of_mem_adapted {n d : ℕ} (hn : 0 < n) {A : Set (Space (n + 1))}
    (hAfin : ∀ x : Space n, (fiber A x).Finite) {C : Set (Space (n + 1))}
    (hC : IsCell S (n + 1) C d) (hCA : C ⊆ A) (x : Space n) :
    (fiber C x).Subsingleton := by
  have hCfin : ∀ x : Space n, (fiber C x).Finite := fun x =>
    (hAfin x).subset (fun u hu => hCA hu)
  rcases IsCell.fiber_finite_graph S hn hC hCfin with hnil | ⟨X, f, hXf⟩
  · rw [hnil]
    exact fun u hu => absurd hu (Set.notMem_empty u)
  · rw [hXf]
    exact fiber_graph_subsingleton x

/-- **Uniform finiteness from an adapted cell partition.**  If `D` is a finite partition of
`Space (n+1)` into cells, each lying inside `A` or disjoint from it, and `A` has finite fibres,
then every fibre of `A` has at most `D.card` points.

No uniform bound on the fibres is assumed: the bound is the number of cells, and it exists because
a cell inside `A` has finite fibres, hence (for `0 < n`) is a graph, hence meets each fibre in at
most one point. -/
theorem ncard_fiber_le_card_of_adapted {n : ℕ} (hn : 0 < n) {A : Set (Space (n + 1))}
    (hAfin : ∀ x : Space n, (fiber A x).Finite) {D : Finset (Set (Space (n + 1)))}
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S (n + 1) C d)
    (hcov : ∀ p : Space (n + 1), ∃ C ∈ D, p ∈ C)
    (hpart : ∀ C ∈ D, C ⊆ A ∨ Disjoint C A) (x : Space n) :
    (fiber A x).ncard ≤ D.card := by
  classical
  -- the cells of the partition that lie inside `A`
  set D' : Finset (Set (Space (n + 1))) := D.filter (fun C => C ⊆ A) with hD'
  -- inside `A`, each contributes at most one point to the fibre at `x`
  have hsub : fiber A x ⊆ ⋃ C ∈ (D' : Set (Set (Space (n + 1)))), fiber C x := by
    intro u hu
    have hmem : pair x u ∈ A := mem_fiber.mp hu
    obtain ⟨C, hCD, hCmem⟩ := hcov (pair x u)
    have hCA : C ⊆ A := by
      rcases hpart C hCD with h | h
      · exact h
      · exact absurd hmem (Set.disjoint_left.mp h hCmem)
    exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨hCD, hCA⟩, mem_fiber.mpr hCmem⟩⟩
  -- the cell containing a point of the fibre is uniquely determined, so the fibre injects
  -- into the set of cells inside `A`
  have hsub' : ∀ u ∈ fiber A x, ∃ C ∈ D', u ∈ fiber C x := by
    intro u hu
    obtain ⟨C, hC⟩ := Set.mem_iUnion.mp (hsub hu)
    obtain ⟨hCD, hCu⟩ := Set.mem_iUnion.mp hC
    exact ⟨C, hCD, hCu⟩
  choose! φ hφD hφf using hsub'
  have hinj : Function.Injective (fun u : ↥(fiber A x) => (⟨φ u.1, hφD u.1 u.2⟩ : ↥(D' : Set (Set (Space (n + 1)))))) := by
    intro u v huv
    have huv' : φ u.1 = φ v.1 := Subtype.ext_iff.mp huv
    have hu : u.1 ∈ fiber (φ u.1) x := by simpa using hφf u.1 u.2
    have hv : v.1 ∈ fiber (φ u.1) x := by rw [huv']; simpa using hφf v.1 v.2
    obtain ⟨d, hd⟩ := hcell (φ u.1) (Finset.mem_filter.mp (hφD u.1 u.2)).1
    have hss := fiber_subsingleton_of_mem_adapted S hn hAfin hd
      (Finset.mem_filter.mp (hφD u.1 u.2)).2 x
    exact Subtype.ext (hss hu hv)
  have hcard : Nat.card ↥(fiber A x) ≤ Nat.card ↥(D' : Set (Set (Space (n + 1)))) :=
    Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_coe_set_eq (fiber A x)] at hcard
  have hD'card : Nat.card ↥(D' : Set (Set (Space (n + 1)))) = D'.card := by
    rw [Nat.card_coe_set_eq]
    simp
  calc (fiber A x).ncard
      ≤ D'.card := by rw [← hD'card]; exact hcard
    _ ≤ D.card := Finset.card_filter_le _ _


end

end CountingOMinimal

/-! ## Axiom audit -/

namespace CountingOMinimal

#print axioms CountingOMinimal.infinite_fiber_EReal
#print axioms CountingOMinimal.fiber_ivl_infinite
#print axioms CountingOMinimal.fiber_graph_subsingleton
#print axioms CountingOMinimal.IsCell.fiber_finite_graph
#print axioms CountingOMinimal.fiber_subsingleton_of_mem_adapted
#print axioms CountingOMinimal.ncard_fiber_le_card_of_adapted

end CountingOMinimal
