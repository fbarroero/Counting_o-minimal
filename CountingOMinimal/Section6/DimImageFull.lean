/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.DimImageLowIndex
import CountingOMinimal.Section3.C1Band
import CountingOMinimal.Section3.CellGeometry

/-!
# §3: cells cannot be compressed — `DimImageLowerBoundPos` proved

**van den Dries, Tame Topology, 4.1.3(iv)**, in the positive-target form the tree needs: for `0 < k`,
a definable injection on a cell of index `e` cannot lower the dimension below `e`.

* `interior_image_nonempty_of_definable_injOn_fullCell` — **Coste's interior-image lemma** for a
  full-index cell: the image of a definable injection on it has nonempty interior, by strong
  induction on the ambient dimension;
* `not_injective_continuous_definable_of_lt` — no continuous definable injection from `Space n` into
  `Space m` with `m < n`, given the same-dimensional interior statement one level down (slice
  through `0`);
* `dimImageLowerBoundPos_full_index` — a full-index cell cannot be compressed: decompose the image,
  refine the source against that decomposition, use piecewise continuity and the openness of
  full-index cells;
* **`dimImageLowerBoundPos (S) : DimImageLowerBoundPos S`** — the general case, by charting an
  arbitrary cell with `IsCell.exists_definableCellChart` and reducing to `Space e`.

Consequences: `Section6/OrthogonalResolved.lean` derives the orthogonal dimension residual, and with
it versions of Lemma 6.2 and Proposition 6.1 whose dimension input is discharged.
-/

open Set Function Filter
open scoped Topology

namespace CountingOMinimal

noncomputable section

/-- A continuous map on a product cannot be injective if a fixed-coordinate
slice has interior and the fixed coordinate is not isolated. -/
theorem not_injective_of_slice_interior {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {g : X × Y → Z} (hg : Continuous g) (a : Y) [NeBot (𝓝[≠] a)]
    (hInterior : (interior (range fun x => g (x, a))).Nonempty) : ¬ Injective g := by
  intro hInj
  obtain ⟨z, hz⟩ := hInterior
  obtain ⟨b, hb⟩ := interior_subset hz
  change g (b, a) = z at hb
  let V := (fun y => g (b, y)) ⁻¹' interior (range fun x => g (x, a))
  have hV : IsOpen V := isOpen_interior.preimage
    (hg.comp (continuous_const.prodMk continuous_id))
  have ha : a ∈ V := by
    change g (b, a) ∈ interior (range fun x => g (x, a))
    rwa [hb]
  have hEq : V = {a} := by
    apply Subset.antisymm
    · intro y hy
      have hy' : g (b, y) ∈ range fun x => g (x, a) := interior_subset hy
      obtain ⟨x, hx⟩ := hy'
      exact (congrArg Prod.snd (hInj hx)).symm
    · simpa only [singleton_subset_iff] using ha
  exact not_isOpen_singleton a (hEq ▸ hV)

/-- Every positive-dimensional coordinate space, as a full-index cell. -/
theorem isCell_univ_full (S : OMinStructure) : ∀ n : ℕ,
    IsCell S (n + 1) (univ : Set (Space (n + 1))) (n + 1)
  | 0 => by
    have h : IsCell S 1 {x : Space 1 | (⊥ : EReal) < (x 0 : EReal) ∧
        (x 0 : EReal) < ⊤} 1 := IsCell.interval ⊥ ⊤ (by simp)
    convert h using 1
    ext x
    simp
  | n + 1 => by
    let f : Space (n + 1) → EReal := fun _ => ⊥
    let g : Space (n + 1) → EReal := fun _ => ⊤
    have hfd : S.Definable (n + 1 + 1)
        {p : Space (n + 1 + 1) | init p ∈ (univ : Set (Space (n + 1))) ∧
          f (init p) = (lastCoord p : EReal)} := by
      have he : {p : Space (n + 1 + 1) | init p ∈ (univ : Set (Space (n + 1))) ∧
          f (init p) = (lastCoord p : EReal)} = ∅ := by
        ext p
        simp [f]
      rw [he]
      exact S.definable_empty _
    have hgd : S.Definable (n + 1 + 1)
        {p : Space (n + 1 + 1) | init p ∈ (univ : Set (Space (n + 1))) ∧
          g (init p) = (lastCoord p : EReal)} := by
      have he : {p : Space (n + 1 + 1) | init p ∈ (univ : Set (Space (n + 1))) ∧
          g (init p) = (lastCoord p : EReal)} = ∅ := by
        ext p
        simp [g]
      rw [he]
      exact S.definable_empty _
    have h := IsCell.ivl (isCell_univ_full S n) (f := f) (g := g)
      continuous_const.continuousOn continuous_const.continuousOn hfd hgd
      (fun _ _ => by simp [f, g])
    convert h using 1
    ext p
    simp [f, g]

/-- The graph of `x ↦ (x,0)` is definable. -/
theorem dmapOn_pair_zero (S : OMinStructure) (m r : ℕ) :
    DMapOn S univ (fun x : Space m => pair x (0 : Space r)) := by
  have hzero : ∀ {N : ℕ} (i : Fin N), S.Definable N {x : Space N | x i = 0} := by
    intro N i
    have h := S.semialgebraic N
      (IsSemialgebraic.zero (MvPolynomial.X i : MvPolynomial (Fin N) ℝ))
    convert h using 2
    ext x
    simp
  let A : Set (Space (m + (m + r))) := ⋂ j ∈ (Finset.univ : Finset (Fin m)),
    {q : Space (m + (m + r)) |
      q (Fin.natAdd m (Fin.castAdd r j)) = q (Fin.castAdd (m + r) j)}
  let B : Set (Space (m + (m + r))) := ⋂ j ∈ (Finset.univ : Finset (Fin r)),
    {q : Space (m + (m + r)) | q (Fin.natAdd m (Fin.natAdd m j)) = 0}
  have hA : S.Definable (m + (m + r)) A := by
    exact definable_coordEqs S Finset.univ
      (fun j : Fin m => Fin.natAdd m (Fin.castAdd r j))
      (fun j : Fin m => Fin.castAdd (m + r) j)
  have hB : S.Definable (m + (m + r)) B := by
    exact definable_biInter S Finset.univ
      (fun j : Fin r => {q : Space (m + (m + r)) |
        q (Fin.natAdd m (Fin.natAdd m j)) = 0})
      (fun j _ => hzero (Fin.natAdd m (Fin.natAdd m j)))
  have hAB := lemma_3_1_i_proof S hA hB
  rw [DMapOn]
  convert hAB using 2
  ext q
  change (fst q ∈ (univ : Set (Space m)) ∧ snd q = pair (fst q) 0) ↔ q ∈ A ∩ B
  constructor
  · rintro ⟨-, hq⟩
    have hfirst : ∀ j : Fin m,
        q (Fin.natAdd m (Fin.castAdd r j)) = q (Fin.castAdd (m + r) j) := by
      intro j
      simpa [snd, fst, pair] using congrFun hq (Fin.castAdd r j)
    have hlast : ∀ j : Fin r, q (Fin.natAdd m (Fin.natAdd m j)) = 0 := by
      intro j
      simpa [snd, pair] using congrFun hq (Fin.natAdd m j)
    constructor
    · simp only [A, mem_iInter]
      intro j _
      exact hfirst j
    · simp only [B, mem_iInter]
      intro j _
      exact hlast j
  · rintro ⟨hqA, hqB⟩
    refine ⟨mem_univ _, ?_⟩
    simp only [A, mem_iInter] at hqA
    simp only [B, mem_iInter] at hqB
    funext i
    by_cases hi : (i : ℕ) < m
    · let j : Fin m := ⟨i, hi⟩
      have hji : i = Fin.castAdd r j := Fin.ext (by simp [j])
      rw [hji]
      simpa [snd, fst, pair] using hqA j (Finset.mem_univ j)
    · let j : Fin r := ⟨(i : ℕ) - m, by omega⟩
      have hji : i = Fin.natAdd m j := by
        apply Fin.ext
        change (i : ℕ) = m + ((i : ℕ) - m)
        omega
      rw [hji]
      simpa [snd, pair] using hqB j (Finset.mem_univ j)


/-- There is no continuous definable injection into a strictly smaller coordinate
space, given the same-dimensional interior statement in the lower dimension. -/
theorem not_injective_continuous_definable_of_lt (S : OMinStructure)
    {m n : ℕ} (hmn : m < n) {g : Space n → Space m}
    (hg : DMapOn S univ g) (hc : Continuous g)
    (hInd : ∀ {f : Space m → Space m}, DMapOn S univ f → Injective f →
      (interior (range f)).Nonempty) : ¬ Injective g := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  have hr : 0 < r := by omega
  letI : Nontrivial (Space r) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrFun h ⟨0, hr⟩)⟩⟩
  let e := Fin.appendHomeomorph (X := ℝ) m r
  intro hi
  have hGe : Injective (g ∘ e) := hi.comp e.injective
  let f : Space m → Space m := fun x => g (pair x (0 : Space r))
  have hEq (x : Space m) : (g ∘ e) (x, 0) = f x := rfl
  have hF : DMapOn S univ f := definableMap_comp S (dmapOn_pair_zero S m r) hg
    (fun _ _ => mem_univ _)
  have hInjF : Injective f := by
    intro x y heq
    exact congrArg Prod.fst (hGe ((hEq x).trans (heq.trans (hEq y).symm)))
  exact not_injective_of_slice_interior (hc.comp e.continuous) (0 : Space r)
    (hInd hF hInjF) hGe


/-- Coste's interior-image lemma, for a full-index cell. -/
theorem interior_image_nonempty_of_definable_injOn_fullCell (S : OMinStructure) :
    ∀ (n : ℕ) (A : Set (Space n)), IsCell S n A n →
      ∀ (f : Space n → Space n), S.IsDefinableOn A f → InjOn f A →
        (interior (f '' A)).Nonempty := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA f hf hi
    by_contra hEmpty
    have hn : 0 < n := isCell_pos hA
    have hAdef : S.Definable n A := IsCell.definable S hA
    have himage : S.Definable n (f '' A) := (lemma_3_8_i_proof S hf).2
    obtain ⟨E, hEcell, hEdisj, hEcover, hEpart⟩ :=
      cellDecomposition_pos_unconditional (S := S) n hn (f '' A) himage
    let F : Space n → Space n := piecewiseMap A f 0
    have hfD : DMapOn S A f := hf
    have hzero : DMapOn S Aᶜ (fun _ : Space n => (0 : Space n)) :=
      dmapOn_const S (S.definable_compl n hAdef) 0
    have hF : DMapOn S univ F := definableMap_piecewise S hfD hzero
    have hFgraph : S.Definable (n + n) (graphOf F) := graphOf_of_dmapOn_univ hF
    let As : Finset (Set (Space n)) := E.image (fun C => {x | F x ∈ C})
    let fs : Finset (Space n → ℝ) := Finset.univ.image (fun i : Fin n => fun x => F x i)
    have hAs : ∀ P ∈ As, S.Definable n P := by
      intro P hP
      change P ∈ E.image (fun C => {x | F x ∈ C}) at hP
      obtain ⟨C, hCE, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨d, hC⟩ := hEcell C hCE
      simpa using definableMap_preimage S hF (IsCell.definable S hC)
    have hfs : ∀ q ∈ fs, S.Definable (n + 1) (graphOn q) := by
      intro q hq
      change q ∈ Finset.univ.image (fun i : Fin n => fun x => F x i) at hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
      exact definable_graphOn_coordinate S hFgraph i
    have hpc : PiecewiseContinuity S n := by
      simpa only [Nat.sub_add_cancel hn] using
        (piecewiseContinuity_succ_unconditional (S := S) (n - 1))
    obtain ⟨D, ⟨hDcell, hDdisj, hDcover, hApart⟩, hPrepart, hcont⟩ :=
      (refinedBase_of_piecewiseContinuity hpc) As fs A hAs hfs hAdef
    have hAopen : IsOpen A := (isCell_isOpen_iff S hA).mpr rfl
    obtain ⟨x, hxA, B, hBD, hxB, dB, hB, hdB, hBopen⟩ :=
      exists_mem_open_of_fullCellSet S D hDcell hDcover hAopen (IsCell.nonempty hA)
    have hBA : B ⊆ A := by
      rcases hApart B hBD with hBA | hdisj
      · exact hBA
      · exact absurd (Set.disjoint_left.mp hdisj hxB hxA) not_false
    subst dB
    obtain ⟨C, hCE, hxC⟩ := hEcover (f x)
    have hCimage : C ⊆ f '' A := by
      rcases hEpart C hCE with hsub | hdisj
      · exact hsub
      · exact absurd (Set.disjoint_left.mp hdisj hxC ⟨x, hxA, rfl⟩) not_false
    obtain ⟨d, hC⟩ := hEcell C hCE
    have hd : d < n := by
      rcases isCell_dimension_dichotomy S hC with hfull | hlow
      · exfalso
        obtain ⟨z, hz⟩ := IsCell.nonempty hC
        apply hEmpty
        exact ⟨z, interior_maximal hCimage hfull.2 hz⟩
      · exact hlow.1
    let cB := Classical.choose (IsCell.exists_definableCellChart (S := S) hB)
    let cC := Classical.choose (IsCell.exists_definableCellChart (S := S) hC)
    have hcB : S.Definable (n + n) (graphOf cB.φ) :=
      (Classical.choose_spec (IsCell.exists_definableCellChart (S := S) hB))
    have hcC : S.Definable (d + n) (graphOf cC.φ) :=
      (Classical.choose_spec (IsCell.exists_definableCellChart (S := S) hC))
    have hPmem : {x | F x ∈ C} ∈ As := by
      change {x | F x ∈ C} ∈ E.image (fun C => {x | F x ∈ C})
      exact Finset.mem_image.mpr ⟨C, hCE, rfl⟩
    have hxF : F x ∈ C := by simpa [F, piecewiseMap_of_mem hxA] using hxC
    have hBCpre : B ⊆ {x | F x ∈ C} := by
      rcases hPrepart {x | F x ∈ C} hPmem B hBD with hsub | hdisj
      · exact hsub
      · exact absurd (Set.disjoint_left.mp hdisj hxB hxF) not_false
    have hBC : MapsTo f B C := by
      intro y hy
      have hFy := hBCpre hy
      simpa [F, piecewiseMap_of_mem (hBA hy)] using hFy
    have hFcont : ContinuousOn f B := by
      apply continuousOn_pi.mpr
      intro i
      have himem : (fun x => F x i) ∈ fs := by
        change (fun x => F x i) ∈ Finset.univ.image (fun i : Fin n => fun x => F x i)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      have hic := hcont B hBD (fun x => F x i) himem
      exact hic.congr (fun y hy => by simp [F, piecewiseMap_of_mem (hBA hy)])
    let G : Space n → Space d := fun u => cC.ψ (f (cB.φ u))
    have hφ : DMapOn S univ cB.φ := dmapOn_univ_of_graphOf hcB
    have hfB : DMapOn S B f := definableMap_restrict S (IsCell.definable S hB) hfD hBA
    have hfφ : DMapOn S univ (fun u => f (cB.φ u)) :=
      definableMap_comp S hφ hfB (fun u _ => cB.mapsTo (mem_univ u))
    have hmap : MapsTo (fun u => f (cB.φ u)) univ C :=
      hBC.comp cB.mapsTo
    have hψ : DMapOn S C cC.ψ := BandStep.dmapOn_cellChart_inverse cC hcC
    have hG : DMapOn S univ G := definableMap_comp S hfφ hψ (fun u _ => hmap (mem_univ u))
    have hfφcont : ContinuousOn (fun u => f (cB.φ u)) univ :=
      hFcont.comp cB.contφ.continuousOn (fun u _ => cB.mapsTo (mem_univ u))
    have hGcont : Continuous G := continuousOn_univ.mp
      (cC.contψ.comp hfφcont (fun u _ => hmap (mem_univ u)))
    have hψinj : InjOn cC.ψ C := by
      intro a ha b hb hab
      have heq := congrArg cC.φ hab
      rwa [cC.right a ha, cC.right b hb] at heq
    have hGinj : Injective G := by
      intro u v huv
      have hfeq : f (cB.φ u) = f (cB.φ v) :=
        hψinj (hmap (mem_univ u)) (hmap (mem_univ v)) huv
      have hφue : cB.φ u = cB.φ v :=
        hi (hBA (cB.mapsTo (mem_univ u))) (hBA (cB.mapsTo (mem_univ v))) hfeq
      rw [← cB.left u, ← cB.left v, hφue]
    have hno : ¬ Injective G := not_injective_continuous_definable_of_lt S hd hG hGcont (by
      intro q hq hqinj
      by_cases hd0 : d = 0
      · subst d
        have hrange : range q = univ := by
          apply eq_univ_of_forall
          intro y
          exact ⟨0, Subsingleton.elim _ _⟩
        rw [hrange, interior_univ]
        exact ⟨q 0, mem_univ _⟩
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
        have hcell : IsCell S d (univ : Set (Space d)) d := by
          have hdd : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
          rw [← hdd]
          exact isCell_univ_full S (d - 1)
        have hrec := ih d hd univ hcell q hq hqinj.injOn
        simpa only [image_univ] using hrec)
    exact hno hGinj


/-- A full-index cell cannot be compressed by a definable injection. -/
theorem dimImageLowerBoundPos_full_index (S : OMinStructure) {n k : ℕ}
    (hk : 0 < k) (A : Set (Space n)) (hA : IsCell S n A n)
    (g : Space n → Space k) (hg : S.IsDefinableOn A g) (hinj : InjOn g A) :
    (n : WithBot ℕ) ≤ dim S k (g '' A) := by
  classical
  by_contra hdim
  have hn : 0 < n := isCell_pos hA
  have hAdef : S.Definable n A := IsCell.definable S hA
  have himage : S.Definable k (g '' A) := (lemma_3_8_i_proof S hg).2
  obtain ⟨E, hEcell, hEdisj, hEcover, hEpart⟩ :=
    cellDecomposition_pos_unconditional (S := S) k hk (g '' A) himage
  let F : Space n → Space k := piecewiseMap A g 0
  have hgD : DMapOn S A g := hg
  have hzero : DMapOn S Aᶜ (fun _ : Space n => (0 : Space k)) :=
    dmapOn_const S (S.definable_compl n hAdef) 0
  have hF : DMapOn S univ F := definableMap_piecewise S hgD hzero
  have hFgraph : S.Definable (n + k) (graphOf F) := graphOf_of_dmapOn_univ hF
  let As : Finset (Set (Space n)) := E.image (fun C => {x | F x ∈ C})
  let fs : Finset (Space n → ℝ) := Finset.univ.image (fun i : Fin k => fun x => F x i)
  have hAs : ∀ P ∈ As, S.Definable n P := by
    intro P hP
    change P ∈ E.image (fun C => {x | F x ∈ C}) at hP
    obtain ⟨C, hCE, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨d, hC⟩ := hEcell C hCE
    simpa using definableMap_preimage S hF (IsCell.definable S hC)
  have hfs : ∀ q ∈ fs, S.Definable (n + 1) (graphOn q) := by
    intro q hq
    change q ∈ Finset.univ.image (fun i : Fin k => fun x => F x i) at hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    exact definable_graphOn_coordinate S hFgraph i
  have hpc : PiecewiseContinuity S n := by
    simpa only [Nat.sub_add_cancel hn] using
      (piecewiseContinuity_succ_unconditional (S := S) (n - 1))
  obtain ⟨D, ⟨hDcell, hDdisj, hDcover, hApart⟩, hPrepart, hcont⟩ :=
    (refinedBase_of_piecewiseContinuity hpc) As fs A hAs hfs hAdef
  have hAopen : IsOpen A := (isCell_isOpen_iff S hA).mpr rfl
  obtain ⟨x, hxA, B, hBD, hxB, dB, hB, hdB, hBopen⟩ :=
    exists_mem_open_of_fullCellSet S D hDcell hDcover hAopen (IsCell.nonempty hA)
  have hBA : B ⊆ A := by
    rcases hApart B hBD with hBA | hdisj
    · exact hBA
    · exact absurd (Set.disjoint_left.mp hdisj hxB hxA) not_false
  subst dB
  obtain ⟨C, hCE, hxC⟩ := hEcover (g x)
  have hCimage : C ⊆ g '' A := by
    rcases hEpart C hCE with hsub | hdisj
    · exact hsub
    · exact absurd (Set.disjoint_left.mp hdisj hxC ⟨x, hxA, rfl⟩) not_false
  obtain ⟨d, hC⟩ := hEcell C hCE
  have hd : d < n := by
    by_contra hd'
    have hnd : n ≤ d := by omega
    apply hdim
    have hn' : (n : WithBot ℕ) ≤ (d : WithBot ℕ) := by exact_mod_cast hnd
    exact hn'.trans (le_dim_of_cell hC hCimage)
  let cB := Classical.choose (IsCell.exists_definableCellChart (S := S) hB)
  let cC := Classical.choose (IsCell.exists_definableCellChart (S := S) hC)
  have hcB : S.Definable (n + n) (graphOf cB.φ) :=
    Classical.choose_spec (IsCell.exists_definableCellChart (S := S) hB)
  have hcC : S.Definable (d + k) (graphOf cC.φ) :=
    Classical.choose_spec (IsCell.exists_definableCellChart (S := S) hC)
  have hPmem : {x | F x ∈ C} ∈ As := by
    change {x | F x ∈ C} ∈ E.image (fun C => {x | F x ∈ C})
    exact Finset.mem_image.mpr ⟨C, hCE, rfl⟩
  have hxF : F x ∈ C := by simpa [F, piecewiseMap_of_mem hxA] using hxC
  have hBCpre : B ⊆ {x | F x ∈ C} := by
    rcases hPrepart {x | F x ∈ C} hPmem B hBD with hsub | hdisj
    · exact hsub
    · exact absurd (Set.disjoint_left.mp hdisj hxB hxF) not_false
  have hBC : MapsTo g B C := by
    intro y hy
    have hFy := hBCpre hy
    simpa [F, piecewiseMap_of_mem (hBA hy)] using hFy
  have hFcont : ContinuousOn g B := by
    apply continuousOn_pi.mpr
    intro i
    have himem : (fun x => F x i) ∈ fs := by
      change (fun x => F x i) ∈ Finset.univ.image (fun i : Fin k => fun x => F x i)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hic := hcont B hBD (fun x => F x i) himem
    exact hic.congr (fun y hy => by simp [F, piecewiseMap_of_mem (hBA hy)])
  let G : Space n → Space d := fun u => cC.ψ (g (cB.φ u))
  have hφ : DMapOn S univ cB.φ := dmapOn_univ_of_graphOf hcB
  have hgB : DMapOn S B g := definableMap_restrict S (IsCell.definable S hB) hgD hBA
  have hgφ : DMapOn S univ (fun u => g (cB.φ u)) :=
    definableMap_comp S hφ hgB (fun u _ => cB.mapsTo (mem_univ u))
  have hmap : MapsTo (fun u => g (cB.φ u)) univ C := hBC.comp cB.mapsTo
  have hψ : DMapOn S C cC.ψ := BandStep.dmapOn_cellChart_inverse cC hcC
  have hG : DMapOn S univ G := definableMap_comp S hgφ hψ (fun u _ => hmap (mem_univ u))
  have hgφcont : ContinuousOn (fun u => g (cB.φ u)) univ :=
    hFcont.comp cB.contφ.continuousOn (fun u _ => cB.mapsTo (mem_univ u))
  have hGcont : Continuous G := continuousOn_univ.mp
    (cC.contψ.comp hgφcont (fun u _ => hmap (mem_univ u)))
  have hψinj : InjOn cC.ψ C := by
    intro a ha b hb hab
    have heq := congrArg cC.φ hab
    rwa [cC.right a ha, cC.right b hb] at heq
  have hGinj : Injective G := by
    intro u v huv
    have hgeq : g (cB.φ u) = g (cB.φ v) :=
      hψinj (hmap (mem_univ u)) (hmap (mem_univ v)) huv
    have hφue : cB.φ u = cB.φ v :=
      hinj (hBA (cB.mapsTo (mem_univ u))) (hBA (cB.mapsTo (mem_univ v))) hgeq
    rw [← cB.left u, ← cB.left v, hφue]
  have hno : ¬ Injective G := not_injective_continuous_definable_of_lt S hd hG hGcont (by
    intro q hq hqinj
    by_cases hd0 : d = 0
    · subst d
      have hrange : range q = univ := by
        apply eq_univ_of_forall
        intro y
        exact ⟨0, Subsingleton.elim _ _⟩
      rw [hrange, interior_univ]
      exact ⟨q 0, mem_univ _⟩
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      have hcell : IsCell S d (univ : Set (Space d)) d := by
        have hdd : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
        rw [← hdd]
        exact isCell_univ_full S (d - 1)
      have hrec := interior_image_nonempty_of_definable_injOn_fullCell S d univ hcell q hq hqinj.injOn
      simpa only [image_univ] using hrec)
  exact hno hGinj


/-- **The positive-target cell-image lower bound, in full generality.**
Every cell of index `e` is charted by `Space e`; chart composition reduces the
claim to the full-index theorem above. -/
theorem dimImageLowerBoundPos (S : OMinStructure) : DimImageLowerBoundPos S := by
  classical
  intro n k hk C e hC g hg hinj
  by_cases he0 : e = 0
  · subst e
    exact dimImageLowerBoundPos_index_zero S hk C hC g hg hinj
  · obtain ⟨c, hc⟩ := IsCell.exists_definableCellChart (S := S) hC
    have hepos : 0 < e := Nat.pos_of_ne_zero he0
    have hfull : IsCell S e (univ : Set (Space e)) e := by
      have he : e - 1 + 1 = e := Nat.sub_add_cancel hepos
      rw [← he]
      exact isCell_univ_full S (e - 1)
    have hφ : DMapOn S univ c.φ := dmapOn_univ_of_graphOf hc
    have hgD : DMapOn S C g := hg
    have hcomp : DMapOn S univ (fun u => g (c.φ u)) :=
      definableMap_comp S hφ hgD (fun u _ => c.mapsTo (mem_univ u))
    have hcomp' : S.IsDefinableOn (univ : Set (Space e)) (fun u => g (c.φ u)) := hcomp
    have hinjcomp : InjOn (fun u => g (c.φ u)) univ := by
      intro u _ v _ huv
      have hφeq : c.φ u = c.φ v :=
        hinj (c.mapsTo (mem_univ u)) (c.mapsTo (mem_univ v)) huv
      rw [← c.left u, ← c.left v, hφeq]
    have hbound := dimImageLowerBoundPos_full_index S hk univ hfull
      (fun u => g (c.φ u)) hcomp' hinjcomp
    have himage : (fun u => g (c.φ u)) '' univ = g '' C := by
      ext y
      constructor
      · rintro ⟨u, -, rfl⟩
        exact ⟨c.φ u, c.mapsTo (mem_univ u), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨u, hu⟩ := c.surjOn x hx
        exact ⟨u, mem_univ _, by change g (c.φ u) = g x; rw [hu]⟩
    rwa [himage] at hbound

end
end CountingOMinimal

#print axioms CountingOMinimal.not_injective_of_slice_interior
#print axioms CountingOMinimal.isCell_univ_full
#print axioms CountingOMinimal.dmapOn_pair_zero
#print axioms CountingOMinimal.not_injective_continuous_definable_of_lt
#print axioms CountingOMinimal.interior_image_nonempty_of_definable_injOn_fullCell
#print axioms CountingOMinimal.dimImageLowerBoundPos_full_index
#print axioms CountingOMinimal.dimImageLowerBoundPos
