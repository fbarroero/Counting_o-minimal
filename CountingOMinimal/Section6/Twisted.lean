/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.GraphDim
import CountingOMinimal.Section3.Section6Definability

/-!
# The twisted family `Z' = {(φ,T,x) : φ ∈ O_n(ℝ) ∧ (φ,T,φx) ∈ G}` of Lemma 6.2, and its exact fibre identities: `φ(Z'_{(φ,T)}) = G_{(φ,T)}` for orthogonal `φ` (with an explicit transpose

inverse), empty fibres off `O_n(ℝ)`, and clause (6.2) `Z'_{(φ,T)} ⊆ Z_T` when `G` lies in
the rotated family.
-/

namespace CountingOMinimal

open MeasureTheory Set Function

noncomputable section

/-- The rotated family from Section 6, under `(φ,T,y)`. -/
def section6Rotated {m n : ℕ} (Z : Set (Space (m + n))) :
    Set (Space (n * n + m + n)) :=
  {p | ∃ (φ : End n) (T : Space m) (y : Space n),
    p = pair (pair φ T) y ∧ φ ∈ orthogonalGroup n ∧
      y ∈ endApply φ '' fiber Z T}

/-- Pull a subset `G` of the `(φ,T,y)` space back along the fibrewise maps
`x ↦ (φ,T,φx)`, imposing orthogonality of `φ`. -/
def section6Twisted {m n : ℕ} (G : Set (Space (n * n + m + n))) :
    Set (Space (n * n + m + n)) :=
  {p | ∃ (φ : End n) (T : Space m) (x : Space n),
    p = pair (pair φ T) x ∧ φ ∈ orthogonalGroup n ∧
      pair (pair φ T) (endApply φ x) ∈ G}

/-- The Section 6 rotated family is definable. -/
theorem definable_section6Rotated (S : OMinStructure) {m n : ℕ}
    {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) :
    S.Definable (n * n + m + n) (section6Rotated Z) := by
  exact definableSet_6_2_proof S m n hZ

/-- Its fibres agree with the rotated original fibres for orthogonal `φ`. -/
theorem fiber_section6Rotated {m n : ℕ} (Z : Set (Space (m + n)))
    (φ : End n) (T : Space m) (hφ : φ ∈ orthogonalGroup n) :
    fiber (section6Rotated Z) (pair φ T) = endApply φ '' fiber Z T := by
  exact fiber_set_6_2 m n Z φ T hφ

/-- Transpose is a right inverse of an orthogonal matrix. -/
theorem endApply_transpose_rightInverse {n : ℕ} {φ : End n}
    (hφ : φ ∈ orthogonalGroup n) (y : Space n) :
    endApply φ ((toMatrix φ).transpose.mulVec y) = y := by
  have hA : toMatrix φ * (toMatrix φ).transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hφ
  change (toMatrix φ).mulVec ((toMatrix φ).transpose.mulVec y) = y
  rw [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

/-- An orthogonal endomorphism is injective. -/
theorem injective_endApply_of_mem_orthogonalGroup {n : ℕ} {φ : End n}
    (hφ : φ ∈ orthogonalGroup n) : Injective (endApply φ) := by
  intro x y hxy
  have hA : (toMatrix φ).transpose * toMatrix φ = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hφ
  have h := congrArg (toMatrix φ).transpose.mulVec hxy
  change (toMatrix φ).transpose.mulVec ((toMatrix φ).mulVec x) =
    (toMatrix φ).transpose.mulVec ((toMatrix φ).mulVec y) at h
  simpa only [Matrix.mulVec_mulVec, hA, Matrix.one_mulVec] using h

@[simp] theorem mem_fiber_section6Twisted {m n : ℕ}
    (G : Set (Space (n * n + m + n))) (φ : End n) (T : Space m) (x : Space n) :
    x ∈ fiber (section6Twisted G) (pair φ T) ↔
      φ ∈ orthogonalGroup n ∧ pair (pair φ T) (endApply φ x) ∈ G := by
  constructor
  · rintro ⟨φ', T', x', hp, hφ', hG'⟩
    have hparams := congrArg (fun q : Space (n * n + m + n) =>
      fst (m := n * n + m) (n := n) q) hp
    have hφeq := congrArg (fun q : Space (n * n + m) =>
      fst (m := n * n) (n := m) q) hparams
    have hTeq := congrArg (fun q : Space (n * n + m) =>
      snd (m := n * n) (n := m) q) hparams
    have hxeq := congrArg (fun q : Space (n * n + m + n) =>
      snd (m := n * n + m) (n := n) q) hp
    simp only [fst_pair, snd_pair] at hφeq hTeq hxeq
    subst φ'
    subst T'
    subst x'
    exact ⟨hφ', hG'⟩
  · rintro ⟨hφ, hG⟩
    exact ⟨φ, T, x, rfl, hφ, hG⟩

/-- For orthogonal `φ`, the twisted fibre maps exactly onto the fibre of `G`. -/
theorem image_fiber_section6Twisted {m n : ℕ}
    (G : Set (Space (n * n + m + n))) (φ : End n) (T : Space m)
    (hφ : φ ∈ orthogonalGroup n) :
    endApply φ '' fiber (section6Twisted G) (pair φ T) = fiber G (pair φ T) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((mem_fiber_section6Twisted G φ T x).mp hx).2
  · intro hy
    refine ⟨(toMatrix φ).transpose.mulVec y, ?_, endApply_transpose_rightInverse hφ y⟩
    apply (mem_fiber_section6Twisted G φ T _).mpr
    refine ⟨hφ, ?_⟩
    rw [endApply_transpose_rightInverse hφ]
    exact hy

/-- Off the orthogonal group the twisted fibres are empty. -/
theorem fiber_section6Twisted_of_not_mem {m n : ℕ}
    (G : Set (Space (n * n + m + n))) (φ : End n) (T : Space m)
    (hφ : φ ∉ orthogonalGroup n) :
    fiber (section6Twisted G) (pair φ T) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hφ ((mem_fiber_section6Twisted G φ T x).mp hx).1

/-- If `G` lies in the rotated family, the twisted fibres lie in the original fibres. -/
theorem fiber_section6Twisted_subset {m n : ℕ}
    {Z : Set (Space (m + n))} {G : Set (Space (n * n + m + n))}
    (hG : G ⊆ section6Rotated Z) (φ : End n) (T : Space m) :
    fiber (section6Twisted G) (pair φ T) ⊆ fiber Z T := by
  intro x hx
  rcases (mem_fiber_section6Twisted G φ T x).mp hx with ⟨hφ, hxG⟩
  have hy := hG hxG
  rcases hy with ⟨φ', T', y, hp, hφ', z, hz, hzy⟩
  have hparams := congrArg (fun q : Space (n * n + m + n) =>
    fst (m := n * n + m) (n := n) q) hp
  have hφeq := congrArg (fun q : Space (n * n + m) =>
    fst (m := n * n) (n := m) q) hparams
  have hTeq := congrArg (fun q : Space (n * n + m) =>
    snd (m := n * n) (n := m) q) hparams
  have hyeq := congrArg (fun q : Space (n * n + m + n) =>
    snd (m := n * n + m) (n := n) q) hp
  simp only [fst_pair, snd_pair] at hφeq hTeq hyeq
  subst φ'
  subst T'
  subst y
  have heq : endApply φ z = endApply φ x := hzy
  have hzx : z = x := injective_endApply_of_mem_orthogonalGroup hφ heq
  rwa [← hzx]

/-- In the extended layout `(φ,T,x,y)`, select `(φ,T,y)`. -/
def twistOutputIdx (n m : ℕ) (k : Fin (n * n + m + n)) :
    Fin (n * n + m + n + n) :=
  Fin.addCases
    (fun l : Fin (n * n + m) => Fin.castAdd n (Fin.castAdd n l))
    (fun r : Fin n => Fin.natAdd (n * n + m + n) r) k

/-- Equation `y i = (φx) i` in the extended layout `(φ,T,x,y)`. -/
def twistRowPoly (n m : ℕ) (i : Fin n) :
    MvPolynomial (Fin (n * n + m + n + n)) ℝ :=
  MvPolynomial.X (iZ n m i) -
    ∑ j : Fin n, MvPolynomial.X (iPhi n m (finProdFinEquiv (i, j))) *
      MvPolynomial.X (iY n m j)

theorem eval_twistRowPoly {m n : ℕ} (i : Fin n)
    (q : Space (n * n + m + n + n)) :
    MvPolynomial.eval q (twistRowPoly n m i) =
      q (iZ n m i) - ∑ j : Fin n,
        q (iPhi n m (finProdFinEquiv (i, j))) * q (iY n m j) := by
  simp [twistRowPoly]

theorem coord_twistOutput {m n : ℕ} (φ : End n) (T : Space m) (x y : Space n) :
    coordMap (twistOutputIdx n m) (pair (pair (pair φ T) x) y) = pair (pair φ T) y := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun r => ?_) k
  · simp [coordMap, twistOutputIdx, pair]
  · simp [coordMap, twistOutputIdx, pair]

theorem twistRow_iff {m n : ℕ} (φ : End n) (T : Space m) (x y : Space n) (i : Fin n) :
    MvPolynomial.eval (pair (pair (pair φ T) x) y) (twistRowPoly n m i) = 0 ↔
      y i = endApply φ x i := by
  rw [eval_twistRowPoly]
  have h1 : pair (pair (pair φ T) x) y (iZ n m i) = y i := set6_Z φ T x y i
  have h2 : ∀ j : Fin n, pair (pair (pair φ T) x) y
        (iPhi n m (finProdFinEquiv (i, j))) * pair (pair (pair φ T) x) y (iY n m j) =
      φ (finProdFinEquiv (i, j)) * x j := by
    intro j
    rw [set6_phi, set6_Y]
  rw [h1, Finset.sum_congr rfl (fun j _ => h2 j)]
  simp only [endApply, toMatrix, Matrix.mulVec, dotProduct]
  constructor <;> intro h <;> linarith

/-- The twisted family is definable whenever `G` is. -/
theorem definable_section6Twisted (S : OMinStructure) {m n : ℕ}
    {G : Set (Space (n * n + m + n))} (hG : S.Definable (n * n + m + n) G) :
    S.Definable (n * n + m + n) (section6Twisted G) := by
  classical
  have hGout : S.Definable (n * n + m + n + n)
      {q : Space (n * n + m + n + n) | coordMap (twistOutputIdx n m) q ∈ G} :=
    definable_coordMap_preimage S (twistOutputIdx n m) hG
  have hφ : S.Definable (n * n + m + n + n)
      {q : Space (n * n + m + n + n) | coordMap (iPhi n m) q ∈ orthogonalGroup n} :=
    definable_coordMap_preimage S (iPhi n m) (orthogonalGroup_isDefinable_proof S n)
  have hrow : ∀ i : Fin n, S.Definable (n * n + m + n + n)
      {q : Space (n * n + m + n + n) | MvPolynomial.eval q (twistRowPoly n m i) = 0} :=
    fun i => S.semialgebraic _ (IsSemialgebraic.zero (twistRowPoly n m i))
  have hrows : S.Definable (n * n + m + n + n)
      (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        {q : Space (n * n + m + n + n) | MvPolynomial.eval q (twistRowPoly n m i) = 0}) :=
    definable_biInter S _ _ (fun i _ => hrow i)
  have hAll : S.Definable (n * n + m + n + n)
      (({q : Space (n * n + m + n + n) | coordMap (twistOutputIdx n m) q ∈ G} ∩
        {q : Space (n * n + m + n + n) | coordMap (iPhi n m) q ∈ orthogonalGroup n}) ∩
        ⋂ i ∈ (Finset.univ : Finset (Fin n)),
          {q : Space (n * n + m + n + n) | MvPolynomial.eval q (twistRowPoly n m i) = 0}) :=
    lemma_3_1_i_proof S (lemma_3_1_i_proof S hGout hφ) hrows
  have hproj := definable_projLast S n hAll
  have hset : {p : Space (n * n + m + n) | ∃ y : Space n, pair p y ∈
      (({q : Space (n * n + m + n + n) | coordMap (twistOutputIdx n m) q ∈ G} ∩
        {q : Space (n * n + m + n + n) | coordMap (iPhi n m) q ∈ orthogonalGroup n}) ∩
        ⋂ i ∈ (Finset.univ : Finset (Fin n)),
          {q : Space (n * n + m + n + n) | MvPolynomial.eval q (twistRowPoly n m i) = 0})} =
      section6Twisted G := by
    ext p
    constructor
    · rintro ⟨y, ⟨hGmem, hO⟩, hrowsMem⟩
      simp only [mem_iInter, Finset.mem_univ, true_implies, mem_ofPred_eq] at hrowsMem
      let φ : End n := fst (m := n * n) (n := m) (fst (m := n * n + m) (n := n) p)
      let T : Space m := snd (m := n * n) (n := m) (fst (m := n * n + m) (n := n) p)
      let x : Space n := snd (m := n * n + m) (n := n) p
      have hpeq : p = pair (pair φ T) x := by
        dsimp [φ, T, x]
        rw [pair_fst_snd, pair_fst_snd]
      have hy : y = endApply φ x := by
        funext i
        apply (twistRow_iff φ T x y i).mp
        rw [← hpeq]
        exact hrowsMem i
      refine ⟨φ, T, x, hpeq, ?_, ?_⟩
      · simp only [mem_ofPred_eq] at hO ⊢
        rwa [coord_phi_block] at hO
      · simp only [mem_ofPred_eq] at hGmem ⊢
        rw [hpeq, coord_twistOutput, hy] at hGmem
        exact hGmem
    · rintro ⟨φ, T, x, rfl, hO, hGmem⟩
      refine ⟨endApply φ x, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · simp only [mem_ofPred_eq]
        rw [coord_twistOutput]
        exact hGmem
      · simp only [mem_ofPred_eq]
        rw [coord_phi_block]
        simpa using hO
      · simp only [mem_iInter, Finset.mem_univ, true_implies, mem_ofPred_eq]
        intro i
        exact (twistRow_iff φ T x (endApply φ x) i).mpr rfl
  rw [hset] at hproj
  exact hproj

#print axioms CountingOMinimal.definable_section6Twisted
#print axioms CountingOMinimal.endApply_transpose_rightInverse
#print axioms CountingOMinimal.injective_endApply_of_mem_orthogonalGroup
#print axioms CountingOMinimal.mem_fiber_section6Twisted
#print axioms CountingOMinimal.image_fiber_section6Twisted
#print axioms CountingOMinimal.fiber_section6Twisted_subset

end

end CountingOMinimal
