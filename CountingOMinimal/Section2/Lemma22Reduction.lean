/-
Copyright: TBD (the repository has no licence or copyright holder yet).
-/
import Mathlib
import CountingOMinimal.Section2.Glue
import CountingOMinimal.Section2.MinkowskiTransport

/-!
# Lemma 2.2 (`lemma_2_2` of `Statement/Section2.lean`): exact characterisation of the missing input

`CountingOMinimal/Statement/Section2.lean` has one open unproved declaration: `lemma_2_2` (target 1).  This file
determines exactly what it costs.

**Forward.** The tree's §2 glue (`CountingOMinimal.lemma_2_2_crude`) proves target 1's shape with an
arbitrary Minkowski constant `N j`.  Its proof applies the Minkowski input at rank `j = card I`
only, so target 1 follows from the *sharp* Minkowski bound at the target's own rank `j`
(`lemma_2_2_of_sharp_at_rank`).

**Converse.** If target 1's inequality holds for one `(Λ, b, j)` and all compact `D`, then
`∏_{i<j} λ_i(Λ) ≤ (2^j / unitBallVolume j) · √det (gram b I)` for every `j`-element `I`
(`sharp_prod_of_lemma_2_2`), the witness being the unit cube in the coordinates of `I`: its only
non-zero `j`-dimensional coordinate projection is the one onto `I`.

**Equivalence.** Hence, for each fixed `(Λ, b, j)`, target 1 is *exactly* the statement
`(M)  ∀ I, card I = j → ∏_{i<j} λ_i(Λ) ≤ (2^j / unitBallVolume j) · √det (gram b I)`
(`lemma_2_2_iff_prod_bound`).  `(M)` follows from sharp Minkowski II at rank `j` applied to the
sublattice `Λ_I`, whose covolume is `√det (gram b I)`; and `(M)` is not weaker than target 1, so no
route can avoid the sharp constant.

**What is already unconditional.** The sharp bound at rank `1` (`sharp_minkowski_rank_one`, from
the tree's `succMin_one_le_covolume_one_dim`, since `λ₁ = covol` and `B₁ = 2`), hence target 1 for
every `n` when `j = 1` (`lemma_2_2_j_one`) and in rank `n = 2` (`lemma_2_2_two`).  The ranks still
open are `2, …, n-1`.

Complete; `#print axioms` at the end of the file.
-/

open MeasureTheory Set Module

namespace CountingOMinimal.Statement

noncomputable section

/-! ## The two spellings of `λ₁ ⋯ λ_j` -/

/-- `Fin.castLE` and the anonymous `⟨i.val, _⟩` are the same index, so the two product spellings of
`λ₁ ⋯ λ_j` — the glue's `λ (⟨i.val, _⟩)` and the target's `λ (Fin.castLE _ i)` — agree. -/
theorem prod_successiveMin_castLE_eq {n j : ℕ} (Λ : Lattice n) (h : j ≤ n) :
    (∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩)
      = ∏ i : Fin j, Λ.successiveMin (Fin.castLE h i) :=
  Finset.prod_congr rfl fun i _ => by rw [Fin.castLE]

/-! ## The §2 glue with the Minkowski input at rank `card I` only

`CountingOMinimal.prod_successiveMin_le_sqrt_det_gram` asks for a Minkowski constant in *every*
dimension, but its proof only applies it at rank `I.card`.  The next lemma makes that explicit:
target 1 needs the sharp bound at the single rank `j = card I` only. -/

theorem prod_successiveMin_le_sqrt_det_gram_rank {n j : ℕ}
    (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : ∀ k : Fin n, b k ∈ Λ.toSubmodule) (I : Finset (Fin n))
    (hIcard : I.card = j) (hjn : j ≤ n)
    (hMin : ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) ≤ ((2 : ℝ) ^ j / unitBallVolume j) * L.covol) :
    (∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))
      ≤ ((2 : ℝ) ^ j / unitBallVolume j) * √(Matrix.det (gram b I)) := by
  subst hIcard
  have h1 : (∏ i : Fin I.card, Λ.successiveMin (CountingOMinimal.emb I i))
      ≤ ∏ i : Fin I.card, (CountingOMinimal.subLattice b I).successiveMin i :=
    Finset.prod_le_prod₀ (fun i _ => successiveMin_nonneg Λ _)
      (fun i _ => CountingOMinimal.successiveMin_le_subLat b I Λ
        (fun k => hΛ ((CountingOMinimal.iIdx I k : ↥I) : Fin n)) i)
  have h2 := hMin (CountingOMinimal.subLattice b I)
  rw [Lattice.covol, CountingOMinimal.subLattice, CountingOMinimal.covol_subLat] at h2
  exact h1.trans h2

/-! ## Target 1 from sharp Minkowski II at the target's rank -/

/-- **Lemma 2.2 of Barroero–Widmer from sharp Minkowski II at rank `j`.**

The conclusion is target 1 verbatim (same binders up to `hjn`, same formula); the only addition is
the last hypothesis: Minkowski's second theorem with the sharp constant `2^j / unitBallVolume j`
at rank `j`.  By `sharp_minkowski_rank_one` that hypothesis is discharged for `j = 1`. -/
theorem lemma_2_2_of_sharp_at_rank {n : ℕ} (Λ : Lattice n)
    (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1)
    (hMin : ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) ≤ ((2 : ℝ) ^ j / unitBallVolume j) * L.covol) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) := by
  have hj0 : 0 < j := by omega
  rw [V_eq_sum_coordProjection b D j (by omega)]
  refine Finset.sum_le_sum fun I hI => ?_
  have hIcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
  have hmem : ∀ k : Fin n, b k ∈ Λ.toSubmodule := fun k =>
    hΛ ▸ Submodule.subset_span (Set.mem_range_self k)
  have hkey := prod_successiveMin_le_sqrt_det_gram_rank Λ b hmem I hIcard (by omega) hMin
  have hvol_nonneg : 0 ≤ volume.real (coordProjection b D I) := measureReal_nonneg
  have hB : (0 : ℝ) < unitBallVolume j := unitBallVolume_pos j
  have hP : (0 : ℝ) < ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i) :=
    Finset.prod_pos fun i _ => successiveMin_pos Λ _
  rw [volDI]
  have hstep :
      volume.real (coordProjection b D I) *
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))
        ≤ (2 : ℝ) ^ j *
          (√(Matrix.det (gram b I)) * volume.real (coordProjection b D I)) := by
    have h2 : (∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) *
          volume.real (coordProjection b D I)
        ≤ ((2 : ℝ) ^ j / unitBallVolume j * √(Matrix.det (gram b I))) *
          volume.real (coordProjection b D I) :=
      mul_le_mul_of_nonneg_right hkey hvol_nonneg
    calc volume.real (coordProjection b D I) *
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))
        = unitBallVolume j * ((∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) *
            volume.real (coordProjection b D I)) := by ring
      _ ≤ unitBallVolume j *
            (((2 : ℝ) ^ j / unitBallVolume j * √(Matrix.det (gram b I))) *
              volume.real (coordProjection b D I)) :=
          mul_le_mul_of_nonneg_left h2 hB.le
      _ = (2 : ℝ) ^ j *
            (√(Matrix.det (gram b I)) * volume.real (coordProjection b D I)) := by
          field_simp
  rw [le_div_iff₀ (by positivity : (0 : ℝ) <
    unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hstep

/-- Target 1 from sharp Minkowski II in every rank `1 ≤ r ≤ n-1` — the same statement with the
hypothesis spread over the ranks that the target (`hjn : j ≤ n-1`) can ask about. -/
theorem lemma_2_2_modulo_sharp_minkowski {n : ℕ} (Λ : Lattice n)
    (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1)
    (hMinSharp : ∀ r : ℕ, 0 < r → r ≤ n - 1 → ∀ L : Lattice r,
      (∏ i : Fin r, L.successiveMin i) ≤ ((2 : ℝ) ^ r / unitBallVolume r) * L.covol) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  lemma_2_2_of_sharp_at_rank Λ b hΛ hCassels D hD j hj hjn
    (fun L => hMinSharp j (by omega) hjn L)

/-- **Minkowski's second theorem with the sharp constant** `2^n/B_n`: the one statement that
`Statement/Section2.lean`'s `lemma_2_2` still lacks, isolated.  The tree proves this with the crude
constant `minkConst n = (4/3)^(n(n-1)/2)` (`Section2/MinkowskiTransport.lean`), which is strictly
weaker already at `n = 2` (`4/3 > 4/π`), and the projection induction that yields it cannot be
improved to the sharp constant (the constant it produces grows like `C^(n(n-1)/2)`, the sharp one
like `2^n/B_n = n^(n/2+o(n))`). -/
def MinkowskiSharp : Prop :=
  ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
    (∏ i : Fin j, L.successiveMin i) ≤ ((2 : ℝ) ^ j / unitBallVolume j) * L.covol

/-- **`lemma_2_2` from `MinkowskiSharp`.**  This is the one line that would fill the statement
layer's last `sorry`: with `MinkowskiSharp` proved, `Statement.lemma_2_2` becomes a direct
application. -/
theorem lemma_2_2_of_minkowskiSharp (hMinSharp : MinkowskiSharp) {n : ℕ} (Λ : Lattice n)
    (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  lemma_2_2_modulo_sharp_minkowski Λ b hΛ hCassels D hD j hj hjn
    (fun r hr _ L => hMinSharp r hr L)

/-! ## Sharp Minkowski II in rank one, from the tree -/

/-- The one-dimensional unit ball has volume `B₁ = 2`. -/
theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  have hset : {x : Space 1 | eucNorm x ≤ 1} = Set.Icc (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, eucNorm, Fin.sum_univ_one,
      Real.sqrt_sq_eq_abs, Fin.forall_fin_one, abs_le]
  rw [unitBallVolume, hset, measureReal_def, Real.volume_Icc_pi]
  norm_num

/-- **Sharp Minkowski II in rank one**: `∏_{i<1} λ_i(L) ≤ (2/unitBallVolume 1) · covol L`, i.e.
`λ₁(L) ≤ det L`, which holds with equality.  Proved from the tree's
`succMin_one_le_covolume_one_dim`, transported across `subE`. -/
theorem sharp_minkowski_rank_one (L : Lattice 1) :
    (∏ i : Fin 1, L.successiveMin i) ≤ ((2 : ℝ) ^ 1 / unitBallVolume 1) * L.covol := by
  haveI := CountingOMinimal.subE_discrete L
  haveI := CountingOMinimal.subE_isZLattice L
  have h := CountingOMinimal.succMin_one_le_covolume_one_dim (CountingOMinimal.subE 1 L)
  have h1 : CountingOMinimal.succMin (CountingOMinimal.subE 1 L) (0 + 1) = L.successiveMin 0 := by
    simpa using CountingOMinimal.succMin_subE L (0 : Fin 1)
  have h2 : ZLattice.covolume (CountingOMinimal.subE 1 L) = L.covol :=
    CountingOMinimal.covol_subE L
  rw [h1, h2] at h
  rw [Fin.prod_univ_one, unitBallVolume_one]
  norm_num
  exact h

/-! ## Target 1 unconditionally: the case `j = 1`, any rank -/

/-- **Target 1 for `j = 1`, in every rank `n`.**  The only Minkowski input the glue needs is the
sharp bound at rank `j = 1`, which is unconditional, so Lemma 2.2 holds as stated whenever
`j = 1`. -/
theorem lemma_2_2_j_one {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (j : ℕ) (hj : j = 1) (hjn : j ≤ n - 1) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) := by
  subst hj
  exact lemma_2_2_of_sharp_at_rank Λ b hΛ hCassels D hD 1 le_rfl hjn
    (fun L => sharp_minkowski_rank_one L)

/-- **Target 1 in rank `n = 2`, unconditionally.**  Here `hjn : j ≤ 2 - 1` forces `j = 1`. -/
theorem lemma_2_2_two (Λ : Lattice 2) (b : Basis (Fin 2) ℝ (Space 2))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin 2, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space 2)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ 2 - 1) :
    V 2 (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  lemma_2_2_j_one Λ b hΛ hCassels D hD j (by omega) hjn

/-- The closed unit cube in the coordinates of `I` and `0` in all other coordinates. -/
def cubeOn {n : ℕ} (I : Finset (Fin n)) : Set (Space n) :=
  Set.pi Set.univ (fun k => if k ∈ I then Set.Icc (0 : ℝ) 1 else {0})

theorem mem_cubeOn {n : ℕ} (I : Finset (Fin n)) (t : Space n) :
    t ∈ cubeOn I ↔ (∀ k ∈ I, t k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k ∉ I, t k = 0) := by
  rw [cubeOn, Set.mem_pi]
  constructor
  · intro h
    exact ⟨fun k hk => by simpa [hk] using h k (Set.mem_univ k),
      fun k hk => by simpa [hk] using h k (Set.mem_univ k)⟩
  · rintro ⟨h1, h2⟩ k -
    by_cases hk : k ∈ I
    · simpa [hk] using h1 k hk
    · simpa [hk] using h2 k hk

theorem isCompact_cubeOn {n : ℕ} (I : Finset (Fin n)) : IsCompact (cubeOn I) := by
  rw [cubeOn]
  exact isCompact_univ_pi fun k => by
    by_cases hk : k ∈ I
    · simpa [hk] using isCompact_Icc (a := (0 : ℝ)) (b := 1)
    · simpa [hk] using isCompact_singleton (a := (0 : ℝ))

/-- The projection of the cube to the coordinates of `I` is the unit cube of `ℝ^I`. -/
theorem restrict_cubeOn_self {n : ℕ} (I : Finset (Fin n)) :
    I.restrict '' cubeOn I = Set.Icc (fun _ : I => (0 : ℝ)) (fun _ => 1) := by
  ext t
  simp only [Set.mem_image, Set.mem_Icc, Finset.restrict, Function.comp_apply, Pi.le_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := (mem_cubeOn I x).mp hx
    exact ⟨fun i => (hx'.1 i.1 i.2).1, fun i => (hx'.1 i.1 i.2).2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => if h : k ∈ I then t ⟨k, h⟩ else 0, ?_, ?_⟩
    · rw [mem_cubeOn]
      exact ⟨fun k hk => by simp [hk, h1 ⟨k, hk⟩, h2 ⟨k, hk⟩],
        fun k hk => by simp [hk]⟩
    · funext i
      simp

theorem volume_real_restrict_cubeOn_self {n : ℕ} (I : Finset (Fin n)) :
    volume.real (I.restrict '' cubeOn I) = 1 := by
  rw [restrict_cubeOn_self, measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod]
  simp

/-- For a `j`-element `I'` different from `I`, the cube on `I` projects to a null set. -/
theorem volume_real_restrict_cubeOn_ne {n : ℕ} {I I' : Finset (Fin n)} (hcard : I'.card = I.card)
    (hne : I' ≠ I) : volume.real (I'.restrict '' cubeOn I) = 0 := by
  obtain ⟨k, hkI', hkI⟩ : ∃ k, k ∈ I' ∧ k ∉ I := by
    by_contra h
    have hsub : I' ⊆ I := by
      intro m hm
      by_contra hmI
      exact h ⟨m, hm, hmI⟩
    exact hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm))
  have hbox : volume (Set.Icc (fun i : I' => if i = ⟨k, hkI'⟩ then (0 : ℝ) else -1)
      (fun i : I' => if i = ⟨k, hkI'⟩ then (0 : ℝ) else 1)) = 0 := by
    rw [Real.volume_Icc_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨k, hkI'⟩) ?_
    simp
  have hnull : volume (I'.restrict '' cubeOn I) = 0 := by
    refine measure_mono_null ?_ hbox
    rintro t ⟨x, hx, rfl⟩
    have hx' := (mem_cubeOn I x).mp hx
    have hpt : ∀ i : I', (-1 : ℝ) ≤ x i.1 ∧ x i.1 ≤ 1 := by
      intro i
      by_cases hiI : i.1 ∈ I
      · exact ⟨by linarith [(hx'.1 i.1 hiI).1], (hx'.1 i.1 hiI).2⟩
      · have hz := hx'.2 i.1 hiI
        exact ⟨by linarith, by linarith⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i = ⟨k, hkI'⟩
      · subst hi
        simp [hx'.2 k hkI]
      · simp only [hi, ite_false, Finset.restrict]
        exact (hpt i).1
    · by_cases hi : i = ⟨k, hkI'⟩
      · subst hi
        simp [hx'.2 k hkI]
      · simp only [hi, ite_false, Finset.restrict]
        exact (hpt i).2
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- `V_j` of the cube on `I` is `1`: only the projection onto `I` itself contributes. -/
theorem V_cubeOn {n j : ℕ} (I : Finset (Fin n)) (hI : I.card = j) (hj : j ≠ 0) :
    V n (cubeOn I) j = 1 := by
  rw [V, if_neg hj, Davenport.projVolume, Finset.sum_eq_single I]
  · exact volume_real_restrict_cubeOn_self I
  · intro I' hI' hne
    have hcard : I'.card = I.card := by
      rw [(Finset.mem_powersetCard.mp hI').2, hI]
    exact volume_real_restrict_cubeOn_ne hcard hne
  · intro hnotin
    exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩) hnotin

/-! ## The converse -/

/-- **Target 1 forces the sharp product bound.**  If Lemma 2.2's inequality holds for one `(Λ, b, j)`
and every compact `D`, then for every `j`-element index set `I` the sharp product bound
`λ₁ ⋯ λ_j(Λ) ≤ (2^j / unitBallVolume j) · √det (gram b I)` holds.  No `hCassels` and no `hΛ` are
needed: the cube witness has only one non-zero coordinate projection. -/
theorem sharp_prod_of_lemma_2_2 {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1)
    (h22 : ∀ (D : Set (Space n)), IsCompact D →
      V n (b.equivFun '' D) j ≤
        ∑ I ∈ Finset.powersetCard j Finset.univ,
          (2 : ℝ) ^ j * volDI b D I /
            (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)))
    (I : Finset (Fin n)) (hI : I.card = j) :
    (∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))
      ≤ ((2 : ℝ) ^ j / unitBallVolume j) * √(Matrix.det (gram b I)) := by
  classical
  set E := cubeOn I with hE
  set D : Set (Space n) := b.equivFun.symm '' E with hDdef
  have hD : IsCompact D := (isCompact_cubeOn I).image b.equivFun.symm.continuous_of_finiteDimensional
  have himg : b.equivFun '' D = E := by
    rw [hDdef, Set.image_image]
    have hcomp : (fun x => b.equivFun (b.equivFun.symm x)) = id := by
      funext x
      exact b.equivFun.apply_symm_apply x
    rw [hcomp, Set.image_id]
  have hcoord : ∀ I' : Finset (Fin n), coordProjection b D I' = I'.restrict '' E := by
    intro I'
    rw [← restrict_image_equivFun, himg]
  have hV : V n (b.equivFun '' D) j = 1 := by
    rw [himg]
    exact V_cubeOn I hI (by omega)
  have hsum : (∑ I' ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I' /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)))
      = (2 : ℝ) ^ j * √(Matrix.det (gram b I)) /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) := by
    rw [Finset.sum_eq_single I]
    · rw [volDI, hcoord I, volume_real_restrict_cubeOn_self, mul_one]
    · intro I' hI' hne
      have hcard : I'.card = I.card := by
        rw [(Finset.mem_powersetCard.mp hI').2, hI]
      rw [volDI, hcoord I', volume_real_restrict_cubeOn_ne hcard hne, mul_zero, mul_zero,
        zero_div]
    · intro hnotin
      exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩) hnotin
  have h := h22 D hD
  rw [hV, hsum] at h
  have hB : (0 : ℝ) < unitBallVolume j := unitBallVolume_pos j
  have hP : (0 : ℝ) < ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i) :=
    Finset.prod_pos fun i _ => successiveMin_pos Λ _
  rw [le_div_iff₀ (by positivity : (0 : ℝ) <
    unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))] at h
  rw [one_mul] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hB]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

/-! ## The exact characterisation -/

/-- **Target 1 follows from the per-`I` product bound `(M)`.**  Same proof as through the glue, but
with the product bound supplied directly for each `I` instead of through a Minkowski constant. -/
theorem lemma_2_2_of_prod_bound {n j : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (D : Set (Space n)) (hD : IsCompact D) (hj : 1 ≤ j) (hjn : j ≤ n - 1)
    (hM : ∀ I : Finset (Fin n), I.card = j →
      (∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))
        ≤ ((2 : ℝ) ^ j / unitBallVolume j) * √(Matrix.det (gram b I))) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) := by
  have hj0 : 0 < j := by omega
  rw [V_eq_sum_coordProjection b D j (by omega)]
  refine Finset.sum_le_sum fun I hI => ?_
  have hIcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
  have hkey := hM I hIcard
  have hvol_nonneg : 0 ≤ volume.real (coordProjection b D I) := measureReal_nonneg
  have hB : (0 : ℝ) < unitBallVolume j := unitBallVolume_pos j
  have hP : (0 : ℝ) < ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i) :=
    Finset.prod_pos fun i _ => successiveMin_pos Λ _
  rw [volDI]
  have hstep :
      volume.real (coordProjection b D I) *
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))
        ≤ (2 : ℝ) ^ j *
          (√(Matrix.det (gram b I)) * volume.real (coordProjection b D I)) := by
    have h2 : (∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) *
          volume.real (coordProjection b D I)
        ≤ ((2 : ℝ) ^ j / unitBallVolume j * √(Matrix.det (gram b I))) *
          volume.real (coordProjection b D I) :=
      mul_le_mul_of_nonneg_right hkey hvol_nonneg
    calc volume.real (coordProjection b D I) *
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))
        = unitBallVolume j * ((∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) *
            volume.real (coordProjection b D I)) := by ring
      _ ≤ unitBallVolume j *
            (((2 : ℝ) ^ j / unitBallVolume j * √(Matrix.det (gram b I))) *
              volume.real (coordProjection b D I)) :=
          mul_le_mul_of_nonneg_left h2 hB.le
      _ = (2 : ℝ) ^ j *
            (√(Matrix.det (gram b I)) * volume.real (coordProjection b D I)) := by
          field_simp
  rw [le_div_iff₀ (by positivity : (0 : ℝ) <
    unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hstep

/-- **Target 1, for a fixed `(Λ, b, j)` and all compact `D`, is *equivalent* to the per-`I` product
bound `(M) = ∀ I, card I = j → ∏_{i<j} λ_i(Λ) ≤ (2^j / unitBallVolume j) · √det (gram b I)`.**

No weaker statement implies target 1, and `(M)` follows from sharp Minkowski II at rank `j`
applied to the sublattices `Λ_I` (`prod_successiveMin_le_sqrt_det_gram`). -/
theorem lemma_2_2_iff_prod_bound {n j : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    (∀ (D : Set (Space n)), IsCompact D →
        V n (b.equivFun '' D) j ≤
          ∑ I ∈ Finset.powersetCard j Finset.univ,
            (2 : ℝ) ^ j * volDI b D I /
              (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)))
      ↔ (∀ I : Finset (Fin n), I.card = j →
          (∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i))
            ≤ ((2 : ℝ) ^ j / unitBallVolume j) * √(Matrix.det (gram b I))) := by
  constructor
  · intro h22 I hI
    exact sharp_prod_of_lemma_2_2 Λ b j hj hjn h22 I hI
  · intro hM D hD
    exact lemma_2_2_of_prod_bound Λ b D hD hj hjn hM

end

end CountingOMinimal.Statement

#print axioms CountingOMinimal.Statement.prod_successiveMin_castLE_eq
#print axioms CountingOMinimal.Statement.prod_successiveMin_le_sqrt_det_gram_rank
#print axioms CountingOMinimal.Statement.lemma_2_2_of_sharp_at_rank
#print axioms CountingOMinimal.Statement.lemma_2_2_modulo_sharp_minkowski
#print axioms CountingOMinimal.Statement.lemma_2_2_of_minkowskiSharp
#print axioms CountingOMinimal.Statement.unitBallVolume_one
#print axioms CountingOMinimal.Statement.sharp_minkowski_rank_one
#print axioms CountingOMinimal.Statement.lemma_2_2_j_one
#print axioms CountingOMinimal.Statement.lemma_2_2_two
#print axioms CountingOMinimal.Statement.isCompact_cubeOn
#print axioms CountingOMinimal.Statement.volume_real_restrict_cubeOn_self
#print axioms CountingOMinimal.Statement.volume_real_restrict_cubeOn_ne
#print axioms CountingOMinimal.Statement.V_cubeOn
#print axioms CountingOMinimal.Statement.sharp_prod_of_lemma_2_2
#print axioms CountingOMinimal.Statement.lemma_2_2_of_prod_bound
#print axioms CountingOMinimal.Statement.lemma_2_2_iff_prod_bound
