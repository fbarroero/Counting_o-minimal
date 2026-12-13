/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Uniform finiteness is equivalent to the absence of peak points

Member `m4` of swarm `smdxd1yjce`, direction `d5` (assembly / target rectification).

`Section3/FibreCard.lean` introduces the fibre cardinality `fibCard Z t` of a definable family
`Z ⊆ ℝ²` and proves the dichotomy `ncard_bounded_or_peak`: on a compact interval of parameters
the cardinality is either bounded, or there is a *peak* point, one in every neighbourhood of
which the cardinality is unbounded (`exists_peak_of_unbounded`,
`exists_ncard_bound_of_isCompact`).  Its file docstring states that "uniform finiteness for
families over `ℝ` is equivalent to the absence of peak points" — that equivalence is not
assembled there, and this file proves it:

* `exists_local_bound_of_not_peak` — a non-peak point has a neighbourhood and a bound;
* `exists_bound_on_compact` — hence a bound on every compact set of parameters;
* `definable_invFam`, `fibSet_invFam` — the base-inverted family `u ↦ (1/u)` (a definable
  family with the same fibre cardinalities, by `definable_substitution`), which turns the
  behaviour of the base at `±∞` into behaviour at `0`, so that the local bound there bounds the
  cardinalities for large parameters;
* `fibreBound_of_noPeak` / `noPeak_of_fibreBound` — **`FibreBound S ↔ NoPeak S`**, where
  `FibreBound S` is literally the target statement `u1` of the task.

The residual content of the problem is therefore exactly the *pointwise* statement

  `∀ Z x, S.Definable 2 Z → (∀ t, (fibSet Z t).Finite) → ¬ IsPeak Z x`,

which is the form the normal-point argument (van den Dries 3.2.12–3.2.13) has to establish at a
single point: near a peak point the fibres pile up, and normality of the fibre points rules the
pile-up out.

No `sorry`, no `axiom`, no `native_decide`.
-/
import CountingOMinimal.Section3.FibreCard
import CountingOMinimal.Section3.CellsDefinable

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 0. Small bookkeeping lemmas for `Space 1` and `Space 2` -/

theorem spaceOne_ext' {x : Space 1} : (fun _ : Fin 1 => x 0) = x := by
  funext i
  rw [Subsingleton.elim i 0]

theorem fun_eq_fin_one {f g : Space 1} : f = g ↔ f 0 = g 0 := by
  constructor
  · intro h; rw [h]
  · intro h; funext i; rw [Subsingleton.elim i 0]; exact h

theorem fst_snocPt_one {x : Space 1} {y : ℝ} : fst (m := 1) (n := 1) (snocPt x y) = x := by
  rw [show fst (m := 1) (n := 1) (snocPt x y) = init (snocPt x y) from rfl, init_snocPt]

theorem mem_fibSet_iff' {Z : Set (Space 2)} {t y : ℝ} :
    y ∈ fibSet (Z := Z) t ↔ snocPt (fun _ : Fin 1 => t) y ∈ Z := Iff.rfl

/-- The first coordinate of `snocPt x y`. -/
theorem snocPt_coord_zero {x : Space 1} {y : ℝ} : (snocPt x y) 0 = x 0 := by
  rw [show (snocPt x y) 0 = (init (snocPt x y)) 0 from rfl, init_snocPt]

/-! ## 1. Peak points -/

/-- A parameter `x` is a **peak** of the family `Z` if the fibre cardinality is unbounded in
every neighbourhood of `x`. -/
def IsPeak (Z : Set (Space 2)) (x : ℝ) : Prop :=
  ∀ ε > 0, ∀ N : ℕ, ∃ t : ℝ, |t - x| < ε ∧ N < fibCard (Z := Z) t

/-- **No peak point**: the pointwise statement that uniform finiteness reduces to. -/
def NoPeak (S : OMinStructure) : Prop :=
  ∀ (Z : Set (Space 2)), S.Definable 2 Z → (∀ t : ℝ, (fibSet (Z := Z) t).Finite) →
    ∀ x : ℝ, ¬ IsPeak Z x

/-- A non-peak point has a neighbourhood on which the fibre cardinality is bounded. -/
theorem exists_local_bound_of_not_peak {Z : Set (Space 2)} {x : ℝ} (h : ¬ IsPeak Z x) :
    ∃ ε > 0, ∃ N : ℕ, ∀ t : ℝ, |t - x| < ε → fibCard (Z := Z) t ≤ N := by
  by_contra hcon
  push Not at hcon
  exact h (fun ε hε N => hcon ε hε N)

/-- **No peaks implies a bound on every compact set of parameters.** -/
theorem exists_bound_on_compact {Z : Set (Space 2)} (hno : ∀ x : ℝ, ¬ IsPeak Z x)
    {K : Set ℝ} (hK : IsCompact K) : ∃ N : ℕ, ∀ t ∈ K, fibCard (Z := Z) t ≤ N := by
  refine exists_ncard_bound_of_isCompact hK (fun x _ => ?_)
  obtain ⟨ε, hε, N, hN⟩ := exists_local_bound_of_not_peak (hno x)
  exact ⟨ε, hε, N, fun t _ ht => hN t ht⟩

/-! ## 2. The base-inverted family -/

/-- The base inversion `u ↦ 1/u`, extended by `0 ↦ 0`. -/
def invFn (u : Space 1) : Space 1 := fun _ => if u 0 = 0 then 0 else 1 / (u 0)

theorem invFn_const (c : ℝ) :
    invFn (fun _ : Fin 1 => c) = fun _ : Fin 1 => if c = 0 then 0 else 1 / c := by
  funext i
  simp [invFn]

/-- **The base-inverted family**: `(u, y) ∈ invFam Z ↔ u ≠ 0 ∧ (1/u, y) ∈ Z`. -/
def invFam (Z : Set (Space 2)) : Set (Space 2) :=
  {p : Space (1 + 1) | p 0 ≠ 0 ∧
    snocPt (invFn (fst (m := 1) (n := 1) p)) (lastCoord (n := 1) p) ∈ Z}

theorem isSemialgebraic_inter' {n : ℕ} {A B : Set (Space n)}
    (hA : IsSemialgebraic n A) (hB : IsSemialgebraic n B) : IsSemialgebraic n (A ∩ B) := by
  have hu : IsSemialgebraic n (Aᶜ ∪ Bᶜ) := IsSemialgebraic.union (IsSemialgebraic.compl hA)
    (IsSemialgebraic.compl hB)
  have hc : IsSemialgebraic n (Aᶜ ∪ Bᶜ)ᶜ := IsSemialgebraic.compl hu
  rwa [compl_union, compl_compl, compl_compl] at hc

/-- The pointwise inversion identity behind the graph of `invFn`. -/
theorem invFn_iff_eq {a b : ℝ} :
    (if a = 0 then 0 else 1 / a) = b ↔ a * b = 1 ∨ (a = 0 ∧ b = 0) := by
  by_cases ha : a = 0
  · have h1 : (if a = 0 then (0:ℝ) else 1 / a) = 0 := by simp [ha]
    rw [h1]
    constructor
    · intro h; exact Or.inr ⟨ha, h.symm⟩
    · rintro (h | ⟨-, h2⟩)
      · rw [ha, zero_mul] at h; exact absurd h zero_ne_one
      · exact h2.symm
  · have h1 : (if a = 0 then (0:ℝ) else 1 / a) = 1 / a := by simp [ha]
    rw [h1]
    have hnd : ¬ (a = 0 ∧ b = 0) := fun h => ha h.1
    rw [show (a * b = 1 ∨ (a = 0 ∧ b = 0)) = (a * b = 1) from by
      apply propext
      exact ⟨fun h => h.resolve_right hnd, fun h => Or.inl h⟩]
    rw [div_eq_iff ha]
    exact ⟨fun h => by linarith [h], fun h => by linarith [h]⟩

/-- The graph of the inversion is semialgebraic. -/
theorem isSemialgebraic_graph_invFn : IsSemialgebraic 2 (graphOf invFn) := by
  have hset : graphOf invFn =
      ({p : Space (1 + 1) | p 0 * p 1 = 1} ∪
        {p : Space (1 + 1) | p 0 = 0 ∧ p 1 = 0} : Set (Space (1 + 1))) := by
    ext p
    have h0 : fst (m := 1) (n := 1) p = fun _ : Fin 1 => p 0 := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    have h1 : snd (m := 1) (n := 1) p = fun _ : Fin 1 => p 1 := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    simp only [graphOf, mem_ofPred_eq, mem_union]
    rw [h0, h1, invFn_const (p 0), fun_eq_fin_one]
    exact invFn_iff_eq (a := p 0) (b := p 1)
  rw [hset]
  have h2 : IsSemialgebraic 2 {p : Space (1 + 1) | p 0 = 0} := by
    have h := IsSemialgebraic.zero (n := 2) (MvPolynomial.X 0)
    simpa using h
  have h3 : IsSemialgebraic 2 {p : Space (1 + 1) | p 1 = 0} := by
    have h := IsSemialgebraic.zero (n := 2) (MvPolynomial.X 1)
    simpa using h
  refine IsSemialgebraic.union ?_ (isSemialgebraic_inter' h2 h3)
  have h := IsSemialgebraic.zero (n := 2) (MvPolynomial.X 0 * MvPolynomial.X 1 -
    MvPolynomial.C 1)
  simpa [sub_eq_zero] using h

/-- The base-inverted family of a definable family is definable. -/
theorem definable_invFam {Z : Set (Space 2)} (hZ : S.Definable 2 Z) :
    S.Definable 2 (invFam Z) := by
  have hsub : S.Definable 2 {p : Space (1 + 1) |
      snocPt (invFn (fst (m := 1) (n := 1) p)) (lastCoord (n := 1) p) ∈ Z} :=
    definable_substitution (S := S) (d := 1) (n := 1) (G := Z) hZ
      (S.semialgebraic 2 isSemialgebraic_graph_invFn)
  have hne : S.Definable 2 {p : Space (1 + 1) | p 0 ≠ 0} := by
    have h := IsSemialgebraic.zero (n := 2) (MvPolynomial.X 0)
    have hd : S.Definable 2 {p : Space (1 + 1) | p 0 = 0} := S.semialgebraic 2 (by simpa using h)
    have hc := S.definable_compl 2 hd
    have heq : {p : Space (1 + 1) | p 0 ≠ 0} = {p : Space (1 + 1) | p 0 = 0}ᶜ := by
      ext p; simp
    rwa [heq]
  exact lemma_3_1_i_proof S hne hsub

/-- The fibre of the inverted family at `u ≠ 0` is the fibre of the original family at `1/u`. -/
theorem fibSet_invFam {Z : Set (Space 2)} {u : ℝ} (hu : u ≠ 0) :
    fibSet (Z := invFam Z) u = fibSet (Z := Z) (1 / u) := by
  ext y
  simp only [mem_fibSet_iff']
  unfold invFam
  simp only [mem_ofPred_eq]
  have hfst : fst (m := 1) (n := 1) (snocPt (fun _ : Fin 1 => u) y) = (fun _ : Fin 1 => u) :=
    fst_snocPt_one
  have hlast : lastCoord (n := 1) (snocPt (fun _ : Fin 1 => u) y) = y := lastCoord_snocPt _ _
  rw [hfst, hlast, invFn_const u]
  have hif : (if u = 0 then (0:ℝ) else 1 / u) = 1 / u := by simp [hu]
  rw [hif]
  constructor
  · rintro ⟨-, hmem⟩
    exact hmem
  · intro hmem
    exact ⟨hu, hmem⟩

theorem fibSet_invFam_finite {Z : Set (Space 2)}
    (hfin : ∀ t : ℝ, (fibSet (Z := Z) t).Finite) (u : ℝ) :
    (fibSet (Z := invFam Z) u).Finite := by
  by_cases hu : u = 0
  · subst hu
    have hempty : fibSet (Z := invFam Z) 0 = ∅ := by
      ext y
      simp only [mem_fibSet_iff', mem_empty_iff_false, iff_false]
      intro h
      unfold invFam at h
      simp only [mem_ofPred_eq] at h
      exact h.1 (by simpa using snocPt_coord_zero (x := fun _ : Fin 1 => (0:ℝ)) (y := y))
    rw [hempty]
    exact Set.finite_empty
  · rw [fibSet_invFam hu]
    exact hfin _

/-! ## 3. The bridge between `fiber` and `fibSet` -/

theorem injective_coord_one : Injective (fun x : Space 1 => x 0) := by
  intro x y h
  rw [fun_eq_fin_one]
  exact h

theorem fiber_finite_iff_fibSet {Z : Set (Space 2)} (x : Space 1) :
    (fiber (m := 1) (n := 1) Z x).Finite ↔ (fibSet (Z := Z) (x 0)).Finite := by
  rw [fibSet_eq_image (Z := Z) (x 0), ← spaceOne_ext' (x := x)]
  exact ⟨fun h => h.image _, fun h => Set.Finite.of_finite_image h (f := fun y : Space 1 => y 0)
    (fun a _ b _ hab => by rw [fun_eq_fin_one]; exact hab)⟩

theorem ncard_fiber_eq_fibCard (Z : Set (Space 2)) (x : Space 1) :
    (fiber (m := 1) (n := 1) Z x).ncard = fibCard (Z := Z) (x 0) := by
  rw [fibCard, fibSet_eq_image (Z := Z) (x 0), ← spaceOne_ext' (x := x),
    Set.ncard_image_of_injective _ injective_coord_one]

/-! ## 4. The equivalence -/

/-- **The target statement `u1`** of the task, as a proposition depending on the structure. -/
def FibreBound (S : OMinStructure) : Prop :=
  ∀ (A : Set (Space 2)), S.Definable 2 A → (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M

/-- **Uniform finiteness from the absence of peak points.**  The bound is assembled from three
pieces: the pointwise non-peak condition gives a bound on every compact interval of parameters,
and the base-inverted family (whose fibres at `u` are the fibres of `A` at `1/u`) gives the bound
for large parameters, the behaviour at `±∞` having been moved to `0`. -/
theorem fibreBound_of_noPeak (h : NoPeak S) : FibreBound S := by
  intro A hA hfin
  have hfin' : ∀ t : ℝ, (fibSet (Z := A) t).Finite := fun t =>
    (fiber_finite_iff_fibSet (Z := A) (fun _ : Fin 1 => t)).mp (hfin _)
  have hno : ∀ x : ℝ, ¬ IsPeak A x := fun x => h A hA hfin' x
  have hnoW : ∀ x : ℝ, ¬ IsPeak (invFam A) x :=
    fun x => h (invFam A) (definable_invFam hA) (fibSet_invFam_finite hfin') x
  obtain ⟨ε, hε, M₂, hM₂⟩ := exists_local_bound_of_not_peak (hnoW 0)
  obtain ⟨M₁, hM₁⟩ := exists_bound_on_compact hno (isCompact_Icc (a := -(1 / ε)) (b := 1 / ε))
  refine ⟨max M₁ M₂, fun x => ?_⟩
  rw [ncard_fiber_eq_fibCard]
  by_cases hx : |x 0| ≤ 1 / ε
  · refine le_trans (hM₁ (x 0) ⟨?_, ?_⟩) (le_max_left _ _)
    · have := neg_abs_le (x 0); linarith
    · have := le_abs_self (x 0); linarith
  · push Not at hx
    have hεpos : 0 < ε := hε
    have hxne : x 0 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hx
      have : 0 < 1 / ε := by positivity
      linarith
    have hinv : |1 / (x 0)| < ε := by
      rw [abs_div, abs_one, div_lt_iff₀ (abs_pos.mpr hxne)]
      have h := (div_lt_iff₀ hεpos).mp hx
      linarith
    have hb := hM₂ (1 / (x 0)) (by simpa using hinv)
    rw [fibCard, fibSet_invFam (Z := A) (u := 1 / (x 0)) (by positivity)] at hb
    rw [show 1 / (1 / (x 0)) = x 0 from one_div_one_div (x 0)] at hb
    exact le_trans hb (le_max_right _ _)

/-- Conversely a uniform bound forbids peaks. -/
theorem noPeak_of_fibreBound (h : FibreBound S) : NoPeak S := by
  intro Z hZ hfin x hpeak
  have hfin' : ∀ y : Space 1, (fiber (m := 1) (n := 1) Z y).Finite := fun y =>
    (fiber_finite_iff_fibSet (Z := Z) y).mpr (hfin _)
  obtain ⟨M, hM⟩ := h Z hZ hfin'
  have hM' : ∀ x : Space 1, fibCard (Z := Z) (x 0) ≤ M := by
    intro y
    rw [← ncard_fiber_eq_fibCard]
    exact hM y
  obtain ⟨t, -, hlt⟩ := hpeak 1 one_pos M
  exact absurd (hM' (fun _ : Fin 1 => t)) (by omega)

/-- **Uniform finiteness for definable families of finite subsets of `ℝ` is equivalent to the
absence of peak points.** -/
theorem fibreBound_iff_noPeak (S : OMinStructure) : FibreBound S ↔ NoPeak S :=
  ⟨noPeak_of_fibreBound, fibreBound_of_noPeak⟩


/-! ## 5. A sufficient condition: finitely many points of non-local-constancy

"Peaks finite" is *not* a sufficient intermediate condition: at a peak the cardinalities are
unbounded in every neighbourhood by definition, and unboundedness at base infinity is invisible to
the peak set of `Z` (it shows up as a peak of `invFam Z` at `0`).  The right finite failure set is
the set of points where the cardinality is **not locally constant**: if it is finite, the
cardinality is constant on each of the finitely many complementary intervals, hence bounded. -/

/-- The fibre cardinality is locally constant at `x`. -/
def LocConst (Z : Set (Space 2)) (x : ℝ) : Prop :=
  ∃ ε > 0, ∀ t : ℝ, |t - x| < ε → fibCard (Z := Z) t = fibCard (Z := Z) x

/-- The set of parameters at which the fibre cardinality fails to be locally constant. -/
def badSetNP (Z : Set (Space 2)) : Set ℝ := {x | ¬ LocConst Z x}

/-- **A locally constant function on an open interval is constant there.**  The proof uses
completeness: the supremum of the set of points of the interval with the value at `y` is shown to
be `z`, and local constancy at that supremum (or immediately below it) gives `f z = f y`. -/
theorem fibCard_eq_of_locConst_on_Ioo {Z : Set (Space 2)} {a b : ℝ}
    (hlc : ∀ x ∈ Ioo a b, LocConst Z x)
    {y z : ℝ} (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b) (hyz : y < z) :
    fibCard (Z := Z) y = fibCard (Z := Z) z := by
  by_contra hne
  set S : Set ℝ := {t | t ∈ Ioo a b ∧ t ≤ z ∧ fibCard (Z := Z) t = fibCard (Z := Z) y}
  have hSne : S.Nonempty := ⟨y, hy, le_of_lt hyz, rfl⟩
  have hSbdd : BddAbove S := ⟨z, fun t ht => ht.2.1⟩
  have hys : y ≤ sSup S := le_csSup hSbdd ⟨hy, le_of_lt hyz, rfl⟩
  have hsz : sSup S ≤ z := csSup_le hSne (fun t ht => ht.2.1)
  have hsab : sSup S ∈ Ioo a b :=
    ⟨lt_of_lt_of_le hy.1 hys, lt_of_le_of_lt hsz hz.2⟩
  obtain ⟨ε, hε, hεc⟩ := hlc (sSup S) hsab
  rcases eq_or_lt_of_le hsz with hseq | hslt
  · -- the supremum is `z`: a point of `S` just below it already has the value at `z`
    obtain ⟨t, htS, hlt⟩ := exists_lt_of_lt_csSup hSne (b := z - ε) (by linarith)
    have htle : t ≤ z := htS.2.1
    have hclose : |t - sSup S| < ε := by
      rw [abs_lt]
      constructor
      · linarith [hseq, hε]
      · linarith [htle, hseq]
    have h1 : fibCard (Z := Z) t = fibCard (Z := Z) (sSup S) := hεc t hclose
    have h2 : fibCard (Z := Z) t = fibCard (Z := Z) y := htS.2.2
    have h3 : fibCard (Z := Z) (sSup S) = fibCard (Z := Z) z := by rw [hseq]
    exact hne (h2 ▸ h1 ▸ h3)
  · -- the supremum is below `z`: it is a point of `S`, and so is a point just above it
    obtain ⟨t, htS, hlt⟩ := exists_lt_of_lt_csSup hSne (b := sSup S - ε) (by linarith)
    have htle : t ≤ sSup S := le_csSup hSbdd htS
    have hclose : |t - sSup S| < ε := by
      rw [abs_lt]
      constructor
      · linarith [hlt]
      · linarith [htle, hε]
    have hfs : fibCard (Z := Z) (sSup S) = fibCard (Z := Z) y := by
      rw [← hεc t hclose]; exact htS.2.2
    set t' : ℝ := (sSup S + min (sSup S + ε) z) / 2 with ht'def
    have hmin : sSup S < min (sSup S + ε) z := lt_min (by linarith) hslt
    have ht's : sSup S < t' := by simp only [ht'def]; linarith
    have ht'e : t' < sSup S + ε := by
      have h1 : min (sSup S + ε) z ≤ sSup S + ε := min_le_left _ _
      simp only [ht'def]; linarith
    have ht'z : t' ≤ z := by
      have h1 : min (sSup S + ε) z ≤ z := min_le_right _ _
      simp only [ht'def]; linarith
    have ht'ab : t' ∈ Ioo a b :=
      ⟨lt_trans hsab.1 ht's, lt_of_le_of_lt ht'z hz.2⟩
    have hcl' : |t' - sSup S| < ε := by
      rw [abs_lt]; constructor <;> linarith
    have ht'S : t' ∈ S :=
      ⟨ht'ab, ht'z, by rw [hεc t' hcl']; exact hfs⟩
    have : t' ≤ sSup S := le_csSup hSbdd ht'S
    linarith

/-- **A finite bad set forbids peaks.** -/
theorem not_isPeak_of_finite_badSet {Z : Set (Space 2)} (hB : (badSetNP Z).Finite)
    (x₀ : ℝ) : ¬ IsPeak Z x₀ := by
  intro hpeak
  -- a ball around `x₀` meeting `badSetNP Z` at most in `x₀`
  have hclosed : IsClosed ((badSetNP Z) \ {x₀}) :=
    (hB.subset Set.sdiff_subset).isClosed
  have hx₀ : x₀ ∉ (badSetNP Z) \ {x₀} := fun h => h.2 rfl
  have hopen : IsOpen (((badSetNP Z) \ {x₀})ᶜ) := hclosed.isOpen_compl
  have hnhds : ((badSetNP Z) \ {x₀})ᶜ ∈ 𝓝 x₀ := hopen.mem_nhds hx₀
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hnhds
  -- every point of the ball other than `x₀` has locally constant cardinality
  have hloc : ∀ t : ℝ, |t - x₀| < δ → t ≠ x₀ → LocConst Z t := by
    intro t ht hne
    by_contra hcon
    have hmem : t ∈ (badSetNP Z) \ {x₀} := ⟨hcon, by simpa using hne⟩
    exact hδsub (by rw [Metric.mem_ball, Real.dist_eq]; exact ht) hmem
  -- hence the cardinality is constant on each side of `x₀` inside the ball
  have hleft : ∀ t ∈ Ioo (x₀ - δ) x₀, ∀ t' ∈ Ioo (x₀ - δ) x₀,
      fibCard (Z := Z) t = fibCard (Z := Z) t' := by
    intro t ht t' ht'
    have hl : ∀ u ∈ Ioo (x₀ - δ) x₀, LocConst Z u := by
      intro u hu
      refine hloc u ?_ ?_
      · rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
      · linarith [hu.2]
    rcases lt_trichotomy t t' with h | h | h
    · exact fibCard_eq_of_locConst_on_Ioo (a := x₀ - δ) (b := x₀) hl ht ht' h
    · rw [h]
    · exact (fibCard_eq_of_locConst_on_Ioo (a := x₀ - δ) (b := x₀) hl ht' ht h).symm
  have hright : ∀ t ∈ Ioo x₀ (x₀ + δ), ∀ t' ∈ Ioo x₀ (x₀ + δ),
      fibCard (Z := Z) t = fibCard (Z := Z) t' := by
    intro t ht t' ht'
    have hr : ∀ u ∈ Ioo x₀ (x₀ + δ), LocConst Z u := by
      intro u hu
      refine hloc u ?_ ?_
      · rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
      · linarith [hu.1]
    rcases lt_trichotomy t t' with h | h | h
    · exact fibCard_eq_of_locConst_on_Ioo (a := x₀) (b := x₀ + δ) hr ht ht' h
    · rw [h]
    · exact (fibCard_eq_of_locConst_on_Ioo (a := x₀) (b := x₀ + δ) hr ht' ht h).symm
  -- the uniform bound on the ball contradicts the peak property
  set M : ℕ := max (fibCard (Z := Z) (x₀ - δ / 2))
    (max (fibCard (Z := Z) (x₀ + δ / 2)) (fibCard (Z := Z) x₀)) with hM
  obtain ⟨t, ht, hlt⟩ := hpeak δ hδ M
  rcases lt_trichotomy t x₀ with hlt' | heq | hgt'
  · rw [hleft t ⟨by rw [abs_lt] at ht; linarith [ht.1], hlt'⟩ (x₀ - δ / 2)
      ⟨by linarith, by linarith⟩] at hlt
    have hle : fibCard (Z := Z) (x₀ - δ / 2) ≤ M := by
      rw [hM]; exact le_max_left _ _
    omega
  · rw [heq] at hlt
    have hle : fibCard (Z := Z) x₀ ≤ M := by
      rw [hM]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  · rw [hright t ⟨hgt', by rw [abs_lt] at ht; linarith [ht.2]⟩ (x₀ + δ / 2)
      ⟨by linarith, by linarith⟩] at hlt
    have hle : fibCard (Z := Z) (x₀ + δ / 2) ≤ M := by
      rw [hM]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    omega

/-- **Finitely many points of non-local-constancy is a sufficient condition for uniform
finiteness.** -/
def BadSetFinite (S : OMinStructure) : Prop :=
  ∀ (Z : Set (Space 2)), S.Definable 2 Z → (∀ t : ℝ, (fibSet (Z := Z) t).Finite) →
    (badSetNP Z).Finite

theorem fibreBound_of_badSetFinite (h : BadSetFinite S) : FibreBound S :=
  fibreBound_of_noPeak fun Z hZ hfin x =>
    not_isPeak_of_finite_badSet (h Z hZ hfin) x

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.exists_local_bound_of_not_peak
#print axioms CountingOMinimal.exists_bound_on_compact
#print axioms CountingOMinimal.definable_invFam
#print axioms CountingOMinimal.fibSet_invFam
#print axioms CountingOMinimal.fibSet_invFam_finite
#print axioms CountingOMinimal.ncard_fiber_eq_fibCard
#print axioms CountingOMinimal.fibreBound_of_noPeak
#print axioms CountingOMinimal.noPeak_of_fibreBound
#print axioms CountingOMinimal.fibreBound_iff_noPeak
#print axioms CountingOMinimal.fibCard_eq_of_locConst_on_Ioo
#print axioms CountingOMinimal.not_isPeak_of_finite_badSet
#print axioms CountingOMinimal.fibreBound_of_badSetFinite
