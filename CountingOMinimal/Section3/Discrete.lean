/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The discreteness calculus for definable functions of one variable

Barroero--Widmer §3 needs one non-first-order input: a uniform bound on the number of
pieces (or of connected components) of the fibres of a definable family.  The obstruction
recorded in `Section3/Obstructions.lean` is that there is no definable "count" function:
`ℕ` is not definable, so `a ↦ #components(W_a)` cannot be used.  This file isolates what
o-minimality *does* give in that direction, and makes it machine checked:

* `not_continuousOn_strictMono_of_separated` — a function that is continuous and strictly
  monotone on a nondegenerate interval cannot take values in a `c`-separated set (`c > 0`).
  This is the analytic heart; it is where continuity (the intermediate value theorem) is
  used, and it is exactly what a *first-order* count would violate.
* `exists_const_breakpoints_of_separated` — van den Dries 3.1.2 sharpened: if the values of
  a definable `f` on `(a,b)` are `c`-separated, then `f` is **piecewise constant**, with the
  same finite breakpoint set that `exists_breakpoints` produces.
* `finite_range_of_separated` — hence the range on a bounded interval is **finite**.
* `not_injOn_of_separated` — hence **no definable injection from a nondegenerate interval
  into a separated set exists**: a definable "enumeration"/"index" of a fibre cannot be
  injective, i.e. there is no definable counting.
* `int_cast_separated`, `exists_const_breakpoints_of_intValued`, `not_injOn_of_intValued`,
  `exists_const_breakpoints_of_natValued`, `not_injOn_of_natValued` — the `ℤ`- and
  `ℕ`-valued forms.

Van den Dries, *Tame Topology and O-minimal Structures*, Theorem 3.1.2 (monotonicity) is the
only o-minimality input; the rest is the intermediate value theorem.  Nothing here uses a
`sorry`-ed statement of the statement layer.
-/
import CountingOMinimal.Section3.Monotonicity
import CountingOMinimal.Section3.Obstructions

open Set Function

open scoped ENNReal

namespace CountingOMinimal

noncomputable section

variable (S : OMinStructure)

/-! ## 1. The analytic heart: continuity defeats separation -/

/-- **A `c`-separated-valued function cannot be continuous and strictly monotone on a
nondegenerate interval.**  (Intermediate value theorem: the image of the interval is an
interval of positive length, so it contains two values closer than `c`.)

This is the reason a definable function taking values in a discrete set such as `ℤ` cannot be
strictly monotone; it is the only place where continuity is used. -/
theorem not_continuousOn_strictMono_of_separated {f : ℝ → ℝ} {x y c : ℝ} (hxy : x < y)
    (hc : 0 < c) (hcont : ContinuousOn f (Set.Ioo x y))
    (hmono : StrictMonoOn f (Set.Ioo x y) ∨ StrictAntiOn f (Set.Ioo x y))
    (hsep : ∀ u ∈ Set.Ioo x y, ∀ v ∈ Set.Ioo x y, f u ≠ f v → c ≤ |f u - f v|) : False := by
  set u : ℝ := x + (y - x) / 3 with hudef
  set v : ℝ := x + 2 * (y - x) / 3 with hvdef
  have hu : u ∈ Set.Ioo x y := by
    rw [hudef]; constructor <;> linarith
  have hv : v ∈ Set.Ioo x y := by
    rw [hvdef]; constructor <;> linarith
  have huv : u < v := by
    rw [hudef, hvdef]; linarith
  have hne : f u ≠ f v := by
    rcases hmono with h | h
    · exact (h hu hv huv).ne
    · exact (h hu hv huv).ne'
  have hcont' : ContinuousOn f (Set.Icc u v) :=
    hcont.mono fun z hz => ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩
  -- the two close values are always found in an interval of values of length `q - p`
  have key : ∀ (F : ℝ → ℝ) (p q : ℝ), p < q → Set.Ioo p q ⊆ F '' Set.Ioo u v →
      ∃ w₁ ∈ Set.Ioo x y, ∃ w₂ ∈ Set.Ioo x y, F w₁ ≠ F w₂ ∧ |F w₁ - F w₂| < c := by
    intro F p q hpq hsub
    set m : ℝ := min (c / 2) ((q - p) / 2) with hm
    have hmpos : 0 < m := lt_min (by linarith) (by linarith)
    have hmc : m ≤ c / 2 := min_le_left _ _
    have hmq : m ≤ (q - p) / 2 := min_le_right _ _
    have ht1 : p + m / 2 ∈ Set.Ioo p q := ⟨by linarith, by linarith⟩
    have ht2 : p + m ∈ Set.Ioo p q := ⟨by linarith, by linarith⟩
    obtain ⟨w₁, hw₁, hw₁eq⟩ := hsub ht1
    obtain ⟨w₂, hw₂, hw₂eq⟩ := hsub ht2
    refine ⟨w₁, ⟨lt_trans hu.1 hw₁.1, lt_trans hw₁.2 hv.2⟩,
      w₂, ⟨lt_trans hu.1 hw₂.1, lt_trans hw₂.2 hv.2⟩, ?_, ?_⟩
    · rw [hw₁eq, hw₂eq]; intro h; linarith
    · rw [hw₁eq, hw₂eq]
      have habs : |(p + m / 2) - (p + m)| = m / 2 := by
        rw [show p + m / 2 - (p + m) = -(m / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      rw [habs]; linarith
  have keyu := key f (f u) (f v)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨w₁, hw₁, w₂, hw₂, hwne, hlt2⟩ :=
      keyu hlt (intermediate_value_Ioo (le_of_lt huv) hcont')
    exact absurd (hsep w₁ hw₁ w₂ hw₂ hwne) (not_le.mpr hlt2)
  · obtain ⟨w₁, hw₁, w₂, hw₂, hwne, hlt2⟩ :=
      key f (f v) (f u) hlt (intermediate_value_Ioo' (le_of_lt huv) hcont')
    exact absurd (hsep w₁ hw₁ w₂ hw₂ hwne) (not_le.mpr hlt2)

/-! ## 2. Piecewise constancy for separated-valued definable functions -/

/-- **Van den Dries 3.1.2, sharpened: a definable function whose values on `(a,b)` are
`c`-separated is piecewise constant**, with the finite breakpoint set of `exists_breakpoints`:
on every open subinterval of `(a,b)` avoiding the breakpoints, `f` is constant. -/
theorem exists_const_breakpoints_of_separated {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (hsep : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, f u ≠ f v → c ≤ |f u - f v|) :
    ∃ F : Finset ℝ, (∀ z ∈ F, a < z ∧ z < b) ∧
      ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
        ∀ u ∈ Set.Ioo x y, ∀ v ∈ Set.Ioo x y, f u = f v := by
  obtain ⟨F, hF, hprop⟩ := exists_breakpoints S hf hab
  refine ⟨F, hF, fun x y hax hxy hyb havoid => ?_⟩
  obtain ⟨hcont, hcases⟩ := hprop x y hax hxy hyb havoid
  have hsep' : ∀ u ∈ Set.Ioo x y, ∀ v ∈ Set.Ioo x y, f u ≠ f v → c ≤ |f u - f v| :=
    fun u hu v hv hne =>
      hsep u ⟨lt_of_le_of_lt hax hu.1, lt_of_lt_of_le hu.2 hyb⟩
        v ⟨lt_of_le_of_lt hax hv.1, lt_of_lt_of_le hv.2 hyb⟩ hne
  rcases hcases with hconst | hmono | hanti
  · exact hconst
  · exact (not_continuousOn_strictMono_of_separated hxy hc hcont (Or.inl hmono) hsep').elim
  · exact (not_continuousOn_strictMono_of_separated hxy hc hcont (Or.inr hanti) hsep').elim

/-! ## 3. The pieces of a separated-valued definable function -/

/-- The breakpoint set together with the two endpoints of the interval. -/
def cutPoints (F : Finset ℝ) (a b : ℝ) : Finset ℝ := insert a (insert b F)

theorem mem_cutPoints {F : Finset ℝ} {a b w : ℝ} :
    w ∈ cutPoints F a b ↔ w = a ∨ w = b ∨ w ∈ F := by
  simp [cutPoints]

theorem subset_cutPoints (F : Finset ℝ) (a b : ℝ) : F ⊆ cutPoints F a b :=
  fun _ hw => mem_cutPoints.mpr (Or.inr (Or.inr hw))

/-- **The gaps between consecutive cut points**, as a finite set of pairs: these index the
pieces on which `f` is constant. -/
def pieces (F : Finset ℝ) (a b : ℝ) : Finset (ℝ × ℝ) :=
  ((cutPoints F a b) ×ˢ (cutPoints F a b)).filter
    (fun p => p.1 < p.2 ∧ ∀ w ∈ F, ¬ (p.1 < w ∧ w < p.2))

theorem mem_pieces {F : Finset ℝ} {a b : ℝ} {p : ℝ × ℝ} :
    p ∈ pieces F a b ↔ p.1 ∈ cutPoints F a b ∧ p.2 ∈ cutPoints F a b ∧ p.1 < p.2 ∧
      ∀ w ∈ F, ¬ (p.1 < w ∧ w < p.2) := by
  simp only [pieces, Finset.mem_filter, Finset.mem_product]
  tauto

/-- Every point that is not a breakpoint lies in the interior of one of the pieces. -/
theorem exists_piece_of_not_mem {F : Finset ℝ} {a b z : ℝ}
    (hF : ∀ w ∈ F, a < w ∧ w < b) (hz : z ∈ Set.Ioo a b) (hzF : z ∉ F) :
    ∃ p ∈ pieces F a b, p.1 < z ∧ z < p.2 ∧ a ≤ p.1 ∧ p.2 ≤ b := by
  classical
  have hne1 : ((cutPoints F a b).filter (fun w => w < z)).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨mem_cutPoints.mpr (Or.inl rfl), hz.1⟩⟩
  have hne2 : ((cutPoints F a b).filter (fun w => z < w)).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨mem_cutPoints.mpr (Or.inr (Or.inl rfl)), hz.2⟩⟩
  let x : ℝ := ((cutPoints F a b).filter (fun w => w < z)).max' hne1
  let y : ℝ := ((cutPoints F a b).filter (fun w => z < w)).min' hne2
  have hxC : x ∈ cutPoints F a b := (Finset.mem_filter.mp (Finset.max'_mem _ hne1)).1
  have hxz : x < z := (Finset.mem_filter.mp (Finset.max'_mem _ hne1)).2
  have hyC : y ∈ cutPoints F a b := (Finset.mem_filter.mp (Finset.min'_mem _ hne2)).1
  have hzy : z < y := (Finset.mem_filter.mp (Finset.min'_mem _ hne2)).2
  have hnovoid : ∀ w ∈ F, ¬ (x < w ∧ w < y) := by
    intro w hwF hcon
    obtain ⟨h1, h2⟩ := hcon
    rcases lt_trichotomy w z with h | h | h
    · have hmem : w ∈ (cutPoints F a b).filter (fun w => w < z) :=
        Finset.mem_filter.mpr ⟨mem_cutPoints.mpr (Or.inr (Or.inr hwF)), h⟩
      have hle : w ≤ x := Finset.le_max' _ w hmem
      linarith
    · exact hzF (h ▸ hwF)
    · have hmem : w ∈ (cutPoints F a b).filter (fun w => z < w) :=
        Finset.mem_filter.mpr ⟨mem_cutPoints.mpr (Or.inr (Or.inr hwF)), h⟩
      have hle : y ≤ w := Finset.min'_le _ w hmem
      linarith
  have hax : a ≤ x := by
    rcases mem_cutPoints.mp hxC with h | h | h
    · exact le_of_eq h.symm
    · linarith [hz.2]
    · exact le_of_lt (hF x h).1
  have hyb : y ≤ b := by
    rcases mem_cutPoints.mp hyC with h | h | h
    · linarith [hz.1]
    · exact le_of_eq h
    · exact le_of_lt (hF y h).2
  exact ⟨(x, y), mem_pieces.mpr ⟨hxC, hyC, lt_trans hxz hzy, hnovoid⟩, hxz, hzy, hax, hyb⟩

/-- **A separated-valued definable function has finite range on a bounded interval.**  This is
the precise sense in which o-minimality forbids a definable "counting" function: a definable
`f` whose values in `(a,b)` are separated (in particular `ℤ`- or `ℕ`-valued, or valued in a
lattice) takes only finitely many values there. -/
theorem finite_range_of_separated {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (hsep : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, f u ≠ f v → c ≤ |f u - f v|) :
    (f '' Set.Ioo a b).Finite := by
  obtain ⟨F, hF, hconst⟩ := exists_const_breakpoints_of_separated S hf hab hc hsep
  set T : Finset ℝ := (cutPoints F a b).image f ∪
    (pieces F a b).image (fun p => f ((p.1 + p.2) / 2)) with hT
  refine Set.Finite.subset T.finite_toSet ?_
  rintro v ⟨z, hz, rfl⟩
  by_cases hzC : z ∈ cutPoints F a b
  · rw [hT]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem f hzC)
  · have hzF : z ∉ F := fun h => hzC (subset_cutPoints F a b h)
    obtain ⟨p, hp, hpz, hzp, hax, hyb⟩ := exists_piece_of_not_mem hF hz hzF
    have hnovoid : ∀ w ∈ F, ¬ (p.1 < w ∧ w < p.2) := (mem_pieces.mp hp).2.2.2
    have hmid : (p.1 + p.2) / 2 ∈ Set.Ioo p.1 p.2 := ⟨by linarith, by linarith⟩
    have heq : f z = f ((p.1 + p.2) / 2) :=
      hconst p.1 p.2 hax (lt_trans hpz hzp) hyb hnovoid z ⟨hpz, hzp⟩
        ((p.1 + p.2) / 2) hmid
    rw [hT, heq]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)

/-- **No definable injection from a nondegenerate interval into a `c`-separated set.**  This is
the formal content of "there is no definable counting/index function": an injective definable
map out of an interval takes two values closer than `c`, which a separated set forbids. -/
theorem not_injOn_of_separated {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (hsep : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, f u ≠ f v → c ≤ |f u - f v|) :
    ¬ Set.InjOn f (Set.Ioo a b) := by
  intro hinj
  obtain ⟨F, hF, hconst⟩ := exists_const_breakpoints_of_separated S hf hab hc hsep
  have hzex : ∃ z ∈ Set.Ioo a b, z ∉ F := by
    by_contra h
    push Not at h
    exact Set.Ioo_infinite hab (Set.Finite.subset F.finite_toSet fun z hz => h z hz)
  obtain ⟨z, hzIoo, hzF⟩ := hzex
  obtain ⟨p, hp, hpz, hzp, hax, hyb⟩ := exists_piece_of_not_mem hF hzIoo hzF
  have hnovoid : ∀ w ∈ F, ¬ (p.1 < w ∧ w < p.2) := (mem_pieces.mp hp).2.2.2
  have hlt : p.1 < p.2 := (mem_pieces.mp hp).2.2.1
  have hpiece : f ((2 * p.1 + p.2) / 3) = f ((p.1 + 2 * p.2) / 3) :=
    hconst p.1 p.2 hax hlt hyb hnovoid ((2 * p.1 + p.2) / 3)
      ⟨by linarith, by linarith⟩ ((p.1 + 2 * p.2) / 3) ⟨by linarith, by linarith⟩
  have hxIoo : (2 * p.1 + p.2) / 3 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hyIoo : (p.1 + 2 * p.2) / 3 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have := hinj hxIoo hyIoo hpiece
  linarith

/-! ## 4. The integer-valued and natural-valued forms -/

/-- Distinct integers differ by at least `1` as real numbers. -/
theorem int_cast_separated {k m : ℤ} (h : k ≠ m) : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
  have hne : k - m ≠ 0 := sub_ne_zero.mpr h
  have h1 : (1 : ℤ) ≤ |k - m| := Int.one_le_abs hne
  have h2 : (1 : ℝ) ≤ ((|k - m| : ℤ) : ℝ) := by exact_mod_cast h1
  rwa [Int.cast_abs, Int.cast_sub] at h2

/-- Distinct naturals differ by at least `1` as real numbers. -/
theorem nat_cast_separated {k m : ℕ} (h : k ≠ m) : (1 : ℝ) ≤ |(k : ℝ) - (m : ℝ)| := by
  have h' : (k : ℤ) ≠ (m : ℤ) := by exact_mod_cast h
  simpa using int_cast_separated h'

/-- **A definable integer-valued function is piecewise constant**: on `(a,b)` it has a finite
breakpoint set, and it is constant on every open subinterval avoiding it. -/
theorem exists_const_breakpoints_of_intValued {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (hab : a < b) (hint : ∀ x ∈ Set.Ioo a b, ∃ k : ℤ, f x = (k : ℝ)) :
    ∃ F : Finset ℝ, (∀ z ∈ F, a < z ∧ z < b) ∧
      ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
        ∀ u ∈ Set.Ioo x y, ∀ v ∈ Set.Ioo x y, f u = f v := by
  refine exists_const_breakpoints_of_separated S hf hab (by norm_num : (0 : ℝ) < 1) ?_
  intro u hu v hv hne
  obtain ⟨k, hk⟩ := hint u hu
  obtain ⟨m, hm⟩ := hint v hv
  rw [hk, hm]
  exact int_cast_separated (by intro h; exact hne (by rw [hk, hm, h]))

/-- **A definable natural-valued function is piecewise constant.** -/
theorem exists_const_breakpoints_of_natValued {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (hab : a < b) (hval : ∀ x ∈ Set.Ioo a b, ∃ k : ℕ, f x = (k : ℝ)) :
    ∃ F : Finset ℝ, (∀ z ∈ F, a < z ∧ z < b) ∧
      ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
        ∀ u ∈ Set.Ioo x y, ∀ v ∈ Set.Ioo x y, f u = f v := by
  refine exists_const_breakpoints_of_intValued S hf hab ?_
  intro x hx
  obtain ⟨k, hk⟩ := hval x hx
  exact ⟨k, by push_cast [hk]; ring_nf⟩

/-- **The range of a definable integer-valued function on a bounded interval is finite.** -/
theorem finite_range_of_intValued {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (hab : a < b) (hint : ∀ x ∈ Set.Ioo a b, ∃ k : ℤ, f x = (k : ℝ)) :
    (f '' Set.Ioo a b).Finite := by
  refine finite_range_of_separated S hf hab (by norm_num : (0 : ℝ) < 1) ?_
  intro u hu v hv hne
  obtain ⟨k, hk⟩ := hint u hu
  obtain ⟨m, hm⟩ := hint v hv
  rw [hk, hm]
  exact int_cast_separated (by intro h; exact hne (by rw [hk, hm, h]))

/-- **No definable injection from a nondegenerate interval into `ℤ`.**  This is the exact
statement that a definable "index" of a family cannot be injective, i.e. that there is no
definable counting function. -/
theorem not_injOn_of_intValued {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (hab : a < b) (hint : ∀ x ∈ Set.Ioo a b, ∃ k : ℤ, f x = (k : ℝ)) :
    ¬ Set.InjOn f (Set.Ioo a b) := by
  refine not_injOn_of_separated S hf hab (by norm_num : (0 : ℝ) < 1) ?_
  intro u hu v hv hne
  obtain ⟨k, hk⟩ := hint u hu
  obtain ⟨m, hm⟩ := hint v hv
  rw [hk, hm]
  exact int_cast_separated (by intro h; exact hne (by rw [hk, hm, h]))

/-- **No definable injection from a nondegenerate interval into `ℕ`.** -/
theorem not_injOn_of_natValued {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (hab : a < b) (hval : ∀ x ∈ Set.Ioo a b, ∃ k : ℕ, f x = (k : ℝ)) :
    ¬ Set.InjOn f (Set.Ioo a b) := by
  refine not_injOn_of_intValued S hf hab ?_
  intro x hx
  obtain ⟨k, hk⟩ := hval x hx
  exact ⟨k, by push_cast [hk]; ring_nf⟩

/-! ## 5. The count of a definable family is never a definable unbounded function -/

/-- **A definable integer-valued function is bounded on a bounded interval.** -/
theorem exists_abs_bound_of_intValued {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} (hab : a < b) (hint : ∀ x ∈ Set.Ioo a b, ∃ k : ℤ, f x = (k : ℝ)) :
    ∃ M : ℕ, ∀ x ∈ Set.Ioo a b, |f x| ≤ (M : ℝ) := by
  obtain hfin := finite_range_of_intValued S hf hab hint
  refine ⟨hfin.toFinset.sup (fun v => ⌈|v|⌉₊), fun x hx => ?_⟩
  have hxmem : f x ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩
  have h2 : |f x| ≤ ((⌈|f x|⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h3 : ((⌈|f x|⌉₊ : ℕ) : ℝ) ≤ ((hfin.toFinset.sup (fun v => ⌈|v|⌉₊) : ℕ) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun v => ⌈|v|⌉₊) hxmem
  linarith

/-- The fibre of `Z ⊆ Space 2 = ℝ × ℝ` over the parameter `t : ℝ`, as a subset of `Space 1`. -/
def fibAt (Z : Set (Space 2)) (t : ℝ) : Set (Space 1) :=
  fiber (m := 1) (n := 1) Z (fun _ : Fin 1 => t)

/-- **The obstruction, sharpened: a definable counting function is bounded.**  If the fibre
cardinality of a family `Z ⊆ Space 2 = ℝ × ℝ` with finite fibres is realised on an interval by
a *definable* function `φ`, then the fibre cardinalities are uniformly bounded on that
interval.  Contrapositive: a definable family of finite fibres with unbounded fibre cardinality
has **no** definable count.

This is the precise content of the note in `Section3/Obstructions.lean`: the only reason the
uniform bound on fibre cardinalities is not a one-line consequence of o-minimality is that
`t ↦ #Z_t` is not a definable function — and it provably cannot be one, in this sharp sense. -/
theorem ncard_fiber_bounded_of_definable_count {Z : Set (Space 2)} (_hZ : S.Definable 2 Z)
    {φ : ℝ → ℝ} (hφ : S.Definable 2 (graphF φ)) {a b : ℝ} (hab : a < b)
    (_hfin : ∀ t ∈ Set.Ioo a b, (fibAt Z t).Finite)
    (hcount : ∀ t ∈ Set.Ioo a b, ((fibAt Z t).ncard : ℝ) = φ t) :
    ∃ M : ℕ, ∀ t ∈ Set.Ioo a b, (fibAt Z t).ncard ≤ M := by
  have hint : ∀ t ∈ Set.Ioo a b, ∃ k : ℤ, φ t = (k : ℝ) := by
    intro t ht
    refine ⟨((fibAt Z t).ncard : ℤ), ?_⟩
    push_cast
    rw [hcount t ht]
  obtain ⟨M, hM⟩ := exists_abs_bound_of_intValued S hφ hab hint
  refine ⟨M, fun t ht => ?_⟩
  have h1 : ((fibAt Z t).ncard : ℝ) ≤ (M : ℝ) := by
    rw [hcount t ht]
    exact le_trans (le_abs_self _) (hM t ht)
  exact_mod_cast h1

/-- **The obstruction in the currency of Barroero--Widmer's Corollary 3.13.**  If the number of
connected components of the fibres of a definable family `W ⊆ Space 2 = ℝ × ℝ` is realised on an
interval by a *definable* function `φ`, then the component counts are uniformly bounded there.

Contrapositive: a definable family of subsets of `ℝ` with **unbounded** numbers of components
admits no definable component count.  Together with
`Section3/Obstructions.lean` (`uniform_component_bound_k0`, `uf_of_uniform_component_bound`) and
`Section3/FibreCard.lean` (`ncard_bounded_or_peak`) this pins the missing input of the `n = 1`
case of Corollary 3.13: it is not a counting problem. -/
theorem components_bounded_of_definable_count {W : Set (Space 2)} (hW : S.Definable 2 W)
    {φ : ℝ → ℝ} (hφ : S.Definable 2 (graphF φ)) {a b : ℝ} (hab : a < b)
    (hcount : ∀ t ∈ Set.Ioo a b,
      ((ENat.card (ConnectedComponents ↥(fibAt W t))).toNat : ℝ) = φ t) :
    ∃ M : ℕ, ∀ t ∈ Set.Ioo a b,
      ENat.card (ConnectedComponents ↥(fibAt W t)) ≤ (M : ENat) := by
  obtain ⟨M, hM⟩ := exists_abs_bound_of_intValued S hφ hab fun t ht =>
    ⟨((ENat.card (ConnectedComponents ↥(fibAt W t))).toNat : ℤ), by
      push_cast
      rw [hcount t ht]⟩
  refine ⟨M, fun t ht => ?_⟩
  have hfin : ENat.card (ConnectedComponents ↥(fibAt W t)) ≠ ⊤ :=
    (finite_components_fiber S hW (fun _ : Fin 1 => t)).ne
  have h1 : ((ENat.card (ConnectedComponents ↥(fibAt W t))).toNat : ℝ) ≤ (M : ℝ) := by
    rw [hcount t ht]
    exact le_trans (le_abs_self _) (hM t ht)
  have h2 : (ENat.card (ConnectedComponents ↥(fibAt W t))).toNat ≤ M := by exact_mod_cast h1
  calc ENat.card (ConnectedComponents ↥(fibAt W t))
      = ((ENat.card (ConnectedComponents ↥(fibAt W t))).toNat : ENat) :=
        (ENat.natCast_toNat hfin).symm
    _ ≤ (M : ENat) := by exact_mod_cast h2

/-! ## 6. The general form: an empty-interior range forces piecewise constancy -/

/-- **A continuous injective function on a nonempty open interval has a nondegenerate open
interval in its image** (intermediate value theorem).  This is the "open mapping" half of the
discreteness dichotomy. -/
theorem exists_Ioo_subset_image_of_continuousOn_injOn {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Ioo x y)) (hinj : Set.InjOn f (Set.Ioo x y)) :
    ∃ p q : ℝ, p < q ∧ Set.Ioo p q ⊆ f '' Set.Ioo x y := by
  have hu : (2 * x + y) / 3 ∈ Set.Ioo x y := ⟨by linarith, by linarith⟩
  have hv : (x + 2 * y) / 3 ∈ Set.Ioo x y := ⟨by linarith, by linarith⟩
  have huv : (2 * x + y) / 3 < (x + 2 * y) / 3 := by linarith
  have hne : f ((2 * x + y) / 3) ≠ f ((x + 2 * y) / 3) := by
    intro h
    exact absurd (hinj hu hv h) (by linarith)
  have hcont' : ContinuousOn f (Set.Icc ((2 * x + y) / 3) ((x + 2 * y) / 3)) :=
    hcont.mono fun z hz =>
      ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨f ((2 * x + y) / 3), f ((x + 2 * y) / 3), hlt, fun z hz => ?_⟩
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Ioo (le_of_lt huv) hcont' hz
    exact ⟨w, ⟨lt_trans hu.1 hw.1, lt_trans hw.2 hv.2⟩, hw'⟩
  · refine ⟨f ((x + 2 * y) / 3), f ((2 * x + y) / 3), hlt, fun z hz => ?_⟩
    obtain ⟨w, hw, hw'⟩ := intermediate_value_Ioo' (le_of_lt huv) hcont' hz
    exact ⟨w, ⟨lt_trans hu.1 hw.1, lt_trans hw.2 hv.2⟩, hw'⟩

/-- **A definable function whose range on `(a,b)` has empty interior is piecewise constant** on
the breakpoints of `exists_breakpoints`.  This is the most reusable form of the discreteness
statement: it covers `ℤ`-valued, `ℕ`-valued, lattice-valued and `c`-separated-valued functions,
but also e.g. any range contained in a set of empty interior.  (A continuous non-constant
function on an interval has a nondegenerate interval in its image, so an empty-interior range is
only possible for step functions.) -/
theorem exists_const_breakpoints_of_empty_interior_range {f : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) {a b : ℝ} (hab : a < b)
    (hint : interior (f '' Set.Ioo a b) = ∅) :
    ∃ F : Finset ℝ, (∀ z ∈ F, a < z ∧ z < b) ∧
      ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
        ∀ u ∈ Set.Ioo x y, ∀ v ∈ Set.Ioo x y, f u = f v := by
  obtain ⟨F, hF, hprop⟩ := exists_breakpoints S hf hab
  refine ⟨F, hF, fun x y hax hxy hyb havoid => ?_⟩
  obtain ⟨hcont, hcases⟩ := hprop x y hax hxy hyb havoid
  have hsub : Set.Ioo x y ⊆ Set.Ioo a b :=
    fun z hz => ⟨lt_of_le_of_lt hax hz.1, lt_of_lt_of_le hz.2 hyb⟩
  rcases hcases with hconst | hmono | hanti
  · exact hconst
  · exfalso
    obtain ⟨p, q, hpq, hsubimg⟩ :=
      exists_Ioo_subset_image_of_continuousOn_injOn hxy hcont hmono.injOn
    have hopen : Set.Ioo p q ⊆ interior (f '' Set.Ioo a b) :=
      interior_maximal (fun z hz => by
        obtain ⟨w, hw, hw'⟩ := hsubimg hz
        exact ⟨w, hsub hw, hw'⟩) isOpen_Ioo
    rw [hint] at hopen
    obtain ⟨z, hz⟩ := (Set.nonempty_Ioo.mpr hpq : (Set.Ioo p q).Nonempty)
    exact hopen hz
  · exfalso
    obtain ⟨p, q, hpq, hsubimg⟩ :=
      exists_Ioo_subset_image_of_continuousOn_injOn hxy hcont hanti.injOn
    have hopen : Set.Ioo p q ⊆ interior (f '' Set.Ioo a b) :=
      interior_maximal (fun z hz => by
        obtain ⟨w, hw, hw'⟩ := hsubimg hz
        exact ⟨w, hsub hw, hw'⟩) isOpen_Ioo
    rw [hint] at hopen
    obtain ⟨z, hz⟩ := (Set.nonempty_Ioo.mpr hpq : (Set.Ioo p q).Nonempty)
    exact hopen hz

/-- **The obstruction as a negative statement.**  If the fibre cardinalities of a definable
family `Z ⊆ Space 2` are unbounded on `(a,b)` and the fibres are finite, then no definable
function realises the count there: a definable count is automatically bounded.  This is the
exact contrapositive of `ncard_fiber_bounded_of_definable_count`, and it is the precise form of
the remark in `Section3/Obstructions.lean` that "there is no definable count function". -/
theorem no_definable_count_of_unbounded {Z : Set (Space 2)} (hZ : S.Definable 2 Z) {a b : ℝ}
    (hab : a < b) (hfin : ∀ t ∈ Set.Ioo a b, (fibAt Z t).Finite)
    (hunb : ∀ N : ℕ, ∃ t ∈ Set.Ioo a b, N < (fibAt Z t).ncard) {φ : ℝ → ℝ}
    (hφ : S.Definable 2 (graphF φ)) :
    ¬ ∀ t ∈ Set.Ioo a b, ((fibAt Z t).ncard : ℝ) = φ t := by
  intro hcount
  obtain ⟨M, hM⟩ := ncard_fiber_bounded_of_definable_count S hZ hφ hab hfin hcount
  obtain ⟨t, ht, hlt⟩ := hunb M
  exact absurd (hM t ht) (not_le.mpr hlt)

end

end CountingOMinimal
