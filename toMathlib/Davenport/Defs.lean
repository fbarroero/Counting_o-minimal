/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Davenport's lemma: definitions

We formalize the main theorem of

* H. Davenport, *On a principle of Lipschitz*, J. London Math. Soc. 26 (1951), 179–183.

Let `R` be a compact subset of `ℝⁿ` (here `ι → ℝ` for a finite type `ι`) such that every line
parallel to a coordinate axis — of `R` itself as well as of every projection of `R` onto a
coordinate subspace — meets the set in at most `h` intervals.

Then `|N(R) - V(R)| ≤ ∑ m ∈ range n, h ^ (n - m) * V_m`, where `N(R)` is the number of points of
`R` with integer coordinates, `V(R)` is the volume of `R` and `V_m` is the sum of the
`m`-dimensional volumes of the projections of `R` onto the `m`-dimensional coordinate subspaces.

This file contains the definitions needed to state the theorem.

## Main definitions

* `Davenport.IsUnionOfIntervals h S`: the set `S : Set ℝ` is a union of at most `h` intervals.
* `Davenport.cyl S R`: the cylinder over the projection of `R` on the coordinates in `S`.
* `Davenport.lineSection E i x`: the section of `E` by the line through `x` parallel to the `i`-th
  coordinate axis, as a subset of `ℝ`.
* `Davenport.Conditions h R`: Davenport's condition for `R`: the set `R` and every projection of
  it on a coordinate subspace is met by every line parallel to a coordinate axis in a set of at
  most `h` intervals.
* `Davenport.latticeCount R`: the number `N(R)` of points of `R` with integer coordinates.
* `Davenport.projVolume R m`: the sum `V_m` of the `m`-dimensional volumes of the projections of
  `R` onto the coordinate subspaces of dimension `m`.

## Implementation notes

The projection of `R : Set (ι → ℝ)` onto the coordinate subspace spanned by the coordinates in
`s : Finset ι` is modelled by `s.restrict '' R : Set (s → ℝ)`, so that its `#s`-dimensional
volume is simply its measure with respect to `volume` on `s → ℝ`. To keep the measures and sets
of the argument in the single space `ι → ℝ`, we use the cylinder `cyl s R` over this projection.

Davenport states two conditions on `R`: one for `R` itself and one for its projections. They are
the same statement applied to every set of coordinates — all of them in the first case, a proper
subset in the second — so we state them as the single condition `Conditions.line`. Nothing is
lost: `Conditions.line_univ` and `Conditions.proj_line` recover the two conditions of the paper,
`Conditions.of_line_proj_line` derives the merged condition from them, and `Conditions.iff_pair`
states the equivalence in one line.

Lines parallel to a coordinate axis are described by `lineSection`, which asks for a point of the
set that agrees with `x` off the `i`-th coordinate, rather than by `Function.update`. In this way
`Conditions`, and the statement of Davenport's theorem, need no decidable equality on `ι`; the
formulation with `update`, convenient in proofs, is `lineSection_eq_setOf_update`.
-/

open MeasureTheory Set Function

@[expose] public section

namespace Davenport

/-- `IsUnionOfIntervals h S` means that the set `S` of real numbers is a union of at most `h`
intervals. Intervals are allowed to be of any kind (open, closed, degenerate, empty, ...) and are
not required to be disjoint. -/
abbrev IsUnionOfIntervals (h : ℕ) (S : Set ℝ) : Prop :=
  ∃ I : Fin h → Set ℝ, (∀ k, (I k).OrdConnected) ∧ S = ⋃ k, I k

variable {ι : Type*}

/-- The cylinder over the projection of `R` on the coordinates in `S`: the set of points whose
coordinates in `S` agree with those of a point of `R`. -/
def cyl (S : Finset ι) (R : Set (ι → ℝ)) : Set (ι → ℝ) := S.restrict ⁻¹' (S.restrict '' R)

lemma mem_cyl {S : Finset ι} {R : Set (ι → ℝ)} {x : ι → ℝ} :
    x ∈ cyl S R ↔ ∃ y ∈ R, ∀ i ∈ S, y i = x i := by
  simp only [cyl, mem_preimage, mem_image, funext_iff, Finset.restrict, Subtype.forall]

/-- The cylinder over all the coordinates is `R` itself. -/
lemma cyl_univ [Fintype ι] (R : Set (ι → ℝ)) : cyl Finset.univ R = R := by
  have hinj : Function.Injective (fun x : ι → ℝ ↦ (Finset.univ : Finset ι).restrict x) :=
    fun x y h ↦
    funext fun i ↦ by simpa using congrFun h ⟨i, Finset.mem_univ i⟩
  rw [cyl, Set.preimage_image_eq _ hinj]

/-- The section of `E` by the line through `x` parallel to the `i`-th coordinate axis, as a set of
values of the `i`-th coordinate: the `t` such that the point obtained from `x` by replacing its
`i`-th coordinate with `t` lies in `E`.

It is phrased without `Function.update`, so that it needs no decidable equality on `ι`; see
`lineSection_eq_setOf_update` for the formulation with `update`. -/
def lineSection (E : Set (ι → ℝ)) (i : ι) (x : ι → ℝ) : Set ℝ :=
  {t | ∃ y ∈ E, y i = t ∧ ∀ j ≠ i, y j = x j}

lemma lineSection_eq_setOf_update [DecidableEq ι] (E : Set (ι → ℝ)) (i : ι) (x : ι → ℝ) :
    lineSection E i x = {t | update x i t ∈ E} := by
  ext t
  constructor
  · rintro ⟨y, hy, hyi, hyx⟩
    rwa [mem_ofPred_eq, update_eq_iff.mpr ⟨hyi.symm, fun j hj ↦ (hyx j hj).symm⟩]
  · exact fun ht ↦ ⟨_, ht, update_self .., fun j hj ↦ update_of_ne hj ..⟩

/-- Restricting a function to a set of coordinates commutes with updating one of them. -/
@[simp]
lemma restrict_update [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) (i : S) (t : ℝ) :
    S.restrict (update x i t) = update (S.restrict x) i t := by
  funext j
  rcases eq_or_ne j i with rfl | hji
  · simp
  · have hji' : (j : ι) ≠ i := fun H ↦ hji (Subtype.ext H)
    simp only [Finset.restrict, update_of_ne hji, update_of_ne hji']

/-- A section of the cylinder `cyl S R` along a coordinate in `S` is the corresponding section of
the projection of `R` on the coordinates in `S`. -/
lemma lineSection_cyl (S : Finset ι) (R : Set (ι → ℝ)) (i : S) (x : ι → ℝ) :
    lineSection (cyl S R) i x = lineSection (S.restrict '' R) i (S.restrict x) := by
  classical
  simp only [lineSection_eq_setOf_update, cyl, mem_preimage, restrict_update]

/-- Every function on a set of coordinates extends to a function on all coordinates. -/
lemma exists_restrict_eq (S : Finset ι) (x : S → ℝ) : ∃ y : ι → ℝ, S.restrict y = x := by
  classical
  refine ⟨fun j ↦ if h : j ∈ S then x ⟨j, h⟩ else 0, ?_⟩
  funext i
  simp only [Finset.restrict_def, dite_eq_left i.property]

/-- The condition of Davenport's paper for a subset `R` of `ι → ℝ` and a natural number `h`:
any line parallel to a coordinate axis meets `R`, and the projection of `R` on any coordinate
subspace, in a set which consists of at most `h` intervals.

Davenport's conditions (1) and (2) are the cases `S = univ` and `S ≠ univ` of the single field
`line`; see `Conditions.line_univ`, `Conditions.proj_line` and `Conditions.of_line_proj_line`,
which show that this is neither weaker nor stronger than the pair stated in the paper. -/
structure Conditions (h : ℕ) (R : Set (ι → ℝ)) : Prop where
  /-- Any line parallel to the `i`-th coordinate axis, for `i ∈ S`, meets the projection of `R` on
  the coordinates in `S` in a set which consists of at most `h` intervals. -/
  line : ∀ S : Finset ι, ∀ i ∈ S, ∀ x : ι → ℝ, IsUnionOfIntervals h (lineSection (cyl S R) i x)

variable {h : ℕ} {R : Set (ι → ℝ)}

/-- The field `Conditions.line`, with the line written using `Function.update`. -/
theorem Conditions.line_update [DecidableEq ι] (hc : Conditions h R) (S : Finset ι) {i : ι}
    (hi : i ∈ S) (x : ι → ℝ) : IsUnionOfIntervals h {t : ℝ | update x i t ∈ cyl S R} := by
  rw [← lineSection_eq_setOf_update]
  exact hc.line S i hi x

/-- Condition (1) of Davenport's paper, recovered from the merged condition: any line parallel to
a coordinate axis meets `R` in at most `h` intervals. -/
theorem Conditions.line_univ [Finite ι] (hc : Conditions h R) (i : ι) (x : ι → ℝ) :
    IsUnionOfIntervals h (lineSection R i x) := by
  have := Fintype.ofFinite ι
  simpa only [cyl_univ] using hc.line Finset.univ i (Finset.mem_univ i) x

/-- Condition (2) of Davenport's paper, recovered from the merged condition: any line parallel to
the `i`-th axis meets the projection of `R` on the coordinates in `S` in at most `h` intervals. -/
theorem Conditions.proj_line (hc : Conditions h R) (S : Finset ι) (i : S) (x : S → ℝ) :
    IsUnionOfIntervals h (lineSection (S.restrict '' R) i x) := by
  obtain ⟨y, rfl⟩ := exists_restrict_eq S x
  rw [← lineSection_cyl]
  exact hc.line S i i.property y

/-- The two conditions (1) and (2) of Davenport's paper imply the merged condition: merging them
loses nothing. -/
theorem Conditions.of_line_proj_line [Fintype ι]
    (hline : ∀ (i : ι) (x : ι → ℝ), IsUnionOfIntervals h (lineSection R i x))
    (hproj : ∀ (S : Finset ι), S ≠ Finset.univ → ∀ (i : S) (x : S → ℝ),
      IsUnionOfIntervals h (lineSection (S.restrict '' R) i x)) :
    Conditions h R where
  line S i hi x := by
    by_cases hS : S = Finset.univ
    · subst hS
      rw [cyl_univ]
      exact hline i x
    · have := hproj S hS ⟨i, hi⟩ (S.restrict x)
      rw [← lineSection_cyl] at this
      exact this

/-- **Davenport's condition is the pair of conditions (1) and (2) of the paper**, as a single
equivalence: the merged condition is neither stronger nor weaker than the conjunction of the two
conditions Davenport states. -/
theorem Conditions.iff_pair [Fintype ι] :
    Conditions h R ↔
      (∀ (i : ι) (x : ι → ℝ), IsUnionOfIntervals h (lineSection R i x)) ∧
        ∀ (S : Finset ι), S ≠ Finset.univ → ∀ (i : S) (x : S → ℝ),
          IsUnionOfIntervals h (lineSection (S.restrict '' R) i x) :=
  ⟨fun hc ↦ ⟨hc.line_univ, fun S _ i x ↦ hc.proj_line S i x⟩,
    fun ⟨hline, hproj⟩ ↦ .of_line_proj_line hline hproj⟩

/-- The number `N(R)` of points with integer coordinates in `R` (it is `0` if there are
infinitely many such points). -/
noncomputable def latticeCount (R : Set (ι → ℝ)) : ℕ :=
  ((fun (z : ι → ℤ) (i : ι) ↦ (z i : ℝ)) ⁻¹' R).ncard

/-- The sum `V_m` of the `m`-dimensional volumes of the projections of `R` on the various
coordinate subspaces obtained by equating `n - m` coordinates to zero.

Note that for `m = 0` this is `1` if `R` is nonempty and `0` if `R` is empty. -/
noncomputable def projVolume [Fintype ι] (R : Set (ι → ℝ)) (m : ℕ) : ℝ :=
  ∑ s ∈ Finset.powersetCard m Finset.univ, volume.real (s.restrict '' R)

end Davenport
