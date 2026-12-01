module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.GaussSum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryFourierSums

open Complex Finset AddChar

variable {q : ℕ} [NeZero q]

/-- Negative-phase additive orthogonality, with the cardinality left explicit. -/
theorem additive_sum (k : ZMod q) :
    ∑ d : ZMod q, ZMod.stdAddChar (-(k*d)) = if k = 0 then (q : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, map_zero_eq_one]
  · rw [ite_eq_right hk]
    simpa only [mulShift_apply, neg_mul] using
      sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q (neg_ne_zero.mpr hk))

/-- The actual Gauss sum at the negative shifted frequency, without a primitivity premise. -/
theorem character_sum (κ : DirichletCharacter ℂ q) (k : ZMod q) :
    (∑ d : ZMod q, κ d * ZMod.stdAddChar (-(k*d))) =
      gaussSum κ (ZMod.stdAddChar.mulShift (-k)) := by
  unfold gaussSum
  congr 1
  ext d
  simp only [mulShift_apply, neg_mul]

/-- The actual negative-phase Ramanujan sum runs over units in the residue ring. -/
noncomputable def ramanujan (k : ZMod q) : ℂ :=
  ∑ d : ZMod q, if IsUnit d then ZMod.stdAddChar (-(k*d)) else 0

/-- The Ramanujan sum is exactly the shifted Gauss sum of the principal character. -/
theorem ramanujan_eq_gauss (k : ZMod q) :
    ramanujan k = gaussSum (1 : DirichletCharacter ℂ q) (ZMod.stdAddChar.mulShift (-k)) := by
  rw [← character_sum]
  unfold ramanujan
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : IsUnit d
  · rw [ite_eq_left hd, MulChar.one_apply hd, one_mul]
  · rw [ite_eq_right hd, (1 : DirichletCharacter ℂ q).map_nonunit hd, zero_mul]

end DirichletWeylBound.BoundaryFourierSums
