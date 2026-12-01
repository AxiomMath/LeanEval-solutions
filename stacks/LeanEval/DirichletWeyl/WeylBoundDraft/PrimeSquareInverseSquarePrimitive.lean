module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareBoundaryMiddle
public import Mathlib.Algebra.Field.ZMod

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PrimeSquareInverseSquarePrimitive

open Complex PrimeSquare

variable {p : ℕ} [Fact p.Prime]

/-- At an odd prime square, inverse-squaring preserves the primitive principal-unit character. -/
theorem isPrimitive (hp2 : p ≠ 2) (χ : DirichletCharacter ℂ (p^2))
    (hχ : χ.IsPrimitive) : ((χ⁻¹)^2).IsPrimitive := by
  by_contra h
  have hκ := principalAddChar_eq_one_of_not_primitive ((χ⁻¹)^2) h
  apply principalAddChar_ne_one_of_isPrimitive (Fact.out : p.Prime) χ hχ
  have hsq (x : ZMod p) : (principalAddChar χ x)^2=1 := by
    have hx := DFunLike.congr_fun hκ x
    change ((χ⁻¹)^2) (principalUnit p x) = 1 at hx
    rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0), MulChar.inv_apply_eq_inv',
      inv_pow, inv_eq_one] at hx
    exact hx
  have htwo : (2 : ZMod p) ≠ 0 := by
    have hu : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr ((Fact.out : p.Prime).odd_of_ne_two hp2))
    exact hu.ne_zero
  ext y
  change principalAddChar χ y = 1
  have hy : y/2+y/2=y := by field_simp; ring
  rw [← hy, (principalAddChar χ).map_add_eq_mul]
  simpa only [pow_two] using hsq (y/2)

/-- The actual chi^(-2) boundary middle stratum vanishes at every odd prime-square conductor. -/
theorem middle_zero (hp2 : p ≠ 2) (χ : DirichletCharacter ℂ (p^2)) (hχ : χ.IsPrimitive)
    (K : ZMod (p^2) → ZMod (p^2) → ℂ)
    (hU : ∀ (c d b : ZMod (p^2)), K c (c*b+d)=K c d)
    (hD : ∀ (u : (ZMod (p^2))ˣ) (c d : ZMod (p^2)),
      K ((((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)))*c) ((u : ZMod (p^2))*d)=
        K c d*((χ⁻¹)^2) (u : ZMod (p^2)))
    (x : ZMod p) (hx : x ≠ 0) : K (principalIncrement p x) 1 = 0 := by
  by_contra hK
  exact principalAddChar_ne_one_of_isPrimitive (Fact.out : p.Prime) ((χ⁻¹)^2)
    (isPrimitive hp2 χ hχ) (PrimeSquareBoundaryMiddle.principal_trivial K ((χ⁻¹)^2) hU hD x hx hK)

end DirichletWeylBound.PrimeSquareInverseSquarePrimitive
