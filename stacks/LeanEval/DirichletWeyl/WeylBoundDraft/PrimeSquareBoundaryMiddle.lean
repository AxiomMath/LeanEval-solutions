module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeSquareSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteBoundaryDiagonal

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PrimeSquareBoundaryMiddle

open Complex PrimeSquare

variable {p : ℕ} [Fact p.Prime]

/-- A nonzero middle-stratum value forces the nebentypus to be trivial on
all actual principal units. This is the conductor obstruction for prime-square inducing pairs. -/
theorem principal_trivial (K : ZMod (p^2) → ZMod (p^2) → ℂ)
    (κ : DirichletCharacter ℂ (p^2))
    (hU : ∀ (c d b : ZMod (p^2)), K c (c*b+d)=K c d)
    (hD : ∀ (u : (ZMod (p^2))ˣ) (c d : ZMod (p^2)),
      K ((((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)))*c) ((u : ZMod (p^2))*d)=K c d*κ (u : ZMod (p^2)))
    (x : ZMod p) (hx : x ≠ 0) (hK : K (principalIncrement p x) 1 ≠ 0) :
    principalAddChar κ = 1 := by
  ext y
  change κ (principalUnit p y) = 1
  have he : principalIncrement p x * liftDigit (y/x) = principalIncrement p y := by
    rw [mul_comm, mul_increment, reduction_liftDigit, div_mul_cancel₀ y hx]
  have hu : K (principalIncrement p x) (1+principalIncrement p y) =
      K (principalIncrement p x) 1 := by
    have h := hU (principalIncrement p x) 1 (liftDigit (y/x))
    simpa only [he, add_comm] using h
  have hc : (((principalUnit p y)⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)) *
      principalIncrement p x = principalIncrement p x := by
    change (1-principalIncrement p y)*principalIncrement p x = _
    rw [sub_mul, one_mul, principalIncrement_mul, sub_zero]
  have hd := hD (principalUnit p y) (principalIncrement p x) 1
  rw [hc, mul_one, principalUnit_val, hu] at hd
  apply mul_left_cancel₀ hK
  simpa only [mul_one, principalUnit_val] using hd.symm

/-- Nonzero middle support forces the original conductor to divide p, rather than p squared. -/
theorem conductor_dvd (K : ZMod (p^2) → ZMod (p^2) → ℂ)
    (κ : DirichletCharacter ℂ (p^2))
    (hU : ∀ (c d b : ZMod (p^2)), K c (c*b+d)=K c d)
    (hD : ∀ (u : (ZMod (p^2))ˣ) (c d : ZMod (p^2)),
      K ((((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)))*c) ((u : ZMod (p^2))*d)=K c d*κ (u : ZMod (p^2)))
    (x : ZMod p) (hx : x ≠ 0) (hK : K (principalIncrement p x) 1 ≠ 0) :
    κ.conductor ∣ p := by
  have hf := factorsThrough_of_principalAddChar_eq_one κ (principal_trivial K κ hU hD x hx hK)
  exact κ.conductor_dvd_of_mem_conductorSet ((DirichletCharacter.mem_conductorSet_iff κ).mpr hf)

end DirichletWeylBound.PrimeSquareBoundaryMiddle
