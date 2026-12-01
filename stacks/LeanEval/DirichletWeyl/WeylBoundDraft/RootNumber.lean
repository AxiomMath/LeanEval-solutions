module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Norm of primitive Dirichlet root numbers

Fourier inversion on `ZMod q` proves the Gauss-sum norm for every nonzero
modulus. No finite-field restriction is used.
-/

open Complex ZMod

namespace DirichletWeylBound

variable {q : ℕ} [NeZero q]

theorem gaussSum_mul_star_eq_modulus (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    gaussSum χ stdAddChar * star (gaussSum χ stdAddChar) = (q : ℂ) := by
  have hχinv : χ⁻¹.IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  have hstar : star (gaussSum χ stdAddChar) =
      χ (-1) * gaussSum χ⁻¹ stdAddChar := by
    rw [star_gaussSum_eq, AddChar.inv_mulShift, ← Units.coe_neg_one,
      gaussSum_mulShift_eq]
    simp
  have hfourier : dft (χ : ZMod q → ℂ) =
      fun j ↦ χ⁻¹ (-j) * gaussSum χ stdAddChar := by
    funext j
    exact hχ.fourierTransform_eq_inv_mul_gaussSum j
  calc
    gaussSum χ stdAddChar * star (gaussSum χ stdAddChar) =
        (χ (-1) * gaussSum χ⁻¹ stdAddChar) * gaussSum χ stdAddChar := by
      rw [hstar]
      ring
    _ = dft (dft (χ : ZMod q → ℂ)) (-1) := by
      rw [hfourier, dft_mul_const, dft_comp_neg]
      simp [hχinv.fourierTransform_eq_inv_mul_gaussSum]
    _ = (q : ℂ) := by
      rw [dft_dft]
      simp

theorem norm_gaussSum_sq (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ ^ 2 = (q : ℝ) := by
  have h := congrArg norm (gaussSum_mul_star_eq_modulus χ hχ)
  simpa only [norm_mul, norm_star, Complex.norm_natCast, pow_two] using h

theorem norm_gaussSum_eq_sqrt (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ = Real.sqrt q := by
  rw [← norm_gaussSum_sq χ hχ, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Primitive Dirichlet root numbers have norm one, including composite moduli. -/
theorem norm_rootNumber (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖χ.rootNumber‖ = 1 := by
  rw [DirichletCharacter.rootNumber, norm_div, norm_div,
    norm_gaussSum_eq_sqrt χ hχ, norm_pow, Complex.norm_I, one_pow, div_one,
    Complex.norm_natCast_cpow_of_pos (NeZero.pos q)]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  exact div_self (ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos q)))

end DirichletWeylBound
