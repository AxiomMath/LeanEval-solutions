module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.AxisTwistCharacters
open Complex

/-- The scalar character of the pure-axis row for the original character. -/
noncomputable def character {q : ℕ} (χ : DirichletCharacter ℂ q) := χ⁻¹^2

/-- The actual quotient twist is the original character itself. -/
theorem quotient {q : ℕ} (χ : DirichletCharacter ℂ q) : χ⁻¹*(character χ)⁻¹=χ := by
  simp only [character,inv_pow,inv_inv]
  simp only [pow_two,←mul_assoc,inv_mul_cancel,one_mul]

/-- The inverse-square axis has even parity, including modulus one. -/
theorem parity {q : ℕ} (χ : DirichletCharacter ℂ q) : (character χ)⁻¹ (-1)=1 := by
  simp only [character,inv_pow,inv_inv]
  rw [MulChar.pow_apply' _ (by decide : (2:ℕ)≠0),←map_pow,neg_one_sq,map_one]

end DirichletWeylBound.AxisTwistCharacters
