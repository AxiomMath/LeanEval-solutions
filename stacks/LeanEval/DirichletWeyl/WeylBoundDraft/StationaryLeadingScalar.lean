module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real
namespace DirichletWeylBound.StationaryLeadingScalar

/-- Norm of the exact leading prefactor, before inserting the physical height. -/
lemma norm_prefactor {H : ℝ} (hH : 0<H) (T C : ℝ) :
    ‖(1/(2*I*(Real.pi : ℂ)))*((C^2*T^2/H : ℝ) : ℂ)‖=(1/(2*Real.pi))*(C^2*T^2/H) := by
  rw [norm_mul,norm_div,norm_one,norm_mul,norm_mul,Complex.norm_ofNat,norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  ring

/-- Exact leading-amplitude size in physical and oscillation parameters. -/
lemma amplitude_size {H C : ℝ} (hH : 0<H) (hC : 0<C) (T : ℝ) :
    C^2*T^2/H=H*T^2*(H/C)^(-2 : ℝ) := by
  rw [Real.rpow_neg (div_pos hH hC).le]
  norm_num only [Real.rpow_ofNat]
  field_simp

end DirichletWeylBound.StationaryLeadingScalar
