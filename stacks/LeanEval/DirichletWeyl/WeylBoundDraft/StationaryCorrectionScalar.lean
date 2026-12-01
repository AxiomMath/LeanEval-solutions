module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real
namespace DirichletWeylBound.StationaryCorrectionScalar

/-- Exact universal constant of the Jth actual stationary correction. -/
def constant (J : ℕ) : ℂ := ((2^(-3/2 : ℝ) : ℝ) : ℂ)/(2*I*Real.pi)*
  (I/(8*Real.pi))^J/(J.factorial : ℂ)

lemma real_factor (J : ℕ) {H X : ℝ} (hH : 0<H) (hX : 0<X) (T : ℝ) :
    H^2*(T^2/(H*Real.sqrt X))*(2*X)^(-3/2 : ℝ)/(X^J)=
      2^(-3/2 : ℝ)*(H*T^2*X^(-2-(J : ℝ))) := by
  rw [Real.mul_rpow (by norm_num) hX.le]
  have he : X^(-3/2 : ℝ)/X^J=Real.sqrt X*X^(-2-(J : ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_sub hX,Real.sqrt_eq_rpow,← Real.rpow_add hX]
    congr 1
    ring
  calc
    _ = 2^(-3/2 : ℝ)*(H^2*(T^2/(H*Real.sqrt X))*(X^(-3/2 : ℝ)/X^J)) := by ring
    _ = _ := by rw [he];field_simp [hH.ne',(Real.sqrt_pos.mpr hX).ne']

lemma factor (J : ℕ) {H X : ℝ} (hH : 0<H) (hX : 0<X) (T s : ℝ) :
    ((H^2 : ℝ) : ℂ)*
      ((1/(2*I*Real.pi))*((T^2/(H*Real.sqrt X) : ℝ) : ℂ)*Complex.exp (I*((s*Real.pi/4 : ℝ) : ℂ)))*
      ((((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4))*
      ((I/(8*Real.pi*(X : ℂ)))^J/(J.factorial : ℂ))=
      constant J*((H*T^2*X^(-2-(J : ℝ)) : ℝ) : ℂ) := by
  have hc : Complex.exp (I*((s*Real.pi/4 : ℝ) : ℂ))*Complex.exp (-I*s*Real.pi/4)=1 := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
    exact Complex.exp_zero
  have hp : (I/(8*Real.pi*(X : ℂ)))^J=(I/(8*Real.pi))^J/(X : ℂ)^J := by
    rw [← div_pow]
    congr 1
    ring
  rw [hp]
  calc
    _ = (1/(2*I*Real.pi))*(I/(8*Real.pi))^J/(J.factorial : ℂ)*
        (((H^2*(T^2/(H*Real.sqrt X))*(2*X)^(-3/2 : ℝ)/(X^J) : ℝ) : ℂ))*
        (Complex.exp (I*((s*Real.pi/4 : ℝ) : ℂ))*Complex.exp (-I*s*Real.pi/4)) := by push_cast;ring
    _ = _ := by rw [hc,real_factor J hH hX];unfold constant;push_cast;ring

lemma rescale (J : ℕ) {H C z : ℝ} (hH : 0<H) (hC : 0<C) (hz : 0<z) (T : ℝ) :
    H*T^2*(H/(C*z))^(-2-(J : ℝ))=(H*T^2*(H/C)^(-2-(J : ℝ)))*z^(2+J) := by
  rw [show H/(C*z)=(H/C)/z by ring,Real.div_rpow (div_pos hH hC).le hz.le]
  have he : z^(-2-(J : ℝ))=(z^(2+J))⁻¹ := by
    rw [show (-2-(J : ℝ))= -((2+J : ℕ) : ℝ) by push_cast;ring,Real.rpow_neg hz.le,Real.rpow_natCast]
  rw [he,div_inv_eq_mul]
  ring

end DirichletWeylBound.StationaryCorrectionScalar
