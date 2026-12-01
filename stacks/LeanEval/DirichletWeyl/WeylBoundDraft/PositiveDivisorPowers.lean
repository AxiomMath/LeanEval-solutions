module
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveDivisorPowers
open Complex

lemma theta_weight (s : ℂ) {Q Y t : ℝ} (hQ : 0<Q) (hY : 0<Y) (ht : 0<t) :
    (t:ℂ)^(s-1)*(((t/Q/Y:ℝ):ℂ)^(-(1/2:ℂ)))=
      ((Q*Y:ℝ):ℂ)^(1/2:ℂ)*(t:ℂ)^((s-1/2)-1) := by
  rw [show t/Q/Y=t/(Q*Y) by ring,Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg ht.le (mul_pos hQ hY).le,
    Complex.cpow_neg ((Q*Y:ℝ):ℂ),div_inv_eq_mul]
  calc
    _=((Q*Y:ℝ):ℂ)^(1/2:ℂ)*((t:ℂ)^(s-1)*(t:ℂ)^(-(1/2:ℂ))) := by ring
    _=_ := by
      rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      congr 2
      ring

lemma square_cpow {C : ℝ} (hC : 0≤C) (ν : ℂ) :
    ((C^2:ℝ):ℂ)^ν=(C:ℂ)^(2*ν) := by
  have h := Complex.cpow_mul_ofReal_nonneg hC 2 ν
  simpa only [Real.rpow_two,Complex.ofReal_ofNat] using h.symm

/-- Exact positive-real normalization of each nonzero divisor Mellin factor. -/
lemma divisor_factor (s : ℂ) {Q Y C N : ℝ} (hQ : 0<Q) (hY : 0<Y)
    (hC : 0<C) (hN : 0<N) :
    ((Q*Y:ℝ):ℂ)^(1/2:ℂ)*((N*Q/C^2:ℝ):ℂ)^(s-1/2)=
      (Q:ℂ)^s*(Real.sqrt Y:ℂ)*(N:ℂ)^(s-1/2)*(C:ℂ)^(1-2*s) := by
  have hYpow : (Y:ℂ)^(1/2:ℂ)=(Real.sqrt Y:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hY.le]
    norm_num
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hQ.le hY.le,
    Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (mul_pos hN hQ).le (sq_nonneg C),
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hN.le hQ.le,square_cpow hC.le]
  have hQpow : (Q:ℂ)^(1/2:ℂ)*(Q:ℂ)^(s-1/2)=(Q:ℂ)^s := by
    rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hQ.ne')]
    congr 1
    ring
  have hCpow : ((C:ℂ)^(2*(s-1/2)))⁻¹=(C:ℂ)^(1-2*s) := by
    rw [←Complex.cpow_neg]
    congr 1
    ring
  calc
    _=((Q:ℂ)^(1/2:ℂ)*(Q:ℂ)^(s-1/2))*(Y:ℂ)^(1/2:ℂ)*
      (N:ℂ)^(s-1/2)*((C:ℂ)^(2*(s-1/2)))⁻¹ := by ring
    _=_ := by rw [hQpow,hYpow,hCpow]

end DirichletWeylBound.PositiveDivisorPowers
