module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.WideBesselScalar

lemma height_pow_exp_gaussian_le {T : ℝ} (hT : 0<T) (n : ℕ) (u : ℝ) :
    (1+|u|)^n*Real.exp (48*|u|-(u/T)^2) ≤
      Real.exp (((48+(n:ℝ))*T)^2)*Real.exp (-(1/(2*T^2))*u^2) := by
  have hh : (1+|u|)^n≤Real.exp ((n:ℝ)*|u|) := by
    rw [Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp |u|]
  calc
    _ ≤ Real.exp ((n:ℝ)*|u|)*Real.exp (48*|u|-(u/T)^2) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hs := sq_nonneg (|u|/T-(48+(n:ℝ))*T)
      have he1 : (|u|/T)^2=(u/T)^2 := by rw [div_pow,div_pow,sq_abs]
      have he2 : (|u|/T)*((48+(n:ℝ))*T)=(48+(n:ℝ))*|u| := by field_simp
      have he3 : (1/(2*T^2))*u^2=(u/T)^2/2 := by ring
      rw [neg_mul,he3]
      nlinarith [sq_nonneg ((48+(n:ℝ))*T)]

/-- Exact effect of the original square-root normalization on a 3/2 Bessel power. -/
lemma normalization_power {p c : ℝ} (hp : 0<p) (hc : 0<c) :
    (1/Real.sqrt p)*(4*Real.pi*Real.sqrt p/c)^(3/2:ℝ) =
      (4*Real.pi)^(3/2:ℝ)*p^(1/4:ℝ)/c^(3/2:ℝ) := by
  rw [Real.div_rpow (by positivity) hc.le,Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    ← Real.rpow_mul hp.le,show (1/2:ℝ)*(3/2)=3/4 by norm_num]
  calc
    _ = (4*Real.pi)^(3/2:ℝ)*(p^(3/4:ℝ)/p^(1/2:ℝ))/c^(3/2:ℝ) := by ring
    _ = _ := by rw [← Real.rpow_sub hp];norm_num

end DirichletWeylBound.WideBesselScalar
