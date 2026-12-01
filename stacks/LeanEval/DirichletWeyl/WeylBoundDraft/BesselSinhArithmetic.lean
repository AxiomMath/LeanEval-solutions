module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real
namespace DirichletWeylBound.BesselSinhArithmetic

lemma exp_cancel (t : ℝ) :
    Real.exp (-Real.pi*|2*t|/2)*Real.exp (Real.pi*|t|)=1 := by
  rw [←Real.exp_add,abs_mul]
  norm_num
  ring_nf

lemma halfPower_le (t : ℝ) : (1+|2*t|)^(1/2 : ℝ)≤2*(1+|t|) := by
  calc
    _ ≤ (1+|2*t|)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (2*t)]) (by norm_num)
    _ ≤ _ := by rw [Real.rpow_one,abs_mul]; norm_num; linarith [abs_nonneg t]

end DirichletWeylBound.BesselSinhArithmetic
