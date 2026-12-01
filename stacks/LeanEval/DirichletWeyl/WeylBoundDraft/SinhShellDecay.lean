module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.SinhShellDecay

lemma velocity_power (N : ℕ){V w : ℝ}(hV : 0≤V)(hw : 1/2≤w) :
    (1+V)^N≤2^N*(1+|V*w|)^N := by
  have h : 1+V≤2*(1+|V*w|) := by
    rw [abs_of_nonneg (mul_nonneg hV (by linarith))]
    nlinarith only [mul_le_mul_of_nonneg_left hw hV]
  simpa only [mul_pow] using pow_le_pow_left₀ (by linarith : 0≤1+V) h N

/-- Extra scaled-packet decay absorbs every derivative of the true packet coordinate. -/
lemma absorb (M N : ℕ){A V w : ℝ}(hA : 0≤A)(hV : 0≤V)(hw : 1/2≤w) :
    A*(1+V)^N/(1+|V*w|)^(M+N)≤2^N*A/(1+|V*w|)^M := by
  have hZ : 0<1+|V*w| := by positivity
  calc
    _ ≤ A*(2^N*(1+|V*w|)^N)/(1+|V*w|)^(M+N) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (velocity_power N hV hw) hA) (by positivity)
    _ = _ := by rw [pow_add];field_simp

end DirichletWeylBound.SinhShellDecay
