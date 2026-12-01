module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.AdmissibleShortJetPowers

lemma denominator_pos (T : ℝ) : 0<4*T^2+1 := by positivity

/-- The two extra spectral powers are paid by the actual normalization. -/
lemma absorb {A B T E : ℝ}(hA : 0≤A)(hB : 0≤B)(hT : 1≤T)(hE : 0≤E)(j : ℕ) :
    (A*T^j*E+B*T^(j+2)*E)/(4*T^2+1)≤(A+B)*T^j*E := by
  apply (div_le_iff₀ (denominator_pos T)).mpr
  rw [pow_add]
  have hp : 0≤T^j*E := mul_nonneg (pow_nonneg (by linarith) _) hE
  have h : A+B*T^2≤(A+B)*(4*T^2+1) := by nlinarith [sq_nonneg T]
  have hm := mul_le_mul_of_nonneg_right h hp
  nlinarith

end DirichletWeylBound.AdmissibleShortJetPowers
