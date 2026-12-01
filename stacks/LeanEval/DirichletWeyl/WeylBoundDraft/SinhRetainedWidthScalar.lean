module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.SinhRetainedWidthScalar
open Real

lemma absorb_constant {C D T Q E : ℝ}(hD : 0≤D)(hT : 1≤T)(hQ : 1≤Q)(hE : 0≤E) :
    C*T*Q^E+D≤(C+D)*T*Q^E := by
  have hp : 1≤T*Q^E := one_le_mul_of_one_le_of_one_le hT (Real.one_le_rpow hQ hE)
  have hd : D≤D*(T*Q^E) := le_mul_of_one_le_right hD hp
  nlinarith only [hd]

lemma width {T δ : ℝ}(hT : 1≤T)(hδ : 0≤δ)(hδ2 : δ≤1/2) :
    1≤T^δ ∧ (T^δ)^2≤T := by
  have hT0 : 0<T := lt_of_lt_of_le zero_lt_one hT
  refine ⟨Real.one_le_rpow hT hδ,?_⟩
  calc
    _ = T^(δ*2) := by rw [Real.rpow_mul hT0.le,Real.rpow_two]
    _ ≤ T^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith only [hδ2])
    _ = T := Real.rpow_one T

end DirichletWeylBound.SinhRetainedWidthScalar
