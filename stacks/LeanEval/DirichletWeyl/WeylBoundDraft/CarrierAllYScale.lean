module
public import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.CarrierAllYScale

lemma width_one {U : ℝ} (hU : 1≤U) : 1≤1+2*Real.pi*U := by
  have : 0≤2*Real.pi*U := by positivity
  linarith

/-- The actual scalar tail width preserves the small moment exponent. -/
lemma width_growth {U ε : ℝ} (hU : 1≤U) (hε : 0≤ε) (hε1 : ε≤1) :
    (1+2*Real.pi*U)^(1+ε)≤(1+2*Real.pi)^2*U^(1+ε) := by
  have hp := Real.pi_pos
  have hc : 1≤1+2*Real.pi := by linarith
  calc
    _ ≤ ((1+2*Real.pi)*U)^(1+ε) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
    _ = (1+2*Real.pi)^(1+ε)*U^(1+ε) := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hc (by linarith : 1+ε≤2))
      (by positivity)

end DirichletWeylBound.CarrierAllYScale
