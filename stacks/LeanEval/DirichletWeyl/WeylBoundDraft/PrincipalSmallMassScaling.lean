module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.ReduceModChar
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
namespace DirichletWeylBound.PrincipalSmallMassScaling

/-- The actual lower-strip order A+10 compensates both degree-eight growth and
strip length, including the original T/X normalization. -/
lemma identity {T X : ℝ} (hT : 0<T) (hX : 0<X) (A : ℕ) :
    (T/X)*(T^2/X)^((8:ℝ)+1-((A+10:ℕ):ℝ))=(T^2/X)^(-(A:ℝ))/T := by
  have hU : 0<T^2/X := by positivity
  have he : (8:ℝ)+1-((A+10:ℕ):ℝ)=-(A:ℝ)-1 := by push_cast;ring
  rw [he,Real.rpow_sub hU,Real.rpow_one]
  field_simp

end DirichletWeylBound.PrincipalSmallMassScaling
