module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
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
import Mathlib.Tactic.ENatToNat

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.SinhShellPhaseScale

/-- The true scalar phase scale divides x by r², independently of arithmetic T²/X. -/
lemma phase_scale {X r x p H : ℝ}(hr : r≠0)(hx : x=X*r^3*p)(hH : H=X*r) : x/r^2=H*p := by
  rw [hx,hH]
  field_simp

lemma character_scale {r x U : ℝ}(hU : U≠0)(hx : x=U*r^2) : x/U=r^2 := by
  rw [hx]
  field_simp

end DirichletWeylBound.SinhShellPhaseScale
