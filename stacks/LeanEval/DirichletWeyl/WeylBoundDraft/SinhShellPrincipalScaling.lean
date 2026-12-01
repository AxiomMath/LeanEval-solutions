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
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.ENatToNat

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.SinhShellPrincipalScaling
open Real

/-- The finite scalar width cancels the two genuine square-root denominators
up to the actual sqrt(W)/sqrt(U) comparison. -/
lemma identity (A P z ε : ℝ) {B W U : ℝ}(hB : 0≤B)(hW : 0<W)(hU : 0<U) :
    A/Real.sqrt U/Real.sqrt W*P*z*(B*W)^(1+ε)=
      A*P*z*(Real.sqrt W/Real.sqrt U)*B^(1+ε)*W^ε := by
  rw [Real.mul_rpow hB hW.le,Real.rpow_add hW,Real.rpow_one]
  have hs : (Real.sqrt W)^2=W := Real.sq_sqrt hW.le
  have hWs : Real.sqrt W≠0 := (Real.sqrt_pos.mpr hW).ne'
  have hUs : Real.sqrt U≠0 := (Real.sqrt_pos.mpr hU).ne'
  field_simp
  rw [hs]
  ring

lemma bound {A P z C ε B W U : ℝ}(hA : 0≤A)(hP : 0≤P)(hz : 0≤z)
    (hB : 0≤B)(hW : 0<W)(hU : 0<U)(hratio : Real.sqrt W/Real.sqrt U≤C) :
    A/Real.sqrt U/Real.sqrt W*P*z*(B*W)^(1+ε)≤
      (C*B^(1+ε))*A*P*z*W^ε := by
  rw [identity A P z ε hB hW hU]
  calc
    _ ≤ A*P*z*C*B^(1+ε)*W^ε := by gcongr
    _ = _ := by ring

end DirichletWeylBound.SinhShellPrincipalScaling
