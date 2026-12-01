module
public import Mathlib.Analysis.Complex.Basic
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

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.SinhRetainedNormAssembly

lemma bound (F O P : ℂ){B D : ℝ}(hb : ‖F-(O+P)‖≤B)(hd : ‖P‖≤D) :
    ‖F‖≤B+D+‖O‖ := by
  calc
    _ = ‖(F-(O+P))+(O+P)‖ := by rw [sub_add_cancel]
    _ ≤ ‖F-(O+P)‖+‖O+P‖ := norm_add_le _ _
    _ ≤ B+(‖O‖+D) := add_le_add hb ((norm_add_le _ _).trans (add_le_add (le_refl _) hd))
    _ = _ := by ring

end DirichletWeylBound.SinhRetainedNormAssembly
