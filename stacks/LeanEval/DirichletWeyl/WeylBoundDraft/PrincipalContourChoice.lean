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
namespace DirichletWeylBound.PrincipalContourChoice

/-- Fixed small loss used in the real contour and the two logarithmic family counts. -/
def loss (ε : ℝ) : ℝ := min (1/4) (ε/23)
def left (ε : ℝ) : ℝ := 1/2-loss ε

lemma loss_pos {ε : ℝ} (hε : 0<ε) : 0<loss ε := lt_min (by norm_num) (by positivity)
lemma loss_lt_half (ε : ℝ) : loss ε<1/2 := (min_le_left _ _).trans_lt (by norm_num)
lemma budget (ε : ℝ) : 23*loss ε≤ε := by
  have h := min_le_right (1/4:ℝ) (ε/23)
  dsimp [loss]
  linarith
lemma left_bounds {ε : ℝ} (hε : 0<ε) : 0<left ε ∧ left ε<1/2 := by
  have hp := loss_pos hε
  have hu := loss_lt_half ε
  constructor <;> dsimp [left] <;> linarith

end DirichletWeylBound.PrincipalContourChoice
