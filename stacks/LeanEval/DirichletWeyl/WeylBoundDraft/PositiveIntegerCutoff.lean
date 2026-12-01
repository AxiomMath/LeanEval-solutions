module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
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
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositiveIntegerCutoff
open Set
open scoped ContDiff

/-- A smooth compact cutoff whose values on positive integers are the exact finite prefix indicator. -/
def scalar (N : ℕ)(x : ℝ) : ℝ := Real.smoothTransition (2*x-1)*Real.smoothTransition ((N:ℝ)+1-x)

lemma smooth (N : ℕ) : ContDiff ℝ ∞ (scalar N) := by
  unfold scalar
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma nonneg (N : ℕ)(x : ℝ) : 0≤scalar N x := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma le_one (N : ℕ)(x : ℝ) : scalar N x≤1 := by
  calc
    _ ≤ 1*1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one
    _ = _ := by norm_num

lemma support (N : ℕ) : Function.support (scalar N)⊆Icc (1/2:ℝ) ((N:ℝ)+1) := by
  intro x hx
  constructor
  · by_contra h
    exact hx (by rw [scalar,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul])
  · by_contra h
    exact hx (by rw [scalar,Real.smoothTransition.zero_of_nonpos (x:=(N:ℝ)+1-x) (by linarith),mul_zero])

lemma compact (N : ℕ) : HasCompactSupport (scalar N) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support N)

lemma sample (N : ℕ)(k : ℕ+) : scalar N k=if k.val≤N then 1 else 0 := by
  have hk : (1:ℝ)≤k := by exact_mod_cast k.property
  unfold scalar
  rw [Real.smoothTransition.one_of_one_le (by linarith),one_mul]
  split_ifs with h
  · have h' : (k:ℝ)≤N := by exact_mod_cast h
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · have h' : N+1≤k.val := by omega
    have h'' : (N:ℝ)+1≤k := by exact_mod_cast h'
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

end DirichletWeylBound.PositiveIntegerCutoff
