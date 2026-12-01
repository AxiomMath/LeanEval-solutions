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
import Mathlib.Tactic.ENatToNat

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.PrincipalContourRadius

/-- A genuine packet-dependent radius, retaining the bounded-scale branch. -/
def radius (τ U : ℝ) : ℝ := max 1 (τ*U/2)

lemma one_le (τ U : ℝ) : 1≤radius τ U := le_max_left _ _

lemma nonneg (τ U : ℝ) : 0≤radius τ U := (by norm_num : (0:ℝ)≤1).trans (one_le τ U)

lemma of_large {τ U : ℝ} (h : 2≤τ*U) : radius τ U=τ*U/2 := max_eq_right (by linarith)

lemma of_small {τ U : ℝ} (h : τ*U≤2) : radius τ U=1 := max_eq_left (by linarith)

lemma separated {τ U : ℝ} (h : 2≤τ*U) : 2*radius τ U≤τ*U := by
  rw [of_large h]
  linarith

/-- Bounded true U forces bounded conductor powers, uniformly in the cutoff indices. -/
lemma bounded_conductor {Q H θ : ℝ} (hQ : 1≤Q) (hθ : 0<θ) (hQH : Q^θ≤H) (a : ℝ) :
    Q^a≤H^(max 0 a/θ) := by
  have hQ0 : 0<Q := by linarith
  have hH : 1≤H := (Real.one_le_rpow hQ hθ.le).trans hQH
  by_cases ha : 0≤a
  · rw [max_eq_right ha]
    calc
      _ = (Q^θ)^(a/θ) := by rw [←Real.rpow_mul hQ0.le];congr 1;field_simp
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hQ0.le _) hQH (div_nonneg ha hθ.le)
  · rw [max_eq_left (le_of_not_ge ha),zero_div,Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos hQ (le_of_not_ge ha)

end DirichletWeylBound.PrincipalContourRadius
