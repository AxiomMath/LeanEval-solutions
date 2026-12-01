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
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.SinhPrincipalSupportSaving
open Real

/-- The true support lower bound absorbs any fixed conductor power by choosing
an integer decay order; the original radius Q^eta is unchanged. -/
theorem exists_order (η E D : ℝ)(hη : 0<η)(hD : 0<D) : ∃A : ℕ,∃C : ℝ,0<C ∧
    ∀Q H : ℝ,1≤Q → 0<H → Q^η≤D*H → Q^20/H^A≤C*Q^(-E) := by
  obtain ⟨A,hA⟩ := exists_nat_gt ((E+20)/η)
  have hAE : E+20≤η*(A:ℝ) := by
    have h := (div_lt_iff₀ hη).mp hA
    linarith only [h]
  refine ⟨A,D^A,by positivity,?_⟩
  intro Q H hQ hH hlo
  have hQ0 : 0<Q := lt_of_lt_of_le zero_lt_one hQ
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hQ0.le η) hlo A
  rw [mul_pow] at hpow
  have hrec : 1/H^A≤D^A/(Q^η)^A := by
    apply (div_le_div_iff₀ (pow_pos hH A) (pow_pos (Real.rpow_pos_of_pos hQ0 η) A)).mpr
    simpa only [one_mul] using hpow
  calc
    _ = Q^20*(1/H^A) := by ring
    _ ≤ Q^20*(D^A/(Q^η)^A) := mul_le_mul_of_nonneg_left hrec (by positivity)
    _ = D^A*Q^((20:ℝ)-η*(A:ℝ)) := by
      rw [Real.rpow_sub hQ0]
      simp only [Real.rpow_mul hQ0.le,Real.rpow_natCast,Real.rpow_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ (by linarith only [hAE])) (by positivity)

end DirichletWeylBound.SinhPrincipalSupportSaving
