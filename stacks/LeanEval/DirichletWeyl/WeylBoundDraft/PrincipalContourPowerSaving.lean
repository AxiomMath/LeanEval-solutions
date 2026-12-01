module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourRadius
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
namespace DirichletWeylBound.PrincipalContourPowerSaving
open Real

/-- The genuine upper width is quantitatively smaller than the true large-U scale. -/
lemma ratio_bound {Q U Δ θ : ℝ} (hQ : 1≤Q) (_hθ : 0<θ) (hΔ : 0≤Δ)
    (hwidth : Δ≤Q^(θ/2)) (hU : Q^θ≤U) (N : ℕ) :
    Δ^N/U^N≤Q^(-(θ/2)*(N:ℝ)) := by
  have hQ0 : 0<Q := by linarith
  have hU0 : 0<U := (Real.rpow_pos_of_pos hQ0 _).trans_le hU
  have hden : 0<(Q^θ)^N := pow_pos (Real.rpow_pos_of_pos hQ0 _) _
  calc
    _ ≤ (Q^(θ/2))^N/(Q^θ)^N :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hΔ hwidth _) hden
        (pow_le_pow_left₀ (Real.rpow_nonneg hQ0.le _) hU _)
    _ = Q^((θ/2)*(N:ℝ))/Q^(θ*(N:ℝ)) := by simp only [Real.rpow_mul hQ0.le,Real.rpow_natCast]
    _ = Q^((θ/2)*(N:ℝ)-θ*(N:ℝ)) := (Real.rpow_sub hQ0 _ _).symm
    _ = _ := by congr 1;ring

/-- Natural orders absorb any fixed polynomial loss using only the explicit upper
width and lower-U hypotheses, not a hidden boundedness assumption. -/
theorem exists_orders (θ E : ℝ) (hθ : 0<θ) : ∃N A : ℕ,
    (∀Q U Δ : ℝ,1≤Q → 0≤Δ → Δ≤Q → Δ≤Q^(θ/2) → Q^θ≤U →
      Q^23*(Δ^N/U^N)≤Q^(-E)) ∧
    (∀Q U Δ : ℝ,1≤Q → 0≤Δ → Δ≤Q → Q^θ≤U →
      Δ^13*U^(-(A:ℝ))≤Q^(-E)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((E+23)/(θ/2))
  obtain ⟨A,hA⟩ := exists_nat_gt ((E+13)/θ)
  have hNE : E+23≤(θ/2)*(N:ℝ) := by
    have h := (div_lt_iff₀ (by linarith : 0<θ/2)).mp hN
    linarith
  have hAE : E+13≤θ*(A:ℝ) := by
    have h := (div_lt_iff₀ hθ).mp hA
    linarith
  refine ⟨N,A,?_,?_⟩
  · intro Q U Δ hQ hΔ _ hwidth hU
    have hQ0 : 0<Q := by linarith
    calc
      _ ≤ Q^23*Q^(-(θ/2)*(N:ℝ)) := mul_le_mul_of_nonneg_left (ratio_bound hQ hθ hΔ hwidth hU N) (by positivity)
      _ = Q^((23:ℝ)-(θ/2)*(N:ℝ)) := by rw [←Real.rpow_natCast Q 23,←Real.rpow_add hQ0];congr 1;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  · intro Q U Δ hQ hΔ hΔQ hU
    have hQ0 : 0<Q := by linarith
    have hU0 : 0<U := (Real.rpow_pos_of_pos hQ0 _).trans_le hU
    calc
      _ ≤ Q^13*(Q^θ)^(-(A:ℝ)) := mul_le_mul (pow_le_pow_left₀ hΔ hΔQ _)
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hQ0 _) hU (neg_nonpos.mpr (Nat.cast_nonneg A))) (by positivity) (by positivity)
      _ = Q^((13:ℝ)-θ*(A:ℝ)) := by rw [←Real.rpow_natCast Q 13,←Real.rpow_mul hQ0.le,←Real.rpow_add hQ0];congr 1;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

end DirichletWeylBound.PrincipalContourPowerSaving
