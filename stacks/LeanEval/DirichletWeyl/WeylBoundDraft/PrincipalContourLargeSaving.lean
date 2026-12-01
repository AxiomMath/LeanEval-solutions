module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourPowerSaving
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
namespace DirichletWeylBound.PrincipalContourLargeSaving
open Real

/-- The finite scalar interval and its degree-eight weight have exactly nine powers
of conductor when the genuine selected scale U has a linear upper bound. -/
lemma scalar_growth {Q U H B : ℝ} (hQ : 1≤Q) (hU : 0≤U) (hH : 0≤H) (hB : 0≤B)
    (hUQ : U≤H*Q) : (B*U)*(1+B*U)^8≤(B*H*(1+B*H)^8)*Q^9 := by
  have hY : B*U≤B*H*Q := (mul_le_mul_of_nonneg_left hUQ hB).trans_eq (by ring)
  have hbase : 1+B*U≤(1+B*H)*Q := by nlinarith
  calc
    _ ≤ (B*H*Q)*((1+B*H)*Q)^8 := mul_le_mul hY
      (pow_le_pow_left₀ (by positivity) hbase _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow];ring

/-- Arbitrary scalar saving from the literal raw finite-contour losses on the
large-U branch, uniformly under the genuine upper width. -/
theorem exists_bound (θ E : ℝ) (hθ : 0<θ) : ∃N A : ℕ,
    ∀B H τ : ℝ,0≤B → 0≤H → 0<τ → ∃C : ℝ,0<C ∧
    ∀Q U Δ : ℝ,1≤Q → 0≤Δ → Δ≤Q → Δ≤Q^(θ/2) → Q^θ≤U → U≤H*Q → 2≤τ*U →
      Δ^(14+N)*(B*U)*(1+B*U)^8/(PrincipalContourRadius.radius τ U)^N+
        Δ^13*U^(-(A:ℝ))≤C*Q^(-E) := by
  obtain ⟨N,A,hN,hA⟩ := PrincipalContourPowerSaving.exists_orders θ E hθ
  refine ⟨N,A,?_⟩
  intro B H τ hB hH hτ
  let D := B*H*(1+B*H)^8
  let κ := τ/2
  have hκ : 0<κ := by dsimp [κ];positivity
  have hD : 0≤D := by dsimp [D];positivity
  refine ⟨D/κ^N+1,by positivity,?_⟩
  intro Q U Δ hQ hΔ hΔQ hwidth hU hUQ hlarge
  have hQ0 : 0<Q := by linarith
  have hU0 : 0<U := (Real.rpow_pos_of_pos hQ0 _).trans_le hU
  have hr : PrincipalContourRadius.radius τ U=κ*U := (PrincipalContourRadius.of_large hlarge).trans (by dsimp [κ];ring)
  have hy := scalar_growth hQ hU0.le hH hB hUQ
  have hbig : Δ^(14+N)*(B*U)*(1+B*U)^8/(PrincipalContourRadius.radius τ U)^N≤(D/κ^N)*Q^(-E) := by
    calc
      _ = (Δ^14*((B*U)*(1+B*U)^8))*(Δ^N/U^N)/κ^N := by rw [hr,pow_add,mul_pow];ring
      _ ≤ (Q^14*(D*Q^9))*(Δ^N/U^N)/κ^N := by gcongr
      _ = (D/κ^N)*(Q^23*(Δ^N/U^N)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hN Q U Δ hQ hΔ hΔQ hwidth hU) (by positivity)
  exact (add_le_add hbig (hA Q U Δ hQ hΔ hΔQ hU)).trans_eq (by ring)

end DirichletWeylBound.PrincipalContourLargeSaving
