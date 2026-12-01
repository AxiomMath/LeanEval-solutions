module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPositiveFricke

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.QuadraticPositiveFrickeConsumer
open Complex MeasureTheory CompactQuotientL2 Set
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

/-- The actual selected positive-frequency projection is a contraction. -/
theorem norm_projection_le (F : DomainL2 q) : ‖QuadraticPositiveFricke.projection χ hχ F‖ ≤ ‖F‖ := by
  rw [QuadraticPositiveFricke.projection,IsometricChannelProjection.norm_projection]
  have h := (QuadraticPositiveFricke.channel χ hχ).norm_toContinuousLinearMap_le
  have ha : ‖(QuadraticPositiveFricke.channel χ hχ).toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact h
  exact (ContinuousLinearMap.le_opNorm _ F).trans ((mul_le_mul_of_nonneg_right ha (norm_nonneg F)).trans_eq (one_mul _))

include hχ in
/-- Sharp positive-halfline quadratic Bessel constant in standard parameter. -/
theorem halfline_mass_le (F : DomainL2 q) :
    (∫ t in Ioi (0:ℝ), ‖QuadraticFrickeChannel.standardTransform χ F t‖^2) ≤
      2*Real.pi*‖F‖^2 := by
  have hn := pow_le_pow_left₀ (norm_nonneg (QuadraticPositiveFricke.projection χ hχ F))
    (norm_projection_le χ hχ F) 2
  rw [QuadraticPositiveFricke.integral_norm_sq] at hn
  have hh := mul_le_mul_of_nonneg_left hn OriginalChannelStandardDensity.two_pi_pos.le
  simpa only [←mul_assoc,mul_inv_cancel₀ OriginalChannelStandardDensity.two_pi_pos.ne',one_mul] using hh

/-- In particular the original level-one quadratic channel is covered. -/
example (F : DomainL2 1) :
    (∫ t in Ioi (0:ℝ), ‖QuadraticFrickeChannel.standardTransform (1 : DirichletCharacter ℂ 1) F t‖^2) ≤
      2*Real.pi*‖F‖^2 := halfline_mass_le 1 (by simp) F

end DirichletWeylBound.QuadraticPositiveFrickeConsumer
