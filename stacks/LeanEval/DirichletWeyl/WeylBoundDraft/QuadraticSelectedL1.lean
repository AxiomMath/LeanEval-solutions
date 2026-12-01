module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticFrickeChannel
public import LeanEval.DirichletWeyl.WeylBoundDraft.BilinearAbsoluteBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticSelectedL1
open Complex MeasureTheory CompactQuotientL2
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Actual quadratic mixed selected density, with the original ordered pair retained. -/
def density (F G : DomainL2 q) (t : ℝ) : ℂ :=
  inner ℂ (QuadraticFrickeChannel.standardTransform χ G t)
    (QuadraticFrickeChannel.standardTransform χ F t)

/-- The true quadratic adjoint has the exact sqrt-two bound before standard-coordinate rescaling. -/
lemma channel_norm (hχ : χ^2=1) (F : DomainL2 q) :
    ‖QuadraticFrickeChannel.channelTransform χ F‖≤Real.sqrt 2*‖F‖ := by
  have H := QuadraticChannelAdjoint.norm_restriction_apply_le (χ⁻¹)
    (QuadraticPoincareConstant.inverse_quadratic χ hχ) (OriginalFricke.operator χ F)
  have hn : ‖OriginalFricke.operator χ F‖=‖F‖ := (OriginalFricke.isometry χ).norm_map F
  rw [hn] at H
  simpa only [QuadraticFrickeChannel.channelTransform,ContinuousLinearMap.comp_apply,
    QuadraticChannelAdjoint.norm_channelTransform] using H

/-- Mixed L1 integrability follows from the actual bounded quadratic L2 transforms. -/
lemma integrable (F G : DomainL2 q) : Integrable (density χ F G) := by
  exact (L2.integrable_inner (𝕜:=ℂ) (QuadraticFrickeChannel.channelTransform χ G)
    (QuadraticFrickeChannel.channelTransform χ F)).comp_div
      (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos).ne'

/-- The full-line L1 bound has constant four pi, without a full-line isometry assertion. -/
lemma integral_norm_le (hχ : χ^2=1) (F G : DomainL2 q) :
    (∫t : ℝ,‖density χ F G t‖)≤(4*Real.pi)*(‖F‖*‖G‖) := by
  have H := BilinearAbsoluteBounds.integral_norm_inner
    (QuadraticFrickeChannel.standardTransform χ F) (QuadraticFrickeChannel.standardTransform χ G)
    (QuadraticFrickeChannel.integrable_norm_sq χ F) (QuadraticFrickeChannel.integrable_norm_sq χ G)
  have hb := mul_le_mul
    (Real.sqrt_le_sqrt (QuadraticFrickeChannel.integral_norm_sq_le χ hχ F))
    (Real.sqrt_le_sqrt (QuadraticFrickeChannel.integral_norm_sq_le χ hχ G))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply H.trans (hb.trans_eq ?_)
  rw [Real.sqrt_mul (by positivity : 0≤4*Real.pi),Real.sqrt_mul (by positivity : 0≤4*Real.pi),
    Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_norm,abs_norm]
  calc
    _ = (Real.sqrt (4*Real.pi))^2*(‖F‖*‖G‖) := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity : 0≤4*Real.pi)]

end DirichletWeylBound.QuadraticSelectedL1
