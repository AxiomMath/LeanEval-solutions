module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticSelectedL1
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPositiveFrickeConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticPositiveL1
open Complex MeasureTheory Set CompactQuotientL2
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integrable (F G : DomainL2 q) : IntegrableOn (QuadraticSelectedL1.density χ F G) (Ioi (0:ℝ)) :=
  (QuadraticSelectedL1.integrable χ F G).integrableOn

/-- The positive-halfline mixed selected bound has exact constant two pi. -/
lemma integral_norm_le (hχ : χ^2=1) (F G : DomainL2 q) :
    (∫t in Ioi (0:ℝ),‖QuadraticSelectedL1.density χ F G t‖)≤(2*Real.pi)*(‖F‖*‖G‖) := by
  have H := BilinearAbsoluteBounds.integral_norm_inner (μ:=volume.restrict (Ioi (0:ℝ)))
    (QuadraticFrickeChannel.standardTransform χ F) (QuadraticFrickeChannel.standardTransform χ G)
    (QuadraticFrickeChannel.integrable_norm_sq χ F).integrableOn
    (QuadraticFrickeChannel.integrable_norm_sq χ G).integrableOn
  have hb := mul_le_mul
    (Real.sqrt_le_sqrt (QuadraticPositiveFrickeConsumer.halfline_mass_le χ hχ F))
    (Real.sqrt_le_sqrt (QuadraticPositiveFrickeConsumer.halfline_mass_le χ hχ G))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply H.trans (hb.trans_eq ?_)
  rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi),Real.sqrt_mul (by positivity : 0≤2*Real.pi),
    Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_norm,abs_norm]
  calc
    _ = (Real.sqrt (2*Real.pi))^2*(‖F‖*‖G‖) := by ring
    _ = _ := by rw [Real.sq_sqrt (by positivity : 0≤2*Real.pi)]

end DirichletWeylBound.QuadraticPositiveL1
