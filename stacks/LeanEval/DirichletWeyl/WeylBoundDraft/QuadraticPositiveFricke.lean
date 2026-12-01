module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPositiveChannel
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticFrickeChannel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticPositiveFricke
open Complex MeasureTheory CompactQuotientL2 Set
abbrev Positive := PositiveFrequencyL2.space
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

/-- Positive-frequency quadratic selected channel, transported by the true Fricke inverse. -/
def channel : Positive →ₗᵢ[ℂ] DomainL2 q :=
  (OriginalFricke.isometry (χ⁻¹)).comp
    (QuadraticPositiveChannel.channel (χ⁻¹) (QuadraticPoincareConstant.inverse_quadratic χ hχ))

def restriction : DomainL2 q →L[ℂ] Positive := IsometricChannelProjection.restriction (channel χ hχ)
def projection : DomainL2 q →L[ℂ] DomainL2 q := IsometricChannelProjection.projection (channel χ hχ)

lemma restriction_eq (F : DomainL2 q) : restriction χ hχ F =
    PositiveFrequencyL2.truncate (QuadraticFrickeChannel.channelTransform χ F) := by
  apply ext_inner_right ℂ
  intro g
  rw [restriction,IsometricChannelProjection.inner_restriction]
  change inner ℂ F (OriginalFricke.operator (χ⁻¹)
    (QuadraticPositiveChannel.channel (χ⁻¹) (QuadraticPoincareConstant.inverse_quadratic χ hχ) g)) = _
  rw [←OriginalFricke.inner_adjoint χ]
  rw [←IsometricChannelProjection.inner_restriction,
    QuadraticPositiveChannel.restriction_eq]
  rfl

lemma idempotent (F : DomainL2 q) : projection χ hχ (projection χ hχ F) = projection χ hχ F :=
  IsometricChannelProjection.idempotent _ F
lemma selfadjoint : (projection χ hχ).adjoint = projection χ hχ :=
  IsometricChannelProjection.selfadjoint _

lemma inner_projection (F G : DomainL2 q) :
    inner ℂ (projection χ hχ F) (projection χ hχ G) =
      ∫ t in Ioi (0:ℝ), inner ℂ (QuadraticFrickeChannel.channelTransform χ F t)
        (QuadraticFrickeChannel.channelTransform χ G t) := by
  rw [projection,IsometricChannelProjection.inner_projected]
  change inner ℂ (restriction χ hχ F) (restriction χ hχ G) = _
  rw [restriction_eq,restriction_eq,PositiveFrequencyL2.inner_truncate_pair]

lemma positive_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ t in Ioi (0:ℝ), f t) = (2*Real.pi)⁻¹ •
      ∫ t in Ioi (0:ℝ), f (t/(2*Real.pi)) := by
  have h := integral_comp_mul_left_Ioi' f (0:ℝ)
    (inv_pos.mpr OriginalChannelStandardDensity.two_pi_pos)
  simpa only [mul_zero,zero_mul,div_eq_mul_inv,mul_comm] using h.symm

/-- Exact selected pairing in standard spectral parameter, on the genuine positive halfline. -/
theorem integral_inner (F G : DomainL2 q) :
    inner ℂ (projection χ hχ F) (projection χ hχ G) = (2*Real.pi)⁻¹ •
      ∫ t in Ioi (0:ℝ), inner ℂ (QuadraticFrickeChannel.standardTransform χ F t)
        (QuadraticFrickeChannel.standardTransform χ G t) := by
  rw [inner_projection,positive_rescale]
  rfl

/-- Positive-halfline Plancherel mass with its original exact density. -/
theorem integral_norm_sq (F : DomainL2 q) :
    ‖projection χ hχ F‖^2 = (2*Real.pi)⁻¹ *
      ∫ t in Ioi (0:ℝ), ‖QuadraticFrickeChannel.standardTransform χ F t‖^2 := by
  rw [projection,IsometricChannelProjection.norm_projection]
  change ‖restriction χ hχ F‖^2 = _
  rw [restriction_eq,PositiveFrequencyL2.norm_truncate_sq,positive_rescale]
  rfl

end DirichletWeylBound.QuadraticPositiveFricke
