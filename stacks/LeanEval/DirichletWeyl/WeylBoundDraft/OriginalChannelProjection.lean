module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonquadraticLogarithmicChannel
public import LeanEval.DirichletWeyl.WeylBoundDraft.IsometricChannelProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarFourierResolvent

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalChannelProjection
open MeasureTheory CompactQuotientL2 NonquadraticLogarithmicChannel
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- Actual bounded adjoint of the original logarithmic channel. -/
def restriction : DomainL2 q →L[ℂ] LogarithmicL2Unitary.K :=
  IsometricChannelProjection.restriction (channel χ hχ)

/-- Actual orthogonal projection onto the original nonquadratic channel. -/
def projection : DomainL2 q →L[ℂ] DomainL2 q :=
  IsometricChannelProjection.projection (channel χ hχ)

/-- The genuine channel Fourier coefficient operator on arbitrary original quotient vectors. -/
def channelTransform : DomainL2 q →L[ℂ] ScalarFourierResolvent.H :=
  ScalarFourierResolvent.transform.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (restriction χ hχ)

lemma restriction_channel (f : LogarithmicL2Unitary.K) :
    restriction χ hχ (channel χ hχ f) = f :=
  IsometricChannelProjection.restriction_channel _ f

lemma projection_channel (f : LogarithmicL2Unitary.K) :
    projection χ hχ (channel χ hχ f) = channel χ hχ f :=
  IsometricChannelProjection.projection_channel _ f

lemma projection_apply (F : DomainL2 q) :
    projection χ hχ F = channel χ hχ (restriction χ hχ F) := rfl

lemma idempotent (F : DomainL2 q) :
    projection χ hχ (projection χ hχ F) = projection χ hχ F :=
  IsometricChannelProjection.idempotent _ F

lemma selfadjoint : (projection χ hχ).adjoint = projection χ hχ :=
  IsometricChannelProjection.selfadjoint _

lemma range_eq : (projection χ hχ).range = (channel χ hχ).toLinearMap.range :=
  IsometricChannelProjection.range_eq _

lemma restriction_cusp (F : DomainL2 q)
    (hF : F ∈ CuspidalZeroModeClosed.closedSubmodule χ) : restriction χ hχ F = 0 := by
  apply (IsometricChannelProjection.restriction_eq_zero_iff _ F).mpr
  intro g
  exact Submodule.inner_right_of_mem_orthogonal hF
    (NonquadraticLogarithmicChannel.range_le χ hχ ⟨g, rfl⟩)

lemma projection_cusp (F : DomainL2 q)
    (hF : F ∈ CuspidalZeroModeClosed.closedSubmodule χ) : projection χ hχ F = 0 := by
  rw [projection_apply, restriction_cusp χ hχ F hF, map_zero]

lemma transform_cusp (F : DomainL2 q)
    (hF : F ∈ CuspidalZeroModeClosed.closedSubmodule χ) : channelTransform χ hχ F = 0 := by
  change ScalarFourierResolvent.transform (restriction χ hχ F) = 0
  rw [restriction_cusp χ hχ F hF, map_zero]

lemma inner_transform (F G : DomainL2 q) :
    inner ℂ (channelTransform χ hχ F) (channelTransform χ hχ G) =
      inner ℂ (projection χ hχ F) (projection χ hχ G) := by
  exact (ScalarFourierResolvent.transform.inner_map_map _ _).trans
    (IsometricChannelProjection.inner_projected (channel χ hχ) F G).symm

lemma norm_transform (F : DomainL2 q) :
    ‖channelTransform χ hχ F‖ = ‖projection χ hχ F‖ := by
  change ‖ScalarFourierResolvent.transform (restriction χ hχ F)‖ = _
  rw [ScalarFourierResolvent.transform.norm_map]
  exact (IsometricChannelProjection.norm_projection _ F).symm

lemma inner_projection (F G : DomainL2 q) :
    inner ℂ F (projection χ hχ G) =
      inner ℂ (channelTransform χ hχ F) (channelTransform χ hχ G) := by
  exact (IsometricChannelProjection.inner_projection _ F G).trans
    (ScalarFourierResolvent.transform.inner_map_map _ _).symm

lemma re_inner_projection_nonneg (F : DomainL2 q) :
    0 ≤ (inner ℂ F (projection χ hχ F)).re :=
  IsometricChannelProjection.re_inner_projection_nonneg (𝕜 := ℂ) (channel χ hχ) F

/-- The actual channel's Plancherel pairing as a convergent Lebesgue integral. -/
lemma integral_inner_transform (F G : DomainL2 q) :
    inner ℂ (projection χ hχ F) (projection χ hχ G) =
      ∫ t : ℝ, inner ℂ (channelTransform χ hχ F t) (channelTransform χ hχ G t) := by
  rw [← inner_transform, L2.inner_def]

lemma integrable_inner_transform (F G : DomainL2 q) :
    Integrable (fun t => inner ℂ (channelTransform χ hχ F t) (channelTransform χ hχ G t)) volume :=
  L2.integrable_inner (𝕜 := ℂ) _ _

/-- The projected original norm is precisely the L² mass of its true channel transform. -/
lemma integral_norm_sq_transform (F : DomainL2 q) :
    ‖projection χ hχ F‖^2 = ∫ t : ℝ, ‖channelTransform χ hχ F t‖^2 := by
  calc
    _ = (inner ℂ (projection χ hχ F) (projection χ hχ F)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (∫ t : ℝ, inner ℂ (channelTransform χ hχ F t) (channelTransform χ hχ F t)).re := by
      rw [integral_inner_transform]
    _ = _ := by
      change RCLike.re (∫ t : ℝ, inner ℂ (channelTransform χ hχ F t)
        (channelTransform χ hχ F t)) = _
      rw [← integral_re (integrable_inner_transform χ hχ F F)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm)

end DirichletWeylBound.OriginalChannelProjection
