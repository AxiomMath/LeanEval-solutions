module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelSpectralMeasure

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalChannelReducing
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus
open NonquadraticLogarithmicChannel OriginalChannelProjection ScalarFourierResolvent
open OriginalChannelSpectralMeasure
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

include χ hχ in
/-- Symmetry of the scalar channel resolvent inherited through the actual original intertwining. -/
lemma scalar_symmetric (f g : H) :
    inner ℂ (resolvent (5/4) (by norm_num) f) g =
      inner ℂ f (resolvent (5/4) (by norm_num) g) := by
  rw [← (channel χ hχ).inner_map_map, ← OriginalLogChannelResolvent.apply,
    AutomorphicLaplacian.base_symmetric, OriginalLogChannelResolvent.apply,
    (channel χ hχ).inner_map_map]

/-- The true bounded adjoint intertwines the original resolvent on every original vector. -/
theorem restriction_resolvent (F : DomainL2 q) :
    restriction χ hχ (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) F) =
      resolvent (5/4) (by norm_num) (restriction χ hχ F) := by
  apply ext_inner_right ℂ
  intro g
  change inner ℂ (IsometricChannelProjection.restriction (channel χ hχ)
    (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) F)) g = _
  rw [IsometricChannelProjection.inner_restriction,
    AutomorphicLaplacian.base_symmetric, OriginalLogChannelResolvent.apply,
    ← IsometricChannelProjection.inner_restriction, scalar_symmetric χ hχ]
  rfl

/-- The genuine channel projection reduces the original quotient resolvent. -/
theorem projection_resolvent (F : DomainL2 q) :
    projection χ hχ (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) F) =
      AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (projection χ hχ F) := by
  rw [projection_apply, restriction_resolvent, projection_apply, OriginalLogChannelResolvent.apply]

/-- Coefficient multiplier for the original resolvent with arbitrary input, without projecting it first. -/
theorem transform_resolvent (F : DomainL2 q) :
    channelTransform χ hχ (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) F) =
      multiplier (5/4) (by norm_num) (channelTransform χ hχ F) := by
  change transform (restriction χ hχ
    (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) F)) = _
  rw [restriction_resolvent, ScalarFourierResolvent.transform_resolvent]
  rfl

/-- Literal a.e. coefficient formula for the actual original resolvent. -/
theorem transform_resolvent_ae (F : DomainL2 q) :
    (channelTransform χ hχ (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) F) : ℝ → ℂ)
      =ᵐ[volume] fun t => (((1 + spectralValue t)⁻¹ : ℝ) : ℂ) * channelTransform χ hχ F t := by
  rw [transform_resolvent]
  simpa only [symbol, shifted_spectralValue] using
    multiplier_ae (5/4) (by norm_num) (channelTransform χ hχ F)

end DirichletWeylBound.OriginalChannelReducing
