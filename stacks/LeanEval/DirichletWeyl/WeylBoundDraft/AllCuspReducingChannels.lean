module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspChannelResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNegativeResidual
public import LeanEval.DirichletWeyl.WeylBoundDraft.IsometricChannelIntertwining

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspReducingChannels
open Classical Complex AllCuspLogPackets AllCuspChannelResolvent
open AllCuspPositiveL2Projection AllCuspPositiveL2Isometry EffectiveNebentypus
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

include hχ in
lemma multiplier_symmetric (F G : AllCuspPositiveL2Data.H χ) :
    inner ℂ (multiplier χ F) G=inner ℂ F (multiplier χ G) :=
  IsometricChannelIntertwining.symmetric (isometry χ hχ)
    (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)) (multiplier χ)
    (AutomorphicLaplacian.base_symmetric _ _) (positive_intertwining χ hχ) F G

lemma restriction_intertwining (F : CompactQuotientL2.DomainL2 q) :
    restriction χ hχ (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) F)=
      multiplier χ (restriction χ hχ F) :=
  IsometricChannelIntertwining.restriction_intertwining (isometry χ hχ)
    (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)) (multiplier χ)
    (AutomorphicLaplacian.base_symmetric _ _) (positive_intertwining χ hχ) F

lemma projection_commute (F : CompactQuotientL2.DomainL2 q) :
    projection χ hχ (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) F)=
      AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (projection χ hχ F) :=
  IsometricChannelIntertwining.projection_commute (isometry χ hχ)
    (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)) (multiplier χ)
    (AutomorphicLaplacian.base_symmetric _ _) (positive_intertwining χ hχ) F

lemma scattering_commute (F : AllCuspPositiveL2Data.H χ) :
    AllCuspScatteringContraction.operator χ hχ (multiplier χ F)=
      multiplier χ (AllCuspScatteringContraction.operator χ hχ F) := by
  change restriction χ hχ (AllCuspNegativeChannel.isometry χ hχ (multiplier χ F))=_
  rw [←negative_intertwining,restriction_intertwining]
  rfl

/-- The actual bounded remaining negative channel in original quotient L2. -/
def residual : AllCuspPositiveL2Data.H χ→L[ℂ] CompactQuotientL2.DomainL2 q :=
  (AllCuspNegativeChannel.isometry χ hχ).toContinuousLinearMap-
    (projection χ hχ).comp (AllCuspNegativeChannel.isometry χ hχ).toContinuousLinearMap

lemma residual_apply (F : AllCuspPositiveL2Data.H χ) : residual χ hχ F=
    AllCuspNegativeChannel.isometry χ hχ F-projection χ hχ (AllCuspNegativeChannel.isometry χ hχ F) := rfl

lemma residual_intertwining (F : AllCuspPositiveL2Data.H χ) :
    AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (residual χ hχ F)=
      residual χ hχ (multiplier χ F) := by
  rw [residual_apply,residual_apply,map_sub,←projection_commute,negative_intertwining]

lemma residual_mem_positive_orthogonal (F : AllCuspPositiveL2Data.H χ) :
    residual χ hχ F∈(range χ hχ)ᗮ := sub_projection_mem_orthogonal χ hχ _

lemma residual_norm_sq (F : AllCuspPositiveL2Data.H χ) :
    ‖residual χ hχ F‖^2=‖F‖^2-‖AllCuspScatteringContraction.operator χ hχ F‖^2 :=
  AllCuspScatteringContraction.defect_norm_sq χ hχ F

end DirichletWeylBound.AllCuspReducingChannels
