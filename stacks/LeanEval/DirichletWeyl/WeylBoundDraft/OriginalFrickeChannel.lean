module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelStandardDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeCuspidal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFrickeChannel
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

omit [NeZero q] in
include hχ in
lemma inverse_nonquadratic : (χ⁻¹)^2≠1 := by
  intro h
  apply hχ
  have hh := congrArg (fun ψ : DirichletCharacter ℂ q => ψ⁻¹) h
  simpa using hh

/-- The genuine cusp-zero channel, transported by the original geometric Fricke unitary. -/
def channel : LogarithmicL2Unitary.K →ₗᵢ[ℂ] DomainL2 q :=
  (OriginalFricke.isometry (χ⁻¹)).comp
    (NonquadraticLogarithmicChannel.channel (χ⁻¹) (inverse_nonquadratic χ hχ))

def restriction : DomainL2 q →L[ℂ] LogarithmicL2Unitary.K :=
  IsometricChannelProjection.restriction (channel χ hχ)

def projection : DomainL2 q →L[ℂ] DomainL2 q :=
  IsometricChannelProjection.projection (channel χ hχ)

/-- Its actual standard Fourier coefficient is the opposite-character infinity coefficient of Wq F. -/
def standardTransform (F : DomainL2 q) (t : ℝ) : ℂ :=
  OriginalChannelStandardDensity.standardTransform (χ⁻¹) (inverse_nonquadratic χ hχ)
    (OriginalFricke.operator χ F) t

lemma restriction_apply (F : DomainL2 q) : restriction χ hχ F=
    OriginalChannelProjection.restriction (χ⁻¹) (inverse_nonquadratic χ hχ) (OriginalFricke.operator χ F) := by
  apply ext_inner_right ℂ
  intro g
  calc
    _ = inner ℂ F (channel χ hχ g) := IsometricChannelProjection.inner_restriction _ F g
    _ = inner ℂ (OriginalFricke.operator χ F)
        (NonquadraticLogarithmicChannel.channel (χ⁻¹) (inverse_nonquadratic χ hχ) g) :=
      (OriginalFricke.inner_adjoint χ F _).symm
    _ = _ := (IsometricChannelProjection.inner_restriction _ _ g).symm

lemma projection_apply (F : DomainL2 q) : projection χ hχ F=
    OriginalFricke.operator (χ⁻¹) (OriginalChannelProjection.projection (χ⁻¹)
      (inverse_nonquadratic χ hχ) (OriginalFricke.operator χ F)) := by
  change channel χ hχ (restriction χ hχ F)=_
  rw [restriction_apply]
  rfl

lemma idempotent (F : DomainL2 q) : projection χ hχ (projection χ hχ F)=projection χ hχ F :=
  IsometricChannelProjection.idempotent _ F

lemma selfadjoint : (projection χ hχ).adjoint=projection χ hχ :=
  IsometricChannelProjection.selfadjoint _

lemma projection_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    projection χ hχ F=0 := by
  rw [projection_apply,OriginalChannelProjection.projection_cusp _ _ _
    (FrickeCuspidal.preserves χ F hF),map_zero]

lemma integrable_inner (F G : DomainL2 q) :
    Integrable (fun t => inner ℂ (standardTransform χ hχ F t) (standardTransform χ hχ G t)) volume :=
  OriginalChannelStandardDensity.integrable_inner _ _ _ _

/-- Exact cusp-zero channel Plancherel pairing in the original Hilbert space. -/
theorem integral_inner (F G : DomainL2 q) :
    inner ℂ (projection χ hχ F) (projection χ hχ G)=
      (2*Real.pi)⁻¹ • ∫ t : ℝ, inner ℂ (standardTransform χ hχ F t) (standardTransform χ hχ G t) := by
  rw [projection_apply,projection_apply]
  change inner ℂ (OriginalFricke.isometry (χ⁻¹) _) (OriginalFricke.isometry (χ⁻¹) _) = _
  rw [(OriginalFricke.isometry (χ⁻¹)).inner_map_map]
  exact OriginalChannelStandardDensity.integral_inner _ _ _ _

lemma integrable_norm_sq (F : DomainL2 q) :
    Integrable (fun t => ‖standardTransform χ hχ F t‖^2) volume :=
  OriginalChannelStandardDensity.integrable_norm_sq _ _ _

/-- Its norm has the same exact dt/(2pi) density, without assuming an Eisenstein coefficient nonzero. -/
theorem integral_norm_sq (F : DomainL2 q) :
    ‖projection χ hχ F‖^2=(2*Real.pi)⁻¹*(∫ t : ℝ, ‖standardTransform χ hχ F t‖^2) := by
  rw [projection_apply]
  change ‖OriginalFricke.isometry (χ⁻¹) _‖^2=_
  rw [(OriginalFricke.isometry (χ⁻¹)).norm_map]
  exact OriginalChannelStandardDensity.integral_norm_sq _ _ _

variable (lam : ℝ) (hlam : 0<lam)
/-- Literal original resolvent coefficient for the genuine Fricke-transported channel. -/
theorem transform_resolvent_ae (F : DomainL2 q) :
    standardTransform χ hχ (AutomorphicVariationalResolvent.resolvent
      (character χ) (norm_character χ) lam hlam F) =ᵐ[volume]
      fun t => (((lam+(1/4+t^2))⁻¹:ℝ):ℂ)*standardTransform χ hχ F t := by
  unfold standardTransform
  rw [FrickeLaplacian.resolvent_intertwine]
  exact OriginalChannelStandardDensity.transform_resolvent_ae _ _ lam hlam _

include hlam in
lemma integrable_resolvent (F : DomainL2 q) :
    Integrable (fun t => (lam+(1/4+t^2))⁻¹*‖standardTransform χ hχ F t‖^2) volume :=
  OriginalChannelStandardDensity.integrable_resolvent _ _ lam hlam _

/-- Actual positive resolvent pairing of the original cusp-zero channel. -/
theorem integral_resolvent (F : DomainL2 q) :
    inner ℂ F (projection χ hχ (AutomorphicVariationalResolvent.resolvent
      (character χ) (norm_character χ) lam hlam F)) =
      (((2*Real.pi)⁻¹*(∫ t : ℝ, (lam+(1/4+t^2))⁻¹*‖standardTransform χ hχ F t‖^2):ℝ):ℂ) := by
  rw [projection_apply,←OriginalFricke.inner_adjoint,FrickeLaplacian.resolvent_intertwine]
  exact OriginalChannelStandardDensity.integral_resolvent _ _ lam hlam _

end DirichletWeylBound.OriginalFrickeChannel
