module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineOddLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualClassicalThetaLift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaAffineOddLift
open UpperHalfPlane Complex MeasureTheory EffectiveNebentypus
open TernaryThetaPrincipalDomain TernaryThetaAffineOddPairing
open TernaryThetaCosetTranslation (translate)
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Literal lift using the ORIGINAL Maass Gauss twist and ORIGINAL ramifiedχ finite test. -/
def lift (τ : ℍ) : ℂ :=
  TernaryThetaAffineOddLift.lift χ (OriginalGaussTwist.function χ u lam he) τ

lemma absolute_convergence (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (τ : ℍ) :
    Integrable (fun z=>‖star (OriginalGaussTwist.function χ u lam he z)*
      TernaryThetaAffineOddFinite.normalized χ z τ‖) (volume.restrict (domain (q*q))) :=
  (TernaryThetaAffineOddDomainPairing.integrable_pairing χ _
    (OriginalGaussTwist.continuous χ u lam he) (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) τ).norm

lemma continuous (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) : Continuous (lift χ u lam he) :=
  TernaryThetaAffineOddLift.continuous_lift χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)

lemma translation (τ : ℍ) : lift χ u lam he (translate τ)=lift χ u lam he τ :=
  TernaryThetaAffineOddLift.lift_translate χ _ τ

lemma domain_independent (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (τ : ℍ)
    {D : Set ℍ} (hD : IsFundamentalDomain (group (q*q)) D volume) :
    lift χ u lam he τ=(coveringDegree (q*q):ℂ)⁻¹*
      ∫z in D,star (OriginalGaussTwist.function χ u lam he z)*TernaryThetaAffineOddFinite.normalized χ z τ := by
  unfold lift TernaryThetaAffineOddLift.lift
  rw [TernaryThetaAffineOddLift.integral_domain_independent χ _
    (ClassicalTwistCuspidal.level χ u lam he hc) τ hD]
  rfl

lemma absolute_convergence_domain (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (τ : ℍ)
    {D : Set ℍ} (hD : IsFundamentalDomain (group (q*q)) D volume) :
    Integrable (fun z=>‖star (OriginalGaussTwist.function χ u lam he z)*
      TernaryThetaAffineOddFinite.normalized χ z τ‖) (volume.restrict D) :=
  (TernaryThetaAffineOddLift.integrable_domain χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ClassicalTwistCuspidal.level χ u lam he hc) (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) τ hD).norm

end DirichletWeylBound.ActualThetaAffineOddLift
