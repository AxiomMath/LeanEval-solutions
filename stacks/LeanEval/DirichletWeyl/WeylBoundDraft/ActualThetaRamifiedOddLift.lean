module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualClassicalThetaLift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaRamifiedOddLift
open UpperHalfPlane Complex MeasureTheory EffectiveNebentypus
open TernaryThetaPrincipalDomain TernaryThetaRamifiedOddPairing
open TernaryThetaCosetTranslation (translate)
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Literal lift using the ORIGINAL Maass Gauss twist and ORIGINAL ramifiedχ finite test. -/
def lift (τ : ℍ) : ℂ :=
  TernaryThetaRamifiedOddLift.lift χ (OriginalGaussTwist.function χ u lam he) τ

lemma absolute_convergence (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (τ : ℍ) :
    Integrable (fun z=>‖star (OriginalGaussTwist.function χ u lam he z)*
      TernaryThetaRamifiedOddFinite.normalized χ z τ‖) (volume.restrict (domain (q*q))) :=
  (TernaryThetaRamifiedOddDomainPairing.integrable_pairing χ _
    (OriginalGaussTwist.continuous χ u lam he) (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) τ).norm

lemma continuous (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) : Continuous (lift χ u lam he) :=
  TernaryThetaRamifiedOddLift.continuous_lift χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)

lemma translation (τ : ℍ) : lift χ u lam he (translate τ)=lift χ u lam he τ :=
  TernaryThetaRamifiedOddLift.lift_translate χ _ τ

lemma domain_independent (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (τ : ℍ)
    {D : Set ℍ} (hD : IsFundamentalDomain (group (q*q)) D volume) :
    lift χ u lam he τ=(coveringDegree (q*q):ℂ)⁻¹*
      ∫z in D,star (OriginalGaussTwist.function χ u lam he z)*TernaryThetaRamifiedOddFinite.normalized χ z τ := by
  unfold lift TernaryThetaRamifiedOddLift.lift
  rw [TernaryThetaRamifiedOddLift.integral_domain_independent χ _
    (ClassicalTwistCuspidal.level χ u lam he hc) τ hD]
  rfl

lemma absolute_convergence_domain (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (τ : ℍ)
    {D : Set ℍ} (hD : IsFundamentalDomain (group (q*q)) D volume) :
    Integrable (fun z=>‖star (OriginalGaussTwist.function χ u lam he z)*
      TernaryThetaRamifiedOddFinite.normalized χ z τ‖) (volume.restrict D) :=
  (TernaryThetaRamifiedOddLift.integrable_domain χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ClassicalTwistCuspidal.level χ u lam he hc) (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) τ hD).norm

end DirichletWeylBound.ActualThetaRamifiedOddLift
