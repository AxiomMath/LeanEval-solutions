module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistTileDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualClassicalThetaLift
open Matrix UpperHalfPlane MeasureTheory CompactQuotientL2 EffectiveNebentypus
open TernaryThetaDiscriminant TernaryThetaCuspPairing TernaryThetaPrincipalDomain
open TernaryThetaDomainPairing TernaryThetaCosetTranslation TernaryThetaFourierInversion
open TernaryThetaCosetPoisson TernaryThetaCosetPhase
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The genuine vector-valued theta lift of the actual classical Maass twist at target level q². -/
def lift (r : Residues (q*q)) (τ : ℍ) : ℂ :=
  TernaryThetaLift.lift (q*q) (OriginalGaussTwist.function χ u lam he) r τ

lemma all_cusp_decay (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    AllCuspDecay (OriginalGaussTwist.function χ u lam he) := by
  intro σ
  obtain ⟨C,hC,h⟩ := ClassicalTwistTileDecay.norm_exp_decay χ u lam he hc σ
  exact ⟨C,hC.le,_,ClassicalTwistTileDecay.decay_rate_pos σ,_,h⟩

lemma absolute_convergence (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (r : Residues (q*q)) (τ : ℍ) :
    Integrable (fun z => ‖star (OriginalGaussTwist.function χ u lam he z)*
      TernaryThetaCosetKernel.normalized (q*q) r z τ‖) (volume.restrict (domain (q*q))) :=
  (integrable_pairing (q*q) _ (OriginalGaussTwist.continuous χ u lam he) r
    (all_cusp_decay χ u lam he hc) τ).norm

lemma continuous (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (r : Residues (q*q)) :
    Continuous (lift χ u lam he r) :=
  TernaryThetaLift.continuous_lift (q*q) _ (OriginalGaussTwist.continuous χ u lam he) r
    (all_cusp_decay χ u lam he hc)

lemma translation (r : Residues (q*q)) (τ : ℍ) :
    lift χ u lam he r (translate τ)=tPhase (q*q) r*lift χ u lam he r τ :=
  TernaryThetaLift.lift_translate (q*q) _ r τ

lemma inversion (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (r : Residues (q*q)) (τ : ℍ) :
    lift χ u lam he r (inverted τ)=normalizedSFactor (q*q) τ*
      ∑s : Residues (q*q),sPhase (q*q) r s*lift χ u lam he s τ :=
  TernaryThetaLift.lift_S (q*q) _ (OriginalGaussTwist.continuous χ u lam he)
    (all_cusp_decay χ u lam he hc) r τ

lemma domain_independent (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (r : Residues (q*q)) (τ : ℍ) {D : Set ℍ}
    (hD : IsFundamentalDomain (group (q*q)) D volume) :
    lift χ u lam he r τ=(coveringDegree (q*q):ℂ)⁻¹*
      ∫z in D,star (OriginalGaussTwist.function χ u lam he z)*
        TernaryThetaCosetKernel.normalized (q*q) r z τ := by
  unfold lift TernaryThetaLift.lift
  rw [TernaryThetaLift.integral_domain_independent (q*q) _
    (ClassicalTwistCuspidal.level χ u lam he hc) r τ hD]
  rfl

lemma absolute_convergence_domain (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (r : Residues (q*q)) (τ : ℍ) {D : Set ℍ}
    (hD : IsFundamentalDomain (group (q*q)) D volume) :
    Integrable (fun z => ‖star (OriginalGaussTwist.function χ u lam he z)*
      TernaryThetaCosetKernel.normalized (q*q) r z τ‖) (volume.restrict D) :=
  (TernaryThetaLift.integrable_domain (q*q) _ (OriginalGaussTwist.continuous χ u lam he)
    (ClassicalTwistCuspidal.level χ u lam he hc) (all_cusp_decay χ u lam he hc) r τ hD).norm

end DirichletWeylBound.ActualClassicalThetaLift
