module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFiniteRationalTransferPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaFiniteSplitPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaFiniteRationalTransfer
open UpperHalfPlane MeasureTheory EffectiveNebentypus TernaryThetaPrincipalDomain
open TernaryThetaFiniteRationalTransfer TernaryThetaRationalSplitGaussian
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- All finite rational translates of the literal original Gauss twist. -/
def source : ℍ→ℂ := transfer χ (OriginalGaussTwist.function χ u lam he)

lemma continuous : Continuous (source χ u lam he) :=
  TernaryThetaFiniteRationalTransfer.continuous χ _ (OriginalGaussTwist.continuous χ u lam he)

lemma integrable_pairing (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (source χ u lam he z)*baseOdd v z) :=
  TernaryThetaFiniteRationalTransferPairing.integrable_pairing χ _
    (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (ActualThetaRamifiedOddPeriods.input_invariant χ u lam he hc) v hv

/-- The literal complete original odd coefficient, with no scalar-transfer or sign premise. -/
lemma coefficient (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (ActualThetaRamifiedOddLift.lift χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*
        ∫z : ℍ,star (source χ u lam he z)*baseOdd v z :=
  TernaryThetaFiniteRationalTransferPairing.coefficient χ _
    (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (ActualThetaRamifiedOddPeriods.input_invariant χ u lam he hc) v hv

end DirichletWeylBound.ActualThetaFiniteRationalTransfer
