module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineWeil
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfComponentLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineOddLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenLift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineLiftWeil
open UpperHalfPlane MeasureTheory TernaryThetaAffineCoordinates TernaryThetaAffineIndex
open TernaryThetaDomainPairing TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularCosetArithmetic TernaryThetaFourierInversion
open TernaryThetaHalfComponentLift TernaryThetaHalfComponentIntegrability
variable {q : ℕ} [NeZero q]

lemma odd_pairing_component (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z τ : ℍ) :
    TernaryThetaAffineOddPairing.pairing χ F z τ=
      star (F z)*oddKernel (width (q*q)) (period (q*q)) (residueIndex (q*q)) z τ := by
  rw [TernaryThetaAffineOddPairing.pairing,TernaryThetaAffineComponents.odd_normalized]
  rfl

lemma even_pairing_component (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z τ : ℍ) :
    TernaryThetaAffineEvenLift.pairing χ F z τ=
      star (F z)*evenKernel (width (q*q)) (period (q*q)) (residueIndex (q*q)) z τ := by
  rw [TernaryThetaAffineEvenLift.pairing,TernaryThetaAffineComponents.even_normalized]
  rfl

/-- Exact original domain and covering degree; identifying one component needs no exchange of sums. -/
lemma odd_component (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (τ : ℍ) :
    TernaryThetaAffineOddLift.lift χ F τ=
      odd (q*q) (width (q*q)) (period (q*q)) F (residueIndex (q*q)) τ := by
  unfold TernaryThetaAffineOddLift.lift TernaryThetaAffineOddDomainPairing.integral odd
  simp_rw [odd_pairing_component]

lemma even_component (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (τ : ℍ) :
    TernaryThetaAffineEvenLift.lift χ F τ=
      even (q*q) (width (q*q)) (period (q*q)) F (residueIndex (q*q)) τ := by
  unfold TernaryThetaAffineEvenLift.lift TernaryThetaAffineEvenLift.integral even
  simp_rw [even_pairing_component]

/-- The S law genuinely integrates the complete refined vector on the SAME original domain. -/
lemma odd_S (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) (τ : ℍ) :
    TernaryThetaAffineOddLift.lift χ F (inverted τ)=
      TernaryThetaRectangularVectorPoisson.normalizedSFactor (width (q*q)) (period (q*q)) τ*
        ∑s : Residues (width (q*q)) (period (q*q)),
          ZMod.stdAddChar (representative (width (q*q)) (period (q*q)) s 0:ZMod (width (q*q)))*
          odd (q*q) (width (q*q)) (period (q*q)) F s τ := by
  rw [odd_component,TernaryThetaHalfComponentLift.odd_S (q*q) (width (q*q)) (period (q*q)) F hF hd]
  simp_rw [TernaryThetaAffineWeil.index_phase]

lemma even_S (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) (τ : ℍ) :
    TernaryThetaAffineEvenLift.lift χ F (inverted τ)=
      TernaryThetaRectangularEvenPoisson.normalizedSFactor (width (q*q)) (period (q*q)) τ*
        ∑s : Residues (width (q*q)) (period (q*q)),
          ZMod.stdAddChar (representative (width (q*q)) (period (q*q)) s 0:ZMod (width (q*q)))*
          even (q*q) (width (q*q)) (period (q*q)) F s τ := by
  rw [even_component,TernaryThetaHalfComponentLift.even_S (q*q) (width (q*q)) (period (q*q)) F hF hd]
  simp_rw [TernaryThetaAffineWeil.index_phase]

end DirichletWeylBound.TernaryThetaAffineLiftWeil
