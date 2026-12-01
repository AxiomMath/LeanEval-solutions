module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineEvenTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineOddTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualFiniteTransferRay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualAffineCoefficients
open UpperHalfPlane Complex MeasureTheory
open TernaryThetaRamifiedSplitPeriod (rayPeriod)
open TernaryThetaRationalSplitGaussian (baseOdd)
open EvenFiniteRationalTransfer (baseEven)
open EffectiveNebentypus AutomorphicLaplacian TernaryThetaPrincipalDomain

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Literal affine even coefficient, including all actual selected principal orbits and covering degree. -/
lemma even (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    Integrable (fun s : ℝ=>(TernaryThetaRamifiedEvenSplitPeriod.weight v s:ℂ)*
      star (rayPeriod (ActualAffineFiniteTransfer.source χ u lam he) s)) ∧
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (TernaryThetaAffineEvenLift.actual χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*∫s : ℝ,
        (TernaryThetaRamifiedEvenSplitPeriod.weight v s:ℂ)*
          star (rayPeriod (ActualAffineFiniteTransfer.source χ u lam he) s) := by
  have H := FiniteTransferRayPairing.pairing _ (baseEven v)
    (fun s : ℝ=>(TernaryThetaRamifiedEvenSplitPeriod.weight v s:ℂ))
    (ActualAffineFiniteTransfer.continuous χ u lam he).measurable (ActualFiniteTransferRay.measurable_even v)
    (fun s y hy=>ActualFiniteTransferRay.even_ray v s hy) (AffineEvenTransfer.actual_integrable χ u lam he hc v hv)
  exact ⟨H.1,(AffineEvenTransfer.actual_coefficient χ u lam he hc v hv).trans
    (congrArg (fun z : ℂ=>(coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*z) H.2)⟩

/-- Literal affine odd coefficient has the true signed 2s Gaussian weight and v^(3/2) scale. -/
lemma odd (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    Integrable (fun s : ℝ=>(TernaryThetaRamifiedSplitPeriod.weight v s:ℂ)*
      star (rayPeriod (ActualAffineFiniteTransfer.source χ u lam he) s)) ∧
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (ActualThetaAffineOddLift.lift χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*∫s : ℝ,
        (TernaryThetaRamifiedSplitPeriod.weight v s:ℂ)*
          star (rayPeriod (ActualAffineFiniteTransfer.source χ u lam he) s) := by
  have H := FiniteTransferRayPairing.pairing _ (baseOdd v)
    (fun s : ℝ=>(TernaryThetaRamifiedSplitPeriod.weight v s:ℂ))
    (ActualAffineFiniteTransfer.continuous χ u lam he).measurable (ActualFiniteTransferRay.measurable_odd v)
    (fun s y hy=>ActualFiniteTransferRay.odd_ray v s hy) (AffineOddTransfer.actual_integrable χ u lam he hc v hv)
  exact ⟨H.1,(AffineOddTransfer.actual_coefficient χ u lam he hc v hv).trans
    (congrArg (fun z : ℂ=>(coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*z) H.2)⟩

/-- The full affine even coefficient uses the original source and an independently positive finite count. -/
lemma even_original (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (TernaryThetaAffineEvenLift.actual χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*(AffineFiniteRationalTransfer.count q:ℂ)*∫s : ℝ,
        (TernaryThetaRamifiedEvenSplitPeriod.weight v s:ℂ)*star (rayPeriod (OriginalGaussTwist.function χ u lam he) s) := by
  rw [(even χ u lam he hc v hv).2]
  have hp (s : ℝ) : (TernaryThetaRamifiedEvenSplitPeriod.weight v s:ℂ)*
      star (rayPeriod (ActualAffineFiniteTransfer.source χ u lam he) s)=
      (AffineFiniteRationalTransfer.count q:ℂ)*
        ((TernaryThetaRamifiedEvenSplitPeriod.weight v s:ℂ)*star (rayPeriod (OriginalGaussTwist.function χ u lam he) s)) := by
    rw [ActualAffineFiniteTransfer.ray_period χ u lam he hc]
    simp only [star_mul,star_natCast]
    ring
  simp_rw [hp]
  rw [integral_const_mul]
  ring

/-- The full affine odd coefficient uses the original source and an independently positive finite count. -/
lemma odd_original (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (ActualThetaAffineOddLift.lift χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*(AffineFiniteRationalTransfer.count q:ℂ)*∫s : ℝ,
        (TernaryThetaRamifiedSplitPeriod.weight v s:ℂ)*star (rayPeriod (OriginalGaussTwist.function χ u lam he) s) := by
  rw [(odd χ u lam he hc v hv).2]
  have hp (s : ℝ) : (TernaryThetaRamifiedSplitPeriod.weight v s:ℂ)*
      star (rayPeriod (ActualAffineFiniteTransfer.source χ u lam he) s)=
      (AffineFiniteRationalTransfer.count q:ℂ)*
        ((TernaryThetaRamifiedSplitPeriod.weight v s:ℂ)*star (rayPeriod (OriginalGaussTwist.function χ u lam he) s)) := by
    rw [ActualAffineFiniteTransfer.ray_period χ u lam he hc]
    simp only [star_mul,star_natCast]
    ring
  simp_rw [hp]
  rw [integral_const_mul]
  ring

end DirichletWeylBound.ActualAffineCoefficients
