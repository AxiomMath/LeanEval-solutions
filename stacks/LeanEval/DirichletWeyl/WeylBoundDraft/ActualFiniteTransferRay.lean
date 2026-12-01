module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTransferRayPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenFiniteRationalTransfer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualFiniteTransferRay
open UpperHalfPlane Complex MeasureTheory Set OriginalSplitCoordinates
open TernaryThetaRamifiedSplitPeriod (rayPeriod ray_re ray_im)
open TernaryThetaRationalSplitGaussian (baseOdd)
open EvenFiniteRationalTransfer (baseEven)
open EffectiveNebentypus AutomorphicLaplacian TernaryThetaPrincipalDomain

lemma even_ray (v s : ℝ) {y : ℝ} (hy : 0<y) :
    baseEven v (ray s y)=(TernaryThetaRamifiedEvenSplitPeriod.weight v s:ℂ) := by
  rw [baseEven,ray_re s hy,ray_im s hy,mul_div_cancel_right₀ s hy.ne']
  rfl

lemma odd_ray (v s : ℝ) {y : ℝ} (hy : 0<y) :
    baseOdd v (ray s y)=(TernaryThetaRamifiedSplitPeriod.weight v s:ℂ) := by
  rw [baseOdd,ray_re s hy,ray_im s hy,mul_div_cancel_right₀ s hy.ne']
  have h : 2*(s*y)/y=2*s := by field_simp
  rw [h]
  rfl

lemma measurable_even (v : ℝ) : Measurable (baseEven v) := by
  unfold baseEven
  fun_prop

lemma measurable_odd (v : ℝ) : Measurable (baseOdd v) := by
  unfold baseOdd
  fun_prop

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The COMPLETE original even coefficient is the exact Gaussian transform of the SAME
finite transferred source used by the odd coefficient. All original split classes remain. -/
lemma even (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    Integrable (fun s : ℝ=>(TernaryThetaRamifiedEvenSplitPeriod.weight v s:ℂ)*
      star (rayPeriod (ActualThetaFiniteRationalTransfer.source χ u lam he) s)) ∧
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (TernaryThetaRamifiedEvenLift.actual χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*∫s : ℝ,
        (TernaryThetaRamifiedEvenSplitPeriod.weight v s:ℂ)*
          star (rayPeriod (ActualThetaFiniteRationalTransfer.source χ u lam he) s) := by
  have H := FiniteTransferRayPairing.pairing _ (baseEven v)
    (fun s : ℝ=>(TernaryThetaRamifiedEvenSplitPeriod.weight v s:ℂ))
    (ActualThetaFiniteRationalTransfer.continuous χ u lam he).measurable (measurable_even v)
    (fun s y hy=>even_ray v s hy) (EvenFiniteRationalTransfer.actual_integrable χ u lam he hc v hv)
  exact ⟨H.1,(EvenFiniteRationalTransfer.actual_coefficient χ u lam he hc v hv).trans
    (congrArg (fun z : ℂ=>(coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*z) H.2)⟩

/-- The COMPLETE odd coefficient has the true signed 2s Gaussian weight and v^(3/2) scale. -/
lemma odd (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    Integrable (fun s : ℝ=>(TernaryThetaRamifiedSplitPeriod.weight v s:ℂ)*
      star (rayPeriod (ActualThetaFiniteRationalTransfer.source χ u lam he) s)) ∧
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1
      (ActualThetaRamifiedOddLift.lift χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*∫s : ℝ,
        (TernaryThetaRamifiedSplitPeriod.weight v s:ℂ)*
          star (rayPeriod (ActualThetaFiniteRationalTransfer.source χ u lam he) s) := by
  have H := FiniteTransferRayPairing.pairing _ (baseOdd v)
    (fun s : ℝ=>(TernaryThetaRamifiedSplitPeriod.weight v s:ℂ))
    (ActualThetaFiniteRationalTransfer.continuous χ u lam he).measurable (measurable_odd v)
    (fun s y hy=>odd_ray v s hy) (ActualThetaFiniteRationalTransfer.integrable_pairing χ u lam he hc v hv)
  exact ⟨H.1,(ActualThetaFiniteRationalTransfer.coefficient χ u lam he hc v hv).trans
    (congrArg (fun z : ℂ=>(coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*z) H.2)⟩

end DirichletWeylBound.ActualFiniteTransferRay
