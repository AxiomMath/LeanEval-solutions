module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFourierIntegral

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaEuclidean
open UpperHalfPlane TernaryThetaPolar TernaryThetaPartialDerivatives MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

def vector (w : Fin 3→ℝ) : Space := WithLp.toLp 2 w

/-- Frequency vector corresponding to the actual polar form B(w,t)=2w0t0+w1t2+w2t1. -/
def frequency (t : Fin 3→ℝ) : Space := vector ![2*t 0,t 2,t 1]

lemma inner_frequency (w t : Fin 3→ℝ) : ⟪vector w,frequency t⟫=polar w t := by
  simp [vector,frequency,PiLp.inner_apply,Fin.sum_univ_succ,RCLike.inner_apply,polar]
  ring

/-- The same actual Gaussian, now using canonical Euclidean Lebesgue measure. -/
def gaussian (z τ : ℍ) : 𝓢(Space,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)) (TernaryThetaSchwartz.gaussian z τ)

lemma gaussian_vector (z τ : ℍ) (w : Fin 3→ℝ) : gaussian z τ (vector w)=scalarTerm z τ.re τ.im w :=
  TernaryThetaSchwartz.gaussian_apply z τ w

/-- The computed polar Fourier integral is literally Mathlib's canonical Euclidean Fourier transform. -/
lemma fourier_frequency (z τ : ℍ) (t : Fin 3→ℝ) :
    𝓕 (gaussian z τ : Space→ℂ) (frequency t)=TernaryThetaFourierIntegral.transform z τ t := by
  rw [Real.fourier_eq']
  rw [←(PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).measurableEmbedding]
  change (∫w : Fin 3→ℝ,Complex.exp (((-2*Real.pi*⟪vector w,frequency t⟫:ℝ):ℂ)*Complex.I) •
    gaussian z τ (vector w))=_
  simp_rw [inner_frequency,gaussian_vector,smul_eq_mul]
  rfl

end DirichletWeylBound.TernaryThetaEuclidean
