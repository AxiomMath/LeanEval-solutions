module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddEuclidean
open UpperHalfPlane MeasureTheory TernaryThetaEuclidean TernaryThetaOddFinite
open scoped SchwartzMap FourierTransform RealInnerProductSpace

/-- The actual polar odd Fourier integral is Mathlib's canonical Euclidean Fourier transform. -/
lemma fourier_frequency (z τ : ℍ) (t : Fin 3 → ℝ) :
    𝓕 (euclideanTest z τ : Space → ℂ) (frequency t)=TernaryThetaOddFourier.transform z τ t := by
  rw [Real.fourier_eq']
  rw [←(PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3→ℝ)).measurableEmbedding]
  change (∫w : Fin 3→ℝ,Complex.exp (((-2*Real.pi*⟪vector w,frequency t⟫:ℝ):ℂ)*Complex.I) •
    euclideanTest z τ (vector w))=_
  simp_rw [inner_frequency,euclideanTest_vector,smul_eq_mul]
  rfl

lemma fourier_inverted (z τ : ℍ) (t : Fin 3 → ℝ) :
    𝓕 (euclideanTest z τ : Space → ℂ) (frequency t)=
      (TernaryThetaFourierInversion.factor τ/star (τ:ℂ))*
        TernaryThetaOddSchwartz.test z (TernaryThetaFourierInversion.inverted τ) t := by
  rw [fourier_frequency,TernaryThetaOddFourier.transform_inverted]

end DirichletWeylBound.TernaryThetaOddEuclidean
