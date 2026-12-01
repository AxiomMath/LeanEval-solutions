module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalMomentComparison
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedAFETrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedShortAFETrace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalTraceMoment
open Complex MeasureTheory NaturalMomentComparison
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma low_integrable (T : ℝ) (hT : 0<T) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    Integrable (fun t : ℝ => (SpectralTest.lowTest T (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t) := by
  simpa only [RCLike.re_to_complex,InfiniteWeightedAFESpectral.sixth,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using
    (InfiniteWeightedAFESpectral.integrable_sixth T hT χ hprimitive hχ).re

lemma short_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    Integrable (fun t : ℝ => (AdmissibleShortTest.test T Δ (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t) := by
  simpa only [RCLike.re_to_complex,InfiniteWeightedShortAFESpectral.sixth,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using
    (InfiniteWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprimitive hχ).re

lemma low_integral_re (T : ℝ) (hT : 0<T) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    (∫ t : ℝ,InfiniteWeightedAFESpectral.sixth T χ t).re=
      moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re) := by
  simpa only [RCLike.re_to_complex,moment,InfiniteWeightedAFESpectral.sixth,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using
    (integral_re (InfiniteWeightedAFESpectral.integrable_sixth T hT χ hprimitive hχ)).symm

lemma short_integral_re (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    (∫ t : ℝ,InfiniteWeightedShortAFESpectral.sixth T Δ χ t).re=
      moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re) := by
  simpa only [RCLike.re_to_complex,moment,InfiniteWeightedShortAFESpectral.sixth,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using
    (integral_re (InfiniteWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprimitive hχ)).symm

/-- Literal real part of the genuine full LOW trace; the signed residual is retained. -/
theorem low_identity (T : ℝ) (hT : 0<T) (B : OriginalCubicSpectralBasis.Basis χ)
    (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    (∑'p,InfiniteWeightedAFEConvergence.geometry T χ p).re=
      (∑'k,InfiniteWeightedAFESpectral.cuspMoment T χ B k).re+
      (2*Real.pi)⁻¹*moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)+
      (∑'p,InfiniteWeightedAFEConvergence.residual T hT χ hχ p).re := by
  have h:=congrArg Complex.re (InfiniteWeightedAFETrace.identity T hT χ B hprimitive hχ)
  simpa only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,low_integral_re χ T hT hprimitive hχ] using h

/-- Literal real part of the genuine full NEWshort trace; the signed residual is retained. -/
theorem short_identity (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : OriginalCubicSpectralBasis.Basis χ)
    (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1) :
    (∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p).re=
      (∑'k,InfiniteWeightedShortAFESpectral.cuspMoment T Δ χ B k).re+
      (2*Real.pi)⁻¹*moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)+
      (∑'p,InfiniteWeightedShortAFEConvergence.residual T Δ hΔ hT χ hχ p).re := by
  have h:=congrArg Complex.re (InfiniteWeightedShortAFETrace.identity T Δ hΔ hT χ B hprimitive hχ)
  simpa only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,short_integral_re χ T Δ hΔ hT hprimitive hχ] using h

end DirichletWeylBound.NaturalTraceMoment
