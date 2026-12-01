module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticWeightedPositiveTrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticWeightedShortPositiveTrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticNaturalMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.RealEvenIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalMomentComparison

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticNaturalTraceMoment
open Complex MeasureTheory Set NaturalMomentComparison
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma low_integrable (T : ℝ) (hT : 0<T) (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    Integrable (fun t : ℝ => (SpectralTest.lowTest T (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t) := by
  simpa only [RCLike.re_to_complex,InfiniteWeightedAFESpectral.sixth,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using
    (QuadraticWeightedAFESpectral.integrable_sixth T hT χ hprimitive hχ hne).re

lemma short_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    Integrable (fun t : ℝ => (AdmissibleShortTest.test T Δ (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t) := by
  simpa only [RCLike.re_to_complex,InfiniteWeightedShortAFESpectral.sixth,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using
    (QuadraticWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprimitive hχ hne).re

lemma low_integral_re (T : ℝ) (hT : 0<T) (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    (∫ t : ℝ,InfiniteWeightedAFESpectral.sixth T χ t).re=
      moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re) := by
  simpa only [RCLike.re_to_complex,moment,InfiniteWeightedAFESpectral.sixth,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using
    (integral_re (QuadraticWeightedAFESpectral.integrable_sixth T hT χ hprimitive hχ hne)).symm

lemma short_integral_re (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    (∫ t : ℝ,InfiniteWeightedShortAFESpectral.sixth T Δ χ t).re=
      moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re) := by
  simpa only [RCLike.re_to_complex,moment,InfiniteWeightedShortAFESpectral.sixth,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using
    (integral_re (QuadraticWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprimitive hχ hne)).symm

/-- The genuine full LOW real moment is twice the positive-halfline moment. -/
lemma low_halfline (T : ℝ) (hT : 0<T) (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)=
      2*∫t in Ioi (0:ℝ),(SpectralTest.lowTest T (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t :=
  RealEvenIntegral.integral_eq_two_Ioi (low_integrable χ T hT hprimitive hχ hne)
    (QuadraticNaturalMoment.low_tested_even χ hχ T)

/-- The genuine full NEWshort real moment is twice the positive-halfline moment. -/
lemma short_halfline (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)=
      2*∫t in Ioi (0:ℝ),(AdmissibleShortTest.test T Δ (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t :=
  RealEvenIntegral.integral_eq_two_Ioi (short_integrable χ T Δ hΔ hT hprimitive hχ hne)
    (QuadraticNaturalMoment.short_tested_even χ hχ T Δ)

lemma low_halfline_re (T : ℝ) (hT : 0<T) (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)=
      2*(∫t in Ioi (0:ℝ),InfiniteWeightedAFESpectral.sixth T χ t).re := by
  rw [low_halfline χ T hT hprimitive hχ hne]
  congr 1
  simpa only [RCLike.re_to_complex,InfiniteWeightedAFESpectral.sixth,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using
    integral_re (QuadraticWeightedAFESpectral.integrable_sixth T hT χ hprimitive hχ hne).integrableOn

lemma short_halfline_re (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)=
      2*(∫t in Ioi (0:ℝ),InfiniteWeightedShortAFESpectral.sixth T Δ χ t).re := by
  rw [short_halfline χ T Δ hΔ hT hprimitive hχ hne]
  congr 1
  simpa only [RCLike.re_to_complex,InfiniteWeightedShortAFESpectral.sixth,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] using
    integral_re (QuadraticWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprimitive hχ hne).integrableOn

/-- Actual quadratic LOW real trace in terms of the full natural moment, with residual retained. -/
theorem low_identity (T : ℝ) (hT : 0<T) (B : OriginalCubicSpectralBasis.Basis χ)
    (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    (∑'p,InfiniteWeightedAFEConvergence.geometry T χ p).re=
      (∑'k,InfiniteWeightedAFESpectral.cuspMoment T χ B k).re+
      (4*Real.pi)⁻¹*moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)+
      (∑'p,QuadraticWeightedPositiveTrace.residual T hT χ hχ p).re := by
  have h:=congrArg Complex.re (QuadraticWeightedPositiveTrace.sixth_identity T hT χ hχ B hprimitive hne)
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at h
  rw [h,low_halfline_re χ T hT hprimitive hχ hne]
  ring

/-- Actual quadratic NEWshort real trace in terms of the full natural moment, with residual retained. -/
theorem short_identity (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : OriginalCubicSpectralBasis.Basis χ)
    (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    (∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p).re=
      (∑'k,InfiniteWeightedShortAFESpectral.cuspMoment T Δ χ B k).re+
      (4*Real.pi)⁻¹*moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)+
      (∑'p,QuadraticWeightedShortPositiveTrace.residual T Δ hΔ hT χ hχ p).re := by
  have h:=congrArg Complex.re
    (QuadraticWeightedShortPositiveTrace.sixth_identity T Δ hΔ hT χ hχ B hprimitive hne)
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at h
  rw [h,short_halfline_re χ T Δ hΔ hT hprimitive hχ hne]
  ring

end DirichletWeylBound.QuadraticNaturalTraceMoment
