module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeOrientedMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTest

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticNaturalMoment
open Complex MeasureTheory
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

include hχ
omit [NeZero q] in
lemma inv_eq : χ⁻¹=χ := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_two] using hχ

/-- Actual critical-line L norm is even for a quadratic character. -/
lemma norm_even (t : ℝ) :
    ‖χ.LFunction (CompletedKernel.centralPoint (-t))‖=
      ‖χ.LFunction (CompletedKernel.centralPoint t)‖ := by
  rw [←FrickeOrientedMoment.norm_inverse_central,inv_eq χ hχ]

/-- The literal cusp-zero density is even, including its total value at the central point. -/
lemma density_even (t : ℝ) :
    ActualFrickeDensity.actualDensity χ (-t)=ActualFrickeDensity.actualDensity χ t := by
  by_cases ht : t=0
  · simp only [ht,neg_zero]
  have hs : (1+2*I*(t:ℂ):ℂ)≠1 := by
    convert EisensteinDensity.linePoint_ne_one ht using 1
    simp only [EisensteinDensity.linePoint,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  have hc : conj (1+2*I*(t:ℂ))=1+2*I*((-t:ℝ):ℂ) := by
    simp only [map_add,map_mul,map_one,map_ofNat,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
    ring
  have H := congrArg norm (LFunction_inv_eq_conj (1:DirichletCharacter ℂ q) hs)
  simp only [inv_one,norm_conj,hc] at H
  have hi : (χ⁻¹)^2=1 := by simp only [inv_pow,hχ,inv_one]
  simp only [ActualFrickeDensity.actualDensity,FrickePrefactorDensity.normalized_norm_sq,hi,H]

/-- The natural inverse-character sixth density is exactly even on the real line. -/
lemma sixth_even (t : ℝ) :
    FrickeOrientedMoment.naturalSixth χ (-t)=FrickeOrientedMoment.naturalSixth χ t := by
  simp only [FrickeOrientedMoment.naturalSixth,inv_eq χ hχ,density_even χ hχ,norm_even χ hχ]

lemma low_tested_even (T t : ℝ) :
    (SpectralTest.lowTest T ((-t:ℝ):ℂ)).re*FrickeOrientedMoment.naturalSixth χ (-t)=
      (SpectralTest.lowTest T (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t := by
  rw [Complex.ofReal_neg,SpectralTest.lowTest_even,sixth_even χ hχ]

lemma short_tested_even (T Δ t : ℝ) :
    (AdmissibleShortTest.test T Δ ((-t:ℝ):ℂ)).re*FrickeOrientedMoment.naturalSixth χ (-t)=
      (AdmissibleShortTest.test T Δ (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t := by
  rw [Complex.ofReal_neg,AdmissibleShortTest.even,sixth_even χ hχ]

end DirichletWeylBound.QuadraticNaturalMoment
