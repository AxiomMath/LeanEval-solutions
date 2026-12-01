module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedAFESpectral
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedShortAFESpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticSelectedDensityEven
open Complex
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

omit [NeZero q] in
include hχ in
lemma inverse : χ⁻¹=χ := by
  apply inv_eq_of_mul_eq_one_left
  simpa only [pow_two] using hχ

/-- Conjugation of the principal line-one denominator, with the pole value handled separately. -/
lemma principal_norm (t : ℝ) :
    ‖(1:DirichletCharacter ℂ q).LFunction (1+2*I*(-t))‖=
      ‖(1:DirichletCharacter ℂ q).LFunction (1+2*I*t)‖ := by
  by_cases ht : t=0
  · simp [ht]
  have hs : (1+2*I*(t:ℂ):ℂ)≠1 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    exact ht (by linarith)
  have H := congrArg norm (LFunction_inv_eq_conj (1:DirichletCharacter ℂ q) hs)
  simp only [inv_one,norm_conj] at H
  convert H.symm using 2
  congr 1
  simp only [map_add,map_mul,map_one,map_ofNat,conj_I,conj_ofReal]
  ring

include hχ in
lemma density (t : ℝ) : ActualFrickeDensity.actualDensity χ (-t)=
    ActualFrickeDensity.actualDensity χ t := by
  have hi : (χ⁻¹)^2=1 := by simp [inv_pow,hχ]
  simp only [ActualFrickeDensity.actualDensity,FrickePrefactorDensity.normalized_norm_sq,hi]
  simpa only [ofReal_neg] using congrArg (fun x : ℝ=>4/((q:ℝ)*x^2)) (principal_norm (q:=q) t)

include hχ in
lemma natural (t : ℝ) : FrickeOrientedMoment.naturalSixth χ (-t)=
    FrickeOrientedMoment.naturalSixth χ t := by
  have H := FrickeOrientedMoment.norm_inverse_central χ t
  rw [inverse χ hχ] at H
  simp only [FrickeOrientedMoment.naturalSixth,density χ hχ,inverse χ hχ,H]

include hχ in
lemma low (T t : ℝ) : InfiniteWeightedAFESpectral.sixth T χ (-t)=
    InfiniteWeightedAFESpectral.sixth T χ t := by
  simp only [InfiniteWeightedAFESpectral.sixth,ofReal_neg,SpectralTest.lowTest_even,natural χ hχ]

include hχ in
lemma short (T Δ t : ℝ) : InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t)=
    InfiniteWeightedShortAFESpectral.sixth T Δ χ t := by
  simp only [InfiniteWeightedShortAFESpectral.sixth,ofReal_neg,AdmissibleShortTest.even,natural χ hχ]

lemma low_im (T t : ℝ) : (InfiniteWeightedAFESpectral.sixth T χ t).im=0 := by
  rw [InfiniteWeightedAFESpectral.sixth,SpectralTest.lowTest_real]
  simp only [mul_im,ofReal_im,mul_zero,zero_mul,add_zero]

lemma short_im (T Δ t : ℝ) : (InfiniteWeightedShortAFESpectral.sixth T Δ χ t).im=0 := by
  rw [InfiniteWeightedShortAFESpectral.sixth,AdmissibleShortTest.real_eq,SpectralTest.shortTest_real]
  simp only [mul_im,ofReal_im,mul_zero,zero_mul,add_zero]

end DirichletWeylBound.QuadraticSelectedDensityEven
