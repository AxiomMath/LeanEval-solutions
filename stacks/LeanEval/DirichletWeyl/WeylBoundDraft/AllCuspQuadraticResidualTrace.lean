module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticInfiniteTrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.OddQuadraticResidualCriterion
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalLowReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortReduction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticResidualTrace
open Classical Complex MeasureTheory
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1)
include hprim hχ hne

lemma low_integrable (T : ℝ) (hT : 0<T) :
    Integrable (OddQuadraticResidualCriterion.lowDensity χ T) :=
  (AllCuspQuadraticInfiniteDensity.low_integrable χ hχ T hT).sub
    ((QuadraticWeightedAFESpectral.integrable_sixth T hT χ hprim hχ hne).const_mul _)

lemma short_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    Integrable (OddQuadraticResidualCriterion.shortDensity χ T Δ) :=
  (AllCuspQuadraticInfiniteDensity.short_integrable χ hχ T Δ hΔ hT).sub
    ((QuadraticWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprim hχ hne).const_mul _)

/-- Exact real natural LOW residual equals the literal original full density minus the correctly normalized uncut quadratic sixth moment. -/
lemma low (T : ℝ) (hT : 0<T) (B : OriginalCubicSpectralBasis.Basis χ) :
    (NaturalLowReduction.residual χ T hT).re=
      (∫t : ℝ,OddQuadraticResidualCriterion.lowDensity χ T t).re := by
  have H := congrArg Complex.re (AllCuspQuadraticInfiniteTrace.low_identity χ hχ T hT B hprim)
  simp only [Complex.add_re] at H
  have G := QuadraticNaturalTraceMoment.low_identity χ T hT B hprim hχ hne
  rw [NaturalLowReduction.residual,dite_eq_left hχ]
  simp only [OddQuadraticResidualCriterion.lowDensity]
  rw [integral_sub (AllCuspQuadraticInfiniteDensity.low_integrable χ hχ T hT)
      ((QuadraticWeightedAFESpectral.integrable_sixth T hT χ hprim hχ hne).const_mul _),integral_const_mul]
  rw [show (4*Real.pi:ℂ)⁻¹=(((4*Real.pi)⁻¹:ℝ):ℂ) by push_cast;rfl]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [QuadraticNaturalTraceMoment.low_integral_re χ T hT hprim hχ hne]
  linarith

/-- Exact real natural SHORT residual equals the same original full-cusp subtraction with factor1/(4π). -/
lemma short (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : OriginalCubicSpectralBasis.Basis χ) :
    (NaturalShortReduction.residual χ T Δ hΔ hT).re=
      (∫t : ℝ,OddQuadraticResidualCriterion.shortDensity χ T Δ t).re := by
  have H := congrArg Complex.re (AllCuspQuadraticInfiniteTrace.short_identity χ hχ T Δ hΔ hT B hprim)
  simp only [Complex.add_re] at H
  have G := QuadraticNaturalTraceMoment.short_identity χ T Δ hΔ hT B hprim hχ hne
  rw [NaturalShortReduction.residual,dite_eq_left hχ]
  simp only [OddQuadraticResidualCriterion.shortDensity]
  rw [integral_sub (AllCuspQuadraticInfiniteDensity.short_integrable χ hχ T Δ hΔ hT)
      ((QuadraticWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprim hχ hne).const_mul _),integral_const_mul]
  rw [show (4*Real.pi:ℂ)⁻¹=(((4*Real.pi)⁻¹:ℝ):ℂ) by push_cast;rfl]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [QuadraticNaturalTraceMoment.short_integral_re χ T Δ hΔ hT hprim hχ hne]
  linarith

end DirichletWeylBound.AllCuspQuadraticResidualTrace
