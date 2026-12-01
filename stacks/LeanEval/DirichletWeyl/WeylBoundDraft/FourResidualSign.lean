module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourResidualDensityDomination
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticResidualDomination

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourResidualSign
open Complex MeasureTheory
variable {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
include h hm hχ

/-- Actual original nonquadratic4m LOW residual integral sign. -/
theorem low (hsq : χ^2≠1) (T : ℝ) (hT : 0<T) :
    0≤(∫ t : ℝ,AllCuspInfiniteAFEResidual.lowDensity χ T t).re :=
  AllCuspResidualDomination.low χ hχ hsq T hT
    (fun t ht=>FourResidualDensityDomination.low h hm χ hχ hsq T t ht)

/-- Actual original nonquadratic4m SHORT residual integral sign. -/
theorem short (hsq : χ^2≠1) (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    0≤(∫ t : ℝ,AllCuspInfiniteAFEResidual.shortDensity χ T Δ t).re :=
  AllCuspResidualDomination.short χ hχ hsq T Δ hΔ hT
    (fun t ht=>FourResidualDensityDomination.short h hm χ hχ hsq T Δ t ht)

/-- The genuine quadratic LOW density has nonnegative integral once its original trace
integrability is supplied. The nonquadratic completeness theorem is not used. -/
theorem low_quadratic (hsq : χ^2=1) (T : ℝ)
    (hF : Integrable (AllCuspInfiniteAFEDensity.low χ T))
    (hG : Integrable (InfiniteWeightedAFESpectral.sixth T χ)) :
    0≤(∫ t : ℝ,OddQuadraticResidualCriterion.lowDensity χ T t).re :=
  QuadraticResidualDomination.low χ T hF hG
    (fun t ht=>FourResidualDensityDomination.low_quadratic h hm χ hχ hsq T t ht)

/-- Genuine quadratic SHORT density criterion, also valid for m=1. -/
theorem short_quadratic (hsq : χ^2=1) (T Δ : ℝ)
    (hF : Integrable (AllCuspInfiniteAFEDensity.short χ T Δ))
    (hG : Integrable (InfiniteWeightedShortAFESpectral.sixth T Δ χ)) :
    0≤(∫ t : ℝ,OddQuadraticResidualCriterion.shortDensity χ T Δ t).re :=
  QuadraticResidualDomination.short χ T Δ hF hG
    (fun t ht=>FourResidualDensityDomination.short_quadratic h hm χ hχ hsq T Δ t ht)

end DirichletWeylBound.FourResidualSign
