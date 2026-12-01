module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticResidualTrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeQuadraticResidualSign

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCubeFreeQuadraticResidualSign
open Classical Complex MeasureTheory
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q.IsCubeFree') (hp : χ.IsPrimitive) (hn : χ≠1) (hsq : χ^2=1)
include hq hp hn hsq

/-- Exact natural LOW residual sign for every primitive nonprincipal quadratic character of cube-free conductor. -/
theorem low (T : ℝ) (hT : 0<T) : 0≤(NaturalLowReduction.residual χ T hT).re := by
  obtain ⟨B⟩ := OriginalCubicSpectralBasis.nonempty χ hp
  rw [AllCuspQuadraticResidualTrace.low χ hp hsq hn T hT B]
  exact CubeFreeQuadraticResidualSign.low χ hq hp hn hsq T
    (AllCuspQuadraticInfiniteDensity.low_integrable χ hsq T hT)
    (QuadraticWeightedAFESpectral.integrable_sixth T hT χ hp hsq hn)

/-- Exact natural SHORT residual sign for every primitive nonprincipal quadratic character of cube-free conductor. -/
theorem short (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    0≤(NaturalShortReduction.residual χ T Δ hΔ hT).re := by
  obtain ⟨B⟩ := OriginalCubicSpectralBasis.nonempty χ hp
  rw [AllCuspQuadraticResidualTrace.short χ hp hsq hn T Δ hΔ hT B]
  exact CubeFreeQuadraticResidualSign.short χ hq hp hn hsq T Δ
    (AllCuspQuadraticInfiniteDensity.short_integrable χ hsq T Δ hΔ hT)
    (QuadraticWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hp hsq hn)

end DirichletWeylBound.OriginalCubeFreeQuadraticResidualSign
