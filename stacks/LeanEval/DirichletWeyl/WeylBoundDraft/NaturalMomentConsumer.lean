module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalMomentEndpoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalTraceBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeOrientedWeyl

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalMomentConsumer
open Complex MeasureTheory

/-- The exact benchmark follows from the two still-open naturally normalized tested estimates. -/
theorem corollary_of_tested (hLow : NaturalMomentEndpoint.LowTestBound)
    (hShort : NaturalMomentEndpoint.ShortTestBound) (ε : ℝ) (hε : 0<ε) : ∃ C : ℝ,
    ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ.IsPrimitive) (t : ℝ),
      ‖χ.LFunction (1/2+I*t)‖≤C*q^(1/6+ε)*(1+|t|)^(1/6+ε) :=
  FrickeOrientedWeyl.corollary_of_oriented
    (NaturalMomentEndpoint.low_oriented hLow) (NaturalMomentEndpoint.short_oriented hShort) ε hε

/-- Actual LOW consumer: tested integrability is proved from the genuine trace, not assumed. -/
example (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (hT : 0<T)
    (B : OriginalCubicSpectralBasis.Basis χ) (hp : χ.IsPrimitive) (hχ : χ^2≠1)
    (hs : ∀ k,0≤(B.central k).re) (A E : ℝ)
    (hg : (∑'p,InfiniteWeightedAFEConvergence.geometry T χ p).re≤A)
    (hr : -E≤(∑'p,InfiniteWeightedAFEConvergence.residual T hT χ hχ p).re) :
    Integrable (fun t : ℝ => (SpectralTest.lowTest T (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t) ∧
    NaturalMomentComparison.moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)≤(2*Real.pi)*(A+E) :=
  ⟨NaturalTraceMoment.low_integrable χ T hT hp hχ,NaturalTraceBound.low_bound χ T hT B hp hχ hs A E hg hr⟩

/-- Actual NEWshort consumer with the correct original quadratic width restriction. -/
example (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (B : OriginalCubicSpectralBasis.Basis χ) (hp : χ.IsPrimitive) (hχ : χ^2≠1)
    (hs : ∀ k,0≤(B.central k).re) (A E : ℝ)
    (hg : (∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p).re≤A)
    (hr : -E≤(∑'p,InfiniteWeightedShortAFEConvergence.residual T Δ hΔ hT χ hχ p).re) :
    Integrable (fun t : ℝ => (AdmissibleShortTest.test T Δ (t:ℂ)).re*FrickeOrientedMoment.naturalSixth χ t) ∧
    NaturalMomentComparison.moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)≤(2*Real.pi)*(A+E) :=
  ⟨NaturalTraceMoment.short_integrable χ T Δ hΔ hT hp hχ,
    NaturalTraceBound.short_bound χ T Δ hΔ hT B hp hχ hs A E hg hr⟩

end DirichletWeylBound.NaturalMomentConsumer
