module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOddResidualSign
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalLowReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortReduction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalOddResidualSign
open Complex MeasureTheory
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q.IsCubeFree') (ho : Odd q) (hprim : χ.IsPrimitive) (hχ : χ^2≠1)
include hq ho hprim hχ

/-- Exact actual LOW sign consumed by the natural moment reduction. -/
theorem low (T : ℝ) (hT : 0<T) : 0≤(NaturalLowReduction.residual χ T hT).re := by
  obtain ⟨B⟩ := OriginalCubicSpectralBasis.nonempty χ hprim
  rw [NaturalLowReduction.residual,dite_eq_right hχ,
    AllCuspInfiniteAFEResidual.low_identity χ hχ T hT B hprim]
  exact AllCuspOddResidualSign.low χ hq ho hprim hχ T hT

/-- Exact actual SHORT sign consumed by the natural moment reduction. -/
theorem short (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) : 0≤(NaturalShortReduction.residual χ T Δ hΔ hT).re := by
  obtain ⟨B⟩ := OriginalCubicSpectralBasis.nonempty χ hprim
  rw [NaturalShortReduction.residual,dite_eq_right hχ,
    AllCuspInfiniteAFEResidual.short_identity χ hχ T Δ hΔ hT B hprim]
  exact AllCuspOddResidualSign.short χ hq ho hprim hχ T Δ hΔ hT

end DirichletWeylBound.OriginalOddResidualSign
