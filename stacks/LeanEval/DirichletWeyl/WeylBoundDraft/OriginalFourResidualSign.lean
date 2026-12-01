module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourResidualSign
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalLowReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortReduction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFourResidualSign
open Complex MeasureTheory
variable {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ (4*m))
    (hm : m.IsCubeFree') (ho : Odd m) (hprim : χ.IsPrimitive) (hχ : χ^2≠1)
include hm ho hprim hχ

/-- Exact actual LOW sign consumed by the natural moment reduction. -/
theorem low (T : ℝ) (hT : 0<T) : 0≤(NaturalLowReduction.residual χ T hT).re := by
  obtain ⟨B⟩ := OriginalCubicSpectralBasis.nonempty χ hprim
  rw [NaturalLowReduction.residual,dite_eq_right hχ,
    AllCuspInfiniteAFEResidual.low_identity χ hχ T hT B hprim]
  have h : (4:ℕ).Coprime m := by simpa using (Nat.coprime_two_left.mpr ho).pow_left 2
  exact FourResidualSign.low h hm χ hprim hχ T hT

/-- Exact actual SHORT sign consumed by the natural moment reduction. -/
theorem short (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) : 0≤(NaturalShortReduction.residual χ T Δ hΔ hT).re := by
  obtain ⟨B⟩ := OriginalCubicSpectralBasis.nonempty χ hprim
  rw [NaturalShortReduction.residual,dite_eq_right hχ,
    AllCuspInfiniteAFEResidual.short_identity χ hχ T Δ hΔ hT B hprim]
  have h : (4:ℕ).Coprime m := by simpa using (Nat.coprime_two_left.mpr ho).pow_left 2
  exact FourResidualSign.short h hm χ hprim hχ T Δ hΔ hT

end DirichletWeylBound.OriginalFourResidualSign
