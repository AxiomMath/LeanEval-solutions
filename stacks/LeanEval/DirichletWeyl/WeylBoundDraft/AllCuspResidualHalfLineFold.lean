module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveHalfLineFold
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspInfiniteAFEResidual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspResidualHalfLineFold
open Classical Complex MeasureTheory Set
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Full all-cusp LOW density vanishes off the literal positive spectral half-line. -/
lemma low_zero_nonpositive (T t : ℝ) (ht : t≤0) : AllCuspInfiniteAFEDensity.low χ T t=0 := by
  simp only [AllCuspInfiniteAFEDensity.low,AllCuspInfiniteAFEDensity.lowTerm,
    AllCuspExplicitAFEGram.low_even_zero_nonpositive χ T _ ht,mul_zero,tsum_zero]

lemma short_zero_nonpositive (T Δ t : ℝ) (ht : t≤0) : AllCuspInfiniteAFEDensity.short χ T Δ t=0 := by
  simp only [AllCuspInfiniteAFEDensity.short,AllCuspInfiniteAFEDensity.shortTerm,
    AllCuspExplicitAFEGram.short_even_zero_nonpositive χ T Δ _ ht,mul_zero,tsum_zero]

/-- The exact half-line LOW residual: BOTH selected orientations are subtracted. -/
def low (T t : ℝ) : ℂ := AllCuspInfiniteAFEDensity.low χ T t-
  (2*Real.pi:ℂ)⁻¹*(InfiniteWeightedAFESpectral.sixth T χ t+
    InfiniteWeightedAFESpectral.sixth T χ (-t))

/-- The exact half-line SHORT residual: BOTH selected orientations are subtracted. -/
def short (T Δ t : ℝ) : ℂ := AllCuspInfiniteAFEDensity.short χ T Δ t-
  (2*Real.pi:ℂ)⁻¹*(InfiniteWeightedShortAFESpectral.sixth T Δ χ t+
    InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t))

variable (hχ : χ^2≠1)
include hχ

lemma low_integrable (T : ℝ) (hT : 0<T) (hprim : χ.IsPrimitive) : Integrable (low χ T) := by
  have hs := InfiniteWeightedAFESpectral.integrable_sixth T hT χ hprim hχ
  exact (AllCuspInfiniteAFEDensity.low_integrable χ hχ T hT).sub
    ((hs.add hs.comp_neg).const_mul _)

lemma short_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (hprim : χ.IsPrimitive) :
    Integrable (short χ T Δ) := by
  have hs := InfiniteWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprim hχ
  exact (AllCuspInfiniteAFEDensity.short_integrable χ hχ T Δ hΔ hT).sub
    ((hs.add hs.comp_neg).const_mul _)

/-- Exact original LOW residual integral after justified reflection of the negative half. -/
lemma low_integral (T : ℝ) (hT : 0<T) (hprim : χ.IsPrimitive) :
    (∫ t : ℝ,AllCuspInfiniteAFEResidual.lowDensity χ T t)=∫ t in Ioi (0:ℝ),low χ T t :=
  PositiveHalfLineFold.residual_fold _ _ _
    (AllCuspInfiniteAFEDensity.low_integrable χ hχ T hT)
    (InfiniteWeightedAFESpectral.integrable_sixth T hT χ hprim hχ)
    (low_zero_nonpositive χ T)

/-- Exact original SHORT residual integral after justified reflection of the negative half. -/
lemma short_integral (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (hprim : χ.IsPrimitive) :
    (∫ t : ℝ,AllCuspInfiniteAFEResidual.shortDensity χ T Δ t)=∫ t in Ioi (0:ℝ),short χ T Δ t :=
  PositiveHalfLineFold.residual_fold _ _ _
    (AllCuspInfiniteAFEDensity.short_integrable χ hχ T Δ hΔ hT)
    (InfiniteWeightedShortAFESpectral.integrable_sixth T Δ hΔ hT χ hprim hχ)
    (short_zero_nonpositive χ T Δ)

end DirichletWeylBound.AllCuspResidualHalfLineFold
