module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OddQuadraticResidualCriterion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticResidualDomination
open Complex MeasureTheory Set OddQuadraticResidualCriterion
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Full-density domination with the original quadratic normalization gives the LOW sign.
The actual trace integrability is explicit; no nonquadratic completeness is used. -/
theorem low (T : ℝ) (hF : Integrable (AllCuspInfiniteAFEDensity.low χ T))
    (hG : Integrable (InfiniteWeightedAFESpectral.sixth T χ))
    (hdom : ∀ t : ℝ,0<t→((4*Real.pi:ℂ)⁻¹*(InfiniteWeightedAFESpectral.sixth T χ t+
      InfiniteWeightedAFESpectral.sixth T χ (-t))).re≤(AllCuspInfiniteAFEDensity.low χ T t).re) :
    0≤(∫ t : ℝ,lowDensity χ T t).re := by
  rw [low_integral χ T hF hG]
  have hi : Integrable (lowFold χ T) := hF.sub ((hG.add hG.comp_neg).const_mul _)
  have he : (∫ t in Ioi (0:ℝ),lowFold χ T t).re=
      ∫ t in Ioi (0:ℝ),(lowFold χ T t).re :=
    (integral_re (hi.integrableOn (s:=Ioi (0:ℝ)))).symm
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0≤(AllCuspInfiniteAFEDensity.low χ T t-
    (4*Real.pi:ℂ)⁻¹*(InfiniteWeightedAFESpectral.sixth T χ t+
      InfiniteWeightedAFESpectral.sixth T χ (-t))).re
  rw [sub_re]
  exact sub_nonneg.mpr (hdom t ht)

/-- Full-density domination with the original quadratic normalization gives the SHORT sign. -/
theorem short (T Δ : ℝ) (hF : Integrable (AllCuspInfiniteAFEDensity.short χ T Δ))
    (hG : Integrable (InfiniteWeightedShortAFESpectral.sixth T Δ χ))
    (hdom : ∀ t : ℝ,0<t→((4*Real.pi:ℂ)⁻¹*(InfiniteWeightedShortAFESpectral.sixth T Δ χ t+
      InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t))).re≤(AllCuspInfiniteAFEDensity.short χ T Δ t).re) :
    0≤(∫ t : ℝ,shortDensity χ T Δ t).re := by
  rw [short_integral χ T Δ hF hG]
  have hi : Integrable (shortFold χ T Δ) := hF.sub ((hG.add hG.comp_neg).const_mul _)
  have he : (∫ t in Ioi (0:ℝ),shortFold χ T Δ t).re=
      ∫ t in Ioi (0:ℝ),(shortFold χ T Δ t).re :=
    (integral_re (hi.integrableOn (s:=Ioi (0:ℝ)))).symm
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0≤(AllCuspInfiniteAFEDensity.short χ T Δ t-
    (4*Real.pi:ℂ)⁻¹*(InfiniteWeightedShortAFESpectral.sixth T Δ χ t+
      InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t))).re
  rw [sub_re]
  exact sub_nonneg.mpr (hdom t ht)

end DirichletWeylBound.QuadraticResidualDomination
