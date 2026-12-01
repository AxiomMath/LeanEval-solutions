module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticWeightedAFEInterchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedAFESpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticWeightedAFESpectral
open Complex MeasureTheory CubicAFEIndex OriginalWeightedAFETrace
open InfiniteWeightedAFEConvergence QuadraticWeightedAFEInterchange
variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual selected sum equals the literal arithmetic AFE sum, for every quadratic character. -/
lemma density_sum_formula (hχ : χ^2=1) :
    (fun t:ℝ => ∑'p,QuadraticWeightedAFEInterchange.density T hT χ p t)=ᵐ[volume]
      fun t => 4*(SpectralTest.lowTest T (t:ℂ)*(ActualFrickeDensity.actualDensity χ t:ℂ)*
        ∑'p,EisensteinAFE.cubicTerm χ (-t) p) := by
  have hall := ae_all_iff.mpr (QuadraticWeightedAFEInterchange.density_ae T hT χ hχ)
  filter_upwards [hall] with t ht
  have heq (p:EisensteinAFE.CubicIndex q) : QuadraticWeightedAFEInterchange.density T hT χ p t=
      4*(SpectralTest.lowTest T (t:ℂ)*(ActualFrickeDensity.actualDensity χ t:ℂ)*EisensteinAFE.cubicTerm χ (-t) p) := by
    rw [ht p,coefficient,div_mul_eq_mul_div,mul_div_assoc,WeightedCubicNormalization.continuous_afe]
  simp_rw [heq]
  rw [tsum_mul_left,tsum_mul_left]

/-- The genuine nonprincipal Eisenstein AFE identifies the quadratic selected sixth density. -/
lemma density_sum_ae (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    (fun t:ℝ => ∑'p,QuadraticWeightedAFEInterchange.density T hT χ p t)=ᵐ[volume]
      InfiniteWeightedAFESpectral.sixth T χ := by
  filter_upwards [density_sum_formula T hT χ hχ] with t ht
  rw [ht,EisensteinAFE.tsum_cubicTerm χ hprimitive hne (-t),InfiniteWeightedAFESpectral.sixth,
    FrickeOrientedMoment.naturalSixth_eq_reflected]
  push_cast
  ring

include hT in
lemma integrable_sixth (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    Integrable (InfiniteWeightedAFESpectral.sixth T χ) :=
  (QuadraticWeightedAFEInterchange.integrable_density_sum T hT χ hχ).congr
    (density_sum_ae T hT χ hprimitive hχ hne)

/-- Exact equality with the sixth integral, with its original inverse-character orientation. -/
lemma sum_integral_eq_sixth (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    (∑'p,∫t:ℝ,QuadraticWeightedAFEInterchange.density T hT χ p t)=
      ∫t:ℝ,InfiniteWeightedAFESpectral.sixth T χ t := by
  rw [QuadraticWeightedAFEInterchange.density_exchange T hT χ hχ]
  exact integral_congr_ae (density_sum_ae T hT χ hprimitive hχ hne)

end DirichletWeylBound.QuadraticWeightedAFESpectral
