module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticWeightedShortAFEInterchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.InfiniteWeightedShortAFESpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticWeightedShortAFESpectral
open Complex MeasureTheory CubicAFEIndex OriginalWeightedShortAFETrace
open InfiniteWeightedShortAFEConvergence QuadraticWeightedShortAFEInterchange
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual selected sum equals the literal arithmetic AFE sum, for every quadratic character. -/
lemma density_sum_formula (hχ : χ^2=1) :
    (fun t:ℝ => ∑'p,QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t)=ᵐ[volume]
      fun t => 4*(AdmissibleShortTest.test T Δ (t:ℂ)*(ActualFrickeDensity.actualDensity χ t:ℂ)*
        ∑'p,EisensteinAFE.cubicTerm χ (-t) p) := by
  have hall := ae_all_iff.mpr (QuadraticWeightedShortAFEInterchange.density_ae T Δ hΔ hT χ hχ)
  filter_upwards [hall] with t ht
  have heq (p:EisensteinAFE.CubicIndex q) : QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t=
      4*(AdmissibleShortTest.test T Δ (t:ℂ)*(ActualFrickeDensity.actualDensity χ t:ℂ)*EisensteinAFE.cubicTerm χ (-t) p) := by
    rw [ht p,coefficient,div_mul_eq_mul_div,mul_div_assoc,WeightedShortCubicNormalization.continuous_afe]
  simp_rw [heq]
  rw [tsum_mul_left,tsum_mul_left]

/-- The genuine nonprincipal Eisenstein AFE identifies the quadratic selected sixth density. -/
lemma density_sum_ae (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    (fun t:ℝ => ∑'p,QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t)=ᵐ[volume]
      InfiniteWeightedShortAFESpectral.sixth T Δ χ := by
  filter_upwards [density_sum_formula T Δ hΔ hT χ hχ] with t ht
  rw [ht,EisensteinAFE.tsum_cubicTerm χ hprimitive hne (-t),InfiniteWeightedShortAFESpectral.sixth,
    FrickeOrientedMoment.naturalSixth_eq_reflected]
  push_cast
  ring

include hΔ hT in
lemma integrable_sixth (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    Integrable (InfiniteWeightedShortAFESpectral.sixth T Δ χ) :=
  (QuadraticWeightedShortAFEInterchange.integrable_density_sum T Δ hΔ hT χ hχ).congr
    (density_sum_ae T Δ hΔ hT χ hprimitive hχ hne)

/-- Exact equality with the sixth integral, with its original inverse-character orientation. -/
lemma sum_integral_eq_sixth (hprimitive : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1) :
    (∑'p,∫t:ℝ,QuadraticWeightedShortAFEInterchange.density T Δ hΔ hT χ p t)=
      ∫t:ℝ,InfiniteWeightedShortAFESpectral.sixth T Δ χ t := by
  rw [QuadraticWeightedShortAFEInterchange.density_exchange T Δ hΔ hT χ hχ]
  exact integral_congr_ae (density_sum_ae T Δ hΔ hT χ hprimitive hχ hne)

end DirichletWeylBound.QuadraticWeightedShortAFESpectral
