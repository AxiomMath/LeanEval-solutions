module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticAFEGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticAFETrace
open Classical Complex MeasureTheory AllCuspExplicitAFEGram AllCuspQuadraticAFEGram OriginalCubicSpectralBasis
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

include hχ in
/-- Literal original even weighted LOW trace with every continuous cusp evaluated explicitly. -/
theorem low_identity (T : ℝ) (hT : 0<T) (B : Basis χ) (p : EisensteinAFE.CubicIndex q) :
    (inner ℂ (OriginalWeightedAFETrace.leftVector T hT χ p) (OriginalWeightedAFETrace.rightVector T hT χ p)+
      inner ℂ (OriginalWeightedAFETrace.leftVector T hT χ p) (OriginalReflection.operator χ (OriginalWeightedAFETrace.rightVector T hT χ p)))/2=
      (∑'k,if B.parity k=1 then WeightedCubicNormalization.cuspProduct T B p k else 0)+∫t : ℝ,lowEvenDensity χ T p t := by
  have H := OriginalPoincareParseval.inner_identity χ B.e
    (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.rightVector T hT χ p))
    (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.leftVector T hT χ p))
  rw [OriginalEvenBilinear.half_inner,AllCuspQuadraticAFEGram.low_even_remainder_gram χ hχ] at H
  simpa only [←OriginalEvenBilinear.cuspProduct_eq,OriginalWeightedAFETrace.cusp_product] using H

include hχ in
/-- Exact finite cubic sum retains the literal arithmetic denominator and the original full cusp spectrum. -/
theorem low_finite_identity (T : ℝ) (hT : 0<T) (B : Basis χ) (s : Finset (EisensteinAFE.CubicIndex q)) :
    (∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*((inner ℂ (OriginalWeightedAFETrace.leftVector T hT χ p) (OriginalWeightedAFETrace.rightVector T hT χ p)+
      inner ℂ (OriginalWeightedAFETrace.leftVector T hT χ p) (OriginalReflection.operator χ (OriginalWeightedAFETrace.rightVector T hT χ p)))/2))=
      (∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*(∑'k,if B.parity k=1 then WeightedCubicNormalization.cuspProduct T B p k else 0))+
      ∫t : ℝ,∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*lowEvenDensity χ T p t := by
  simp_rw [low_identity χ hχ T hT B,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [integral_finsetSum _ (fun p _=>(AllCuspQuadraticAFEGram.low_even_integrable χ hχ T hT p).const_mul _)]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_const_mul]

include hχ in
/-- Literal original even weighted SHORT trace with every continuous cusp evaluated explicitly. -/
theorem short_identity (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : Basis χ) (p : EisensteinAFE.CubicIndex q) :
    (inner ℂ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p) (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)+
      inner ℂ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p) (OriginalReflection.operator χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)))/2=
      (∑'k,if B.parity k=1 then WeightedShortCubicNormalization.cuspProduct T Δ B p k else 0)+∫t : ℝ,shortEvenDensity χ T Δ p t := by
  have H := OriginalPoincareParseval.inner_identity χ B.e
    (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p))
    (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p))
  rw [OriginalEvenBilinear.half_inner,AllCuspQuadraticAFEGram.short_even_remainder_gram χ hχ] at H
  simpa only [←OriginalEvenBilinear.cuspProduct_eq,OriginalWeightedShortAFETrace.cusp_product] using H

include hχ in
/-- Exact finite cubic sum retains the literal arithmetic denominator and the original full cusp spectrum. -/
theorem short_finite_identity (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : Basis χ) (s : Finset (EisensteinAFE.CubicIndex q)) :
    (∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*((inner ℂ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p) (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)+
      inner ℂ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p) (OriginalReflection.operator χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)))/2))=
      (∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*(∑'k,if B.parity k=1 then WeightedShortCubicNormalization.cuspProduct T Δ B p k else 0))+
      ∫t : ℝ,∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*shortEvenDensity χ T Δ p t := by
  simp_rw [short_identity χ hχ T Δ hΔ hT B,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [integral_finsetSum _ (fun p _=>(AllCuspQuadraticAFEGram.short_even_integrable χ hχ T Δ hΔ hT p).const_mul _)]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_const_mul]

end DirichletWeylBound.AllCuspQuadraticAFETrace
