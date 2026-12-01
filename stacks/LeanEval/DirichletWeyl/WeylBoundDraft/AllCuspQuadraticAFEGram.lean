module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspExplicitAFEGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticWeightedCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticAFEGram
open Classical Complex Set MeasureTheory CompactQuotientL2 AllCuspLogPackets
open AllCuspExplicitAFEGram AllCuspQuadraticWeightedCoefficients
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

lemma integrable_product (F G : DomainL2 q) (j : SingularCusp χ) (f g : ℝ→ℂ)
    (hf : (((AllCuspQuadraticProjection.coefficients χ hχ F) j).val : ℝ→ℂ)=ᵐ[volume] f)
    (hg : (((AllCuspQuadraticProjection.coefficients χ hχ G) j).val : ℝ→ℂ)=ᵐ[volume] g) :
    Integrable (fun t=>conj (f t)*g t) := by
  apply (L2.integrable_inner (𝕜:=ℂ) ((AllCuspQuadraticProjection.coefficients χ hχ F) j).val
    ((AllCuspQuadraticProjection.coefficients χ hχ G) j).val).congr
  filter_upwards [hf,hg] with t ht hu
  rw [ht,hu,RCLike.inner_apply]
  exact mul_comm _ _

lemma coefficient_gram (F G : DomainL2 q) (f g : SingularCusp χ→ℝ→ℂ)
    (hf : ∀j,(((AllCuspQuadraticProjection.coefficients χ hχ F) j).val : ℝ→ℂ)=ᵐ[volume] f j)
    (hg : ∀j,(((AllCuspQuadraticProjection.coefficients χ hχ G) j).val : ℝ→ℂ)=ᵐ[volume] g j) :
    inner ℂ (AllCuspQuadraticProjection.coefficients χ hχ F) (AllCuspQuadraticProjection.coefficients χ hχ G)=
      ∫t : ℝ,∑j : SingularCusp χ,conj (f j t)*g j t := by
  rw [AllCuspQuadraticProjection.coefficient_inner,integral_finsetSum _
    (fun j _=>integrable_product χ hχ F G j (f j) (g j) (hf j) (hg j))]
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [hf j,hg j] with t ht hu
  rw [ht,hu,RCLike.inner_apply]
  exact mul_comm _ _

lemma integrable_square (F : DomainL2 q) (j : SingularCusp χ) (f : ℝ→ℂ)
    (hf : (((AllCuspQuadraticProjection.coefficients χ hχ F) j).val : ℝ→ℂ)=ᵐ[volume] f) :
    Integrable (fun t=>‖f t‖^2) := by
  have H := (integrable_product χ hχ F F j f f hf hf).re
  change Integrable (fun t=>(conj (f t)*f t).re) at H
  simpa only [Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re] using H

include hχ in
lemma low_even_integrable (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    Integrable (lowEvenDensity χ T p) := by
  apply integrable_finsetSum
  intro j _
  exact integrable_product χ hχ _ _ j _ _ (low_left_even_ae χ hχ T hT p j)
    (low_right_even_ae χ hχ T hT p j)

lemma low_even_gram (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (AllCuspQuadraticProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.leftVector T hT χ p)))
      (AllCuspQuadraticProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.rightVector T hT χ p)))=
      ∫t : ℝ,lowEvenDensity χ T p t :=
  coefficient_gram χ hχ _ _ _ _ (low_left_even_ae χ hχ T hT p)
    (low_right_even_ae χ hχ T hT p)

include hχ in
lemma low_even_remainder_gram (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (OriginalPoincareParseval.remainder χ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.leftVector T hT χ p)))
      (OriginalPoincareParseval.remainder χ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.rightVector T hT χ p)))=
      ∫t : ℝ,lowEvenDensity χ T p t := by
  exact (AllCuspQuadraticProjection.remainder_inner χ hχ _ _
    (QuadraticRemainderConstant.low χ hχ T hT 2 (by norm_num) _ (CubicAFEIndex.secondArgument_pos p) _ (CubicAFEIndex.left_pos p))
    (QuadraticRemainderConstant.low χ hχ T hT 1 (by norm_num) _ (CubicAFEIndex.firstArgument_pos p) _ (CubicAFEIndex.right_pos p))).trans
      (low_even_gram χ hχ T hT p)

include hχ in
lemma short_even_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    Integrable (shortEvenDensity χ T Δ p) := by
  apply integrable_finsetSum
  intro j _
  exact integrable_product χ hχ _ _ j _ _ (short_left_even_ae χ hχ T Δ hΔ hT p j)
    (short_right_even_ae χ hχ T Δ hΔ hT p j)

lemma short_even_gram (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (AllCuspQuadraticProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p)))
      (AllCuspQuadraticProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)))=
      ∫t : ℝ,shortEvenDensity χ T Δ p t :=
  coefficient_gram χ hχ _ _ _ _ (short_left_even_ae χ hχ T Δ hΔ hT p)
    (short_right_even_ae χ hχ T Δ hΔ hT p)

include hχ in
lemma short_even_remainder_gram (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (OriginalPoincareParseval.remainder χ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p)))
      (OriginalPoincareParseval.remainder χ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)))=
      ∫t : ℝ,shortEvenDensity χ T Δ p t := by
  exact (AllCuspQuadraticProjection.remainder_inner χ hχ _ _
    (QuadraticRemainderConstant.short χ hχ T Δ hΔ hT 2 (by norm_num) _ (CubicAFEIndex.secondArgument_pos p) _ (CubicAFEIndex.left_pos p))
    (QuadraticRemainderConstant.short χ hχ T Δ hΔ hT 1 (by norm_num) _ (CubicAFEIndex.firstArgument_pos p) _ (CubicAFEIndex.right_pos p))).trans
      (short_even_gram χ hχ T Δ hΔ hT p)

end DirichletWeylBound.AllCuspQuadraticAFEGram
