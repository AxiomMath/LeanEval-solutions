module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticAFEGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteL2GramBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticAFEBounds
open Classical Complex MeasureTheory CompactQuotientL2 AllCuspLogPackets
open AllCuspQuadraticWeightedCoefficients AllCuspExplicitAFEGram
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

lemma coefficient_norm (F : DomainL2 q) : ‖AllCuspQuadraticProjection.coefficients χ hχ F‖≤‖F‖ := by
  rw [AllCuspQuadraticProjection.coefficients_eq]
  change ‖IsometricChannelProjection.restriction (AllCuspQuadraticPositiveIsometry.isometry χ hχ) F‖≤‖F‖
  rw [←IsometricChannelProjection.norm_projection]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (IsometricChannelDecomposition.norm_sq_projection_le (AllCuspQuadraticPositiveIsometry.isometry χ hχ) F)

lemma integral_norm_density (F G : DomainL2 q) (f g : SingularCusp χ→ℝ→ℂ)
    (hf : ∀j,(((AllCuspQuadraticProjection.coefficients χ hχ F) j).val : ℝ→ℂ)=ᵐ[volume] f j)
    (hg : ∀j,(((AllCuspQuadraticProjection.coefficients χ hχ G) j).val : ℝ→ℂ)=ᵐ[volume] g j) :
    (∫t : ℝ,‖∑j : SingularCusp χ,conj (f j t)*g j t‖)≤‖F‖*‖G‖ := by
  have H := FiniteL2GramBound.integral_norm_sum_inner
    (AllCuspPositiveL2Data.forget χ (AllCuspQuadraticProjection.coefficients χ hχ F))
    (AllCuspPositiveL2Data.forget χ (AllCuspQuadraticProjection.coefficients χ hχ G))
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map] at H
  have he : (fun t : ℝ=>∑j : SingularCusp χ,conj (f j t)*g j t)=ᵐ[volume]
      fun t=>∑j : SingularCusp χ,inner ℂ
        ((AllCuspQuadraticProjection.coefficients χ hχ F j).val t)
        ((AllCuspQuadraticProjection.coefficients χ hχ G j).val t) := by
    filter_upwards [ae_all_iff.mpr hf,ae_all_iff.mpr hg] with t ht hu
    apply Finset.sum_congr rfl
    intro j _
    rw [ht j,hu j,RCLike.inner_apply]
    exact mul_comm _ _
  rw [integral_congr_ae (he.mono (fun t ht=>congrArg norm ht))]
  exact H.trans (mul_le_mul (coefficient_norm χ hχ F) (coefficient_norm χ hχ G) (norm_nonneg _) (norm_nonneg _))

include hχ in
lemma low_even_bound (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    (∫t : ℝ,‖lowEvenDensity χ T p t‖)≤
      ‖OriginalWeightedAFETrace.rightVector T hT χ p‖*‖OriginalWeightedAFETrace.leftVector T hT χ p‖ := by
  have H := integral_norm_density χ hχ _ _ _ _ (low_left_even_ae χ hχ T hT p) (low_right_even_ae χ hχ T hT p)
  exact H.trans ((mul_le_mul (OriginalEvenHilbert.norm_even_le χ _) (OriginalEvenHilbert.norm_even_le χ _)
    (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))

include hχ in
lemma short_even_bound (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    (∫t : ℝ,‖shortEvenDensity χ T Δ p t‖)≤
      ‖OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p‖*‖OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p‖ := by
  have H := integral_norm_density χ hχ _ _ _ _ (short_left_even_ae χ hχ T Δ hΔ hT p) (short_right_even_ae χ hχ T Δ hΔ hT p)
  exact H.trans ((mul_le_mul (OriginalEvenHilbert.norm_even_le χ _) (OriginalEvenHilbert.norm_even_le χ _)
    (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))

end DirichletWeylBound.AllCuspQuadraticAFEBounds
