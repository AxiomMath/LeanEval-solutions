module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelLaplacianTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalChannelEnergy
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus
open OriginalChannelProjection OriginalChannelSpectralMeasure
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

lemma pointwise_inner (t : ℝ) (z : ℂ) :
    inner ℂ z ((spectralValue t:ℂ)*z) = ((spectralValue t*‖z‖^2:ℝ):ℂ) := by
  rw [RCLike.inner_apply]
  calc
    _ = (spectralValue t:ℂ)*(conj z*z) := by ring
    _ = _ := by rw [Complex.conj_mul']; push_cast; ring

/-- The genuine projected original Laplacian energy density is integrable. -/
theorem integrable_density
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) :
    Integrable (fun t => spectralValue t*‖channelTransform χ hχ u.val t‖^2) volume := by
  have hi := L2.integrable_inner (𝕜:=ℂ) (channelTransform χ hχ u.val)
    (channelTransform χ hχ (AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u))
  have he : (fun t => inner ℂ (channelTransform χ hχ u.val t)
      (channelTransform χ hχ (AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u) t))
      =ᵐ[volume] fun t => ((spectralValue t*‖channelTransform χ hχ u.val t‖^2:ℝ):ℂ) := by
    filter_upwards [OriginalChannelLaplacianTransform.transform_laplacian_ae χ hχ u] with t ht
    rw [ht,pointwise_inner]
  exact Complex.reCLM.integrable_comp (hi.congr he)

/-- Exact original projected unbounded energy as an absolutely convergent nonnegative spectral integral. -/
theorem integral_energy
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) :
    inner ℂ u.val (projection χ hχ
      (AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u)) =
      (((∫ t : ℝ, spectralValue t*‖channelTransform χ hχ u.val t‖^2):ℝ):ℂ) := by
  rw [inner_projection,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [OriginalChannelLaplacianTransform.transform_laplacian_ae χ hχ u] with t ht
  rw [ht,pointwise_inner]

/-- The actual continuous-channel energy has spectral lower bound1/4. -/
theorem lower_bound
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) :
    (1/4:ℝ)*‖projection χ hχ u.val‖^2 ≤
      (inner ℂ u.val (projection χ hχ
        (AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u))).re := by
  rw [integral_energy,Complex.ofReal_re,←norm_transform]
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (channelTransform χ hχ u.val))).mp (Lp.memLp _)
  rw [←L2MassControl.integral_sq_norm,←integral_const_mul]
  apply integral_mono (hi.const_mul _) (integrable_density χ hχ u)
  intro t
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact le_add_of_nonneg_right (sq_nonneg _)

end DirichletWeylBound.OriginalChannelEnergy
