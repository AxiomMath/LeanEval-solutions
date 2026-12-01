module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelPositiveResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelEnergy
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalChannelStandardDensity
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus
open OriginalChannelProjection OriginalChannelSpectralMeasure
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- The actual channel coefficient in the standard parameter s=1/2+it. -/
def standardTransform (F : DomainL2 q) (t : ℝ) : ℂ :=
  channelTransform χ hχ F (t/(2*Real.pi))

lemma two_pi_pos : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos

lemma spectralValue_rescale (t : ℝ) : spectralValue (t/(2*Real.pi))=1/4+t^2 := by
  unfold spectralValue
  rw [mul_div_cancel₀ _ two_pi_pos.ne']

lemma rescale_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    (fun t => f (t/(2*Real.pi))) =ᵐ[volume] fun t => g (t/(2*Real.pi)) := by
  have hh := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (inv_ne_zero two_pi_pos.ne')).ae_eq_comp h
  simpa only [Function.comp_def,smul_eq_mul,div_eq_mul_inv,mul_comm] using hh

/-- The exact Haar change of variables; no spectral normalization is inferred informally. -/
lemma integral_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ t : ℝ, f t) = (2*Real.pi)⁻¹ • ∫ t : ℝ, f (t/(2*Real.pi)) := by
  rw [Measure.integral_comp_div,abs_of_pos two_pi_pos,smul_smul,
    inv_mul_cancel₀ two_pi_pos.ne',one_smul]

lemma integrable_inner (F G : DomainL2 q) :
    Integrable (fun t => inner ℂ (standardTransform χ hχ F t) (standardTransform χ hχ G t)) volume :=
  (integrable_inner_transform χ hχ F G).comp_div two_pi_pos.ne'

/-- Original projected Plancherel pairing, with exact standard-parameter density dt/(2pi). -/
theorem integral_inner (F G : DomainL2 q) :
    inner ℂ (projection χ hχ F) (projection χ hχ G) =
      (2*Real.pi)⁻¹ • ∫ t : ℝ, inner ℂ (standardTransform χ hχ F t) (standardTransform χ hχ G t) := by
  rw [integral_inner_transform,integral_rescale]
  rfl

lemma integrable_norm_sq (F : DomainL2 q) :
    Integrable (fun t => ‖standardTransform χ hχ F t‖^2) volume :=
  ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
    (channelTransform χ hχ F))).mp (Lp.memLp _)).comp_div two_pi_pos.ne'

/-- Exact projected original norm in standard Maass spectral coordinates. -/
theorem integral_norm_sq (F : DomainL2 q) :
    ‖projection χ hχ F‖^2 = (2*Real.pi)⁻¹ * ∫ t : ℝ, ‖standardTransform χ hχ F t‖^2 := by
  rw [integral_norm_sq_transform,integral_rescale]
  rfl

lemma integrable_energy
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) :
    Integrable (fun t => (1/4+t^2)*‖standardTransform χ hχ u.val t‖^2) volume := by
  simpa only [spectralValue_rescale,standardTransform] using
    (OriginalChannelEnergy.integrable_density χ hχ u).comp_div two_pi_pos.ne'

/-- Actual full-domain projected energy with multiplier1/4+t² and measure dt/(2pi). -/
theorem integral_energy
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) :
    inner ℂ u.val (projection χ hχ
      (AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u)) =
      (((2*Real.pi)⁻¹*(∫ t : ℝ, (1/4+t^2)*‖standardTransform χ hχ u.val t‖^2):ℝ):ℂ) := by
  rw [OriginalChannelEnergy.integral_energy,integral_rescale]
  simp only [spectralValue_rescale,smul_eq_mul,standardTransform]

/-- Literal full original Laplacian action in standard Maass coordinates. -/
theorem transform_laplacian_ae
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) :
    standardTransform χ hχ (AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u)
      =ᵐ[volume] fun t => ((1/4+t^2:ℝ):ℂ)*standardTransform χ hχ u.val t := by
  filter_upwards [rescale_ae (OriginalChannelLaplacianTransform.transform_laplacian_ae χ hχ u)] with t ht
  simpa only [standardTransform,spectralValue_rescale] using ht

variable (lam : ℝ) (hlam : 0 < lam)
/-- Every positive original resolvent's literal coefficient in standard coordinates. -/
theorem transform_resolvent_ae (F : DomainL2 q) :
    standardTransform χ hχ (AutomorphicVariationalResolvent.resolvent
      (character χ) (norm_character χ) lam hlam F) =ᵐ[volume]
      fun t => (((lam+(1/4+t^2))⁻¹:ℝ):ℂ)*standardTransform χ hχ F t := by
  filter_upwards [rescale_ae (OriginalChannelPositiveResolvent.transform_resolvent_ae χ hχ lam hlam F)] with t ht
  simpa only [standardTransform,spectralValue_rescale] using ht

include hlam in
lemma integrable_resolvent (F : DomainL2 q) :
    Integrable (fun t => (lam+(1/4+t^2))⁻¹*‖standardTransform χ hχ F t‖^2) volume := by
  simpa only [spectralValue_rescale,standardTransform] using
    (OriginalChannelPositiveResolvent.integrable_density χ hχ lam hlam F).comp_div two_pi_pos.ne'

/-- Every positive original resolvent has the standard-coordinate positive integral formula. -/
theorem integral_resolvent (F : DomainL2 q) :
    inner ℂ F (projection χ hχ (AutomorphicVariationalResolvent.resolvent
      (character χ) (norm_character χ) lam hlam F)) =
      (((2*Real.pi)⁻¹*(∫ t : ℝ, (lam+(1/4+t^2))⁻¹*‖standardTransform χ hχ F t‖^2):ℝ):ℂ) := by
  rw [OriginalChannelPositiveResolvent.integral_resolvent,integral_rescale]
  simp only [spectralValue_rescale,smul_eq_mul,standardTransform]

end DirichletWeylBound.OriginalChannelStandardDensity
