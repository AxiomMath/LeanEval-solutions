module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelLaplacianTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacianResolvent

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalChannelPositiveResolvent
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus
open OriginalChannelProjection OriginalChannelSpectralMeasure
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)
variable (lam : ℝ) (hlam : 0 < lam)

include hlam in
lemma shifted_pos (t : ℝ) : 0 < lam+spectralValue t :=
  add_pos_of_pos_of_nonneg hlam (spectralValue_nonneg t)

/-- Every positive original variational resolvent has its literal channel multiplier. -/
theorem transform_resolvent_ae (F : DomainL2 q) :
    (channelTransform χ hχ (AutomorphicVariationalResolvent.resolvent
      (character χ) (norm_character χ) lam hlam F) : ℝ → ℂ) =ᵐ[volume]
      fun t => (((lam+spectralValue t)⁻¹:ℝ):ℂ)*channelTransform χ hχ F t := by
  let u := AutomorphicLaplacianResolvent.resolventLift (character χ) (norm_character χ) lam hlam F
  have hr := AutomorphicLaplacianResolvent.resolvent_right_inverse
    (character χ) (norm_character χ) lam hlam F
  have he := congrArg (channelTransform χ hχ) hr
  rw [map_add,map_smul] at he
  have ha := OriginalChannelLaplacianTransform.transform_laplacian_ae χ hχ u
  have hadd := Lp.coeFn_add
    (channelTransform χ hχ (AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u))
    ((lam:ℂ) • channelTransform χ hχ u.val)
  rw [he] at hadd
  filter_upwards [ha,hadd,Lp.coeFn_smul (lam:ℂ) (channelTransform χ hχ u.val)] with t ht hs hm
  change channelTransform χ hχ u.val t = _
  have hid : channelTransform χ hχ F t =
      ((lam+spectralValue t:ℝ):ℂ)*channelTransform χ hχ u.val t := by
    rw [hs,Pi.add_apply,hm,Pi.smul_apply,smul_eq_mul,ht]
    push_cast
    ring
  rw [hid,Complex.ofReal_inv,←mul_assoc,inv_mul_cancel₀
    (Complex.ofReal_ne_zero.mpr (shifted_pos lam hlam t).ne'),one_mul]

lemma pointwise_inner (t : ℝ) (z : ℂ) :
    inner ℂ z ((((lam+spectralValue t)⁻¹:ℝ):ℂ)*z) =
      (((lam+spectralValue t)⁻¹*‖z‖^2:ℝ):ℂ) := by
  rw [RCLike.inner_apply]
  calc
    _ = (((lam+spectralValue t)⁻¹:ℝ):ℂ)*(conj z*z) := by ring
    _ = _ := by rw [Complex.conj_mul']; push_cast; ring

include hlam in
/-- The original positive resolvent density is integrable without extra spectral assumptions. -/
theorem integrable_density (F : DomainL2 q) :
    Integrable (fun t => (lam+spectralValue t)⁻¹*‖channelTransform χ hχ F t‖^2) volume := by
  have hi := L2.integrable_inner (𝕜:=ℂ) (channelTransform χ hχ F)
    (channelTransform χ hχ (AutomorphicVariationalResolvent.resolvent
      (character χ) (norm_character χ) lam hlam F))
  have he : (fun t => inner ℂ (channelTransform χ hχ F t)
      (channelTransform χ hχ (AutomorphicVariationalResolvent.resolvent
        (character χ) (norm_character χ) lam hlam F) t)) =ᵐ[volume]
      fun t => (((lam+spectralValue t)⁻¹*‖channelTransform χ hχ F t‖^2:ℝ):ℂ) := by
    filter_upwards [transform_resolvent_ae χ hχ lam hlam F] with t ht
    rw [ht,pointwise_inner]
  exact Complex.reCLM.integrable_comp (hi.congr he)

/-- Exact original projected resolvent pairing for every positive shift. -/
theorem integral_resolvent (F : DomainL2 q) :
    inner ℂ F (projection χ hχ (AutomorphicVariationalResolvent.resolvent
      (character χ) (norm_character χ) lam hlam F)) =
      (((∫ t : ℝ, (lam+spectralValue t)⁻¹*‖channelTransform χ hχ F t‖^2):ℝ):ℂ) := by
  rw [inner_projection,L2.inner_def,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [transform_resolvent_ae χ hχ lam hlam F] with t ht
  rw [ht,pointwise_inner]

lemma re_inner_nonneg (F : DomainL2 q) :
    0 ≤ (inner ℂ F (projection χ hχ (AutomorphicVariationalResolvent.resolvent
      (character χ) (norm_character χ) lam hlam F))).re := by
  rw [integral_resolvent,Complex.ofReal_re]
  exact integral_nonneg (fun t => mul_nonneg (inv_nonneg.mpr (shifted_pos lam hlam t).le) (sq_nonneg _))

end DirichletWeylBound.OriginalChannelPositiveResolvent
