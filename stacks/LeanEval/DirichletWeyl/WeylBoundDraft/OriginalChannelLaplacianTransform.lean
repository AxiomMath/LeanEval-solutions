module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelReducing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalChannelLaplacianTransform
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus
open OriginalChannelProjection OriginalChannelSpectralMeasure
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

lemma shifted_pos (t : ℝ) : 0 < 1+spectralValue t :=
  add_pos_of_pos_of_nonneg zero_lt_one (spectralValue_nonneg t)

lemma solve_coefficient (t : ℝ) (a b : ℂ)
    (h : b=(((1+spectralValue t)⁻¹:ℝ):ℂ)*(a+b)) : a=(spectralValue t:ℂ)*b := by
  have hn : ((1+spectralValue t:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (shifted_pos t).ne'
  have hh := congrArg (fun z : ℂ => ((1+spectralValue t:ℝ):ℂ)*z) h
  rw [Complex.ofReal_inv,←mul_assoc,mul_inv_cancel₀ hn,one_mul] at hh
  calc
    a = ((1+spectralValue t:ℝ):ℂ)*b-b := eq_sub_of_add_eq hh.symm
    _ = (spectralValue t:ℂ)*b := by push_cast; ring

/-- The actual original unbounded Laplacian is diagonalized by the genuine channel transform
on its full original operator domain. -/
theorem transform_laplacian_ae
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) :
    (channelTransform χ hχ (AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u) : ℝ→ℂ)
      =ᵐ[volume] fun t => (spectralValue t:ℂ)*channelTransform χ hχ u.val t := by
  let A := AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
  have hr := ResolventOperator.inverse_identity
    (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ))
    (AutomorphicLaplacian.base_injective (character χ) (norm_character χ)) u
  change AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) (A u+u.val)=u.val at hr
  have hm := OriginalChannelReducing.transform_resolvent_ae χ hχ (A u+u.val)
  rw [hr,map_add] at hm
  filter_upwards [hm,Lp.coeFn_add (channelTransform χ hχ (A u)) (channelTransform χ hχ u.val)]
    with t ht hadd
  rw [hadd,Pi.add_apply] at ht
  exact solve_coefficient t _ _ ht

/-- Unbounded spectral multiplication is truly L² for every original domain vector. -/
theorem memLp_spectral_product
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) :
    MemLp (fun t => (spectralValue t:ℂ)*channelTransform χ hχ u.val t) 2 volume :=
  MemLp.ae_eq (transform_laplacian_ae χ hχ u)
    (Lp.memLp (channelTransform χ hχ (AutomorphicLaplacian.laplacian (character χ)
      (norm_character χ) u)))

end DirichletWeylBound.OriginalChannelLaplacianTransform
