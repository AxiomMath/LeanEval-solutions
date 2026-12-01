module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierRescale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.DyadicInverseScale
open DyadicPoisson DyadicRescale DyadicFourierRescale CoupledPoissonWeight
open scoped ContDiff

def inversePi (n : DyadicSeries.Scale) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.toSpanSingleton ℝ (scales n i)⁻¹).comp
    (ContinuousLinearMap.proj i))

def inverse (n : DyadicSeries.Scale) : Space →L[ℝ] Space :=
  coordinates.symm.toContinuousLinearMap.comp ((inversePi n).comp coordinates.toContinuousLinearMap)

lemma inverse_apply (n : DyadicSeries.Scale) (x : Space) (i : Fin 3) :
    inverse n x i = x i / scales n i := rfl

lemma scale_inverse (n : DyadicSeries.Scale) (x : Space) : scale n (inverse n x) = x := by
  ext i
  simp only [scale_apply,inverse_apply]
  field_simp [(scales_pos n i).ne']

lemma inverse_scale (n : DyadicSeries.Scale) (x : Space) : inverse n (scale n x) = x := by
  ext i
  simp only [scale_apply,inverse_apply]
  field_simp [(scales_pos n i).ne']

lemma norm_inverse (n : DyadicSeries.Scale) : ‖inverse n‖ ≤ 1 := by
  apply (inverse n).opNorm_le_bound (by norm_num)
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [inverse_apply,div_pow]
  apply div_le_self (sq_nonneg _)
  exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

lemma derivative_comp_bound {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    (n : DyadicSeries.Scale) (x : Space) :
    ‖iteratedFDeriv ℝ k (f ∘ inverse n) x‖ ≤ ‖iteratedFDeriv ℝ k f (inverse n x)‖ := by
  rw [(inverse n).iteratedFDeriv_comp_right hf x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_inverse n))

end DirichletWeylBound.DyadicInverseScale
