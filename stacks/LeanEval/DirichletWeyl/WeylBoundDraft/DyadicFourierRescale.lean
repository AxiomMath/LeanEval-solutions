module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicRescale
public import Mathlib.MeasureTheory.Function.Jacobian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.DyadicFourierRescale

open Complex MeasureTheory Set CoupledPoissonWeight DyadicPoisson NormalizedMinusEstimate DyadicRescale
open scoped ContDiff FourierTransform RealInnerProductSpace

def coordinates : Space ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)

def scalePi (n : DyadicSeries.Scale) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.toSpanSingleton ℝ (scales n i)).comp
    (ContinuousLinearMap.proj i))

def scaleMap (n : DyadicSeries.Scale) : Space →L[ℝ] Space :=
  coordinates.symm.toContinuousLinearMap.comp ((scalePi n).comp coordinates.toContinuousLinearMap)

theorem scaleMap_apply (n : DyadicSeries.Scale) (u : Space) : scaleMap n u = scale n u := by
  ext i
  change u i*scales n i=scales n i*u i
  ring

theorem det_scaleMap (n : DyadicSeries.Scale) : (scaleMap n).det = volumeScale n := by
  have h := LinearMap.det_conj (scalePi n).toLinearMap coordinates.symm.toLinearEquiv
  change (scaleMap n).det = (scalePi n).det at h
  rw [h,scalePi,ContinuousLinearMap.det_pi]
  simp only [ContinuousLinearMap.det_toSpanSingleton,Fin.prod_univ_three,volumeScale]

theorem scale_injective (n : DyadicSeries.Scale) : Function.Injective (scale n) := by
  intro u v h
  ext i
  have he := congrArg (fun x : Space => x i) h
  exact mul_left_cancel₀ (scales_pos n i).ne' he

theorem scale_surjective (n : DyadicSeries.Scale) : Function.Surjective (scale n) := by
  intro x
  refine ⟨WithLp.toLp 2 (fun i => x i/scales n i),?_⟩
  ext i
  change scales n i*(x i/scales n i)=x i
  field_simp [(scales_pos n i).ne']

/-- Actual Euclidean-volume scaling, valid for the totalized Bochner integral. -/
theorem integral_scale (n : DyadicSeries.Scale) (f : Space → ℂ) :
    (∫ x : Space, f x) = (volumeScale n : ℂ) * ∫ u : Space, f (scale n u) := by
  have hd (u : Space) : HasFDerivAt (scale n) (scaleMap n) u := by
    have heq : (scaleMap n : Space → Space) = scale n := funext (scaleMap_apply n)
    rw [← heq]
    exact (scaleMap n).hasFDerivAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun u (_ : u ∈ (univ : Set Space)) => (hd u).hasFDerivWithinAt)
    (scale_injective n).injOn f
  change (∫ x in scale n '' univ, f x) = ∫ u in univ, |(scaleMap n).det| • f (scale n u) at he
  rw [image_univ,(scale_surjective n).range_eq] at he
  simpa only [Measure.restrict_univ,det_scaleMap,abs_of_pos (volumeScale_pos n),
    integral_smul,Complex.real_smul,integral_const_mul] using he

theorem inner_scale (n : DyadicSeries.Scale) (u ξ : Space) : ⟪scale n u,ξ⟫ = ⟪u,scale n ξ⟫ := by
  simp only [PiLp.inner_apply,scale_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [RCLike.inner_apply,conj_trivial]
  ring

/-- Exact anisotropic Fourier scaling, retaining every dyadic frequency and the volume factor. -/
theorem fourier_scale (n : DyadicSeries.Scale) (f : Space → ℂ) (ξ : Space) :
    𝓕 f ξ = (volumeScale n : ℂ) * 𝓕 (fun u => f (scale n u)) (scale n ξ) := by
  rw [Real.fourier_eq',Real.fourier_eq',integral_scale n]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by dsimp only; rw [inner_scale]

theorem fourier_const_smul (a : ℂ) (f : Space → ℂ) (ξ : Space) :
    𝓕 (fun u => a • f u) ξ = a • 𝓕 f ξ := by
  simp only [Real.fourier_eq',smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by dsimp only; ring

/-- Removing the actual cubic normalization leaves a square-root-volume Fourier factor. -/
theorem fourier_normalized_minus {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (ξ : Space) :
    𝓕 (NormalizedDyadicWeight.minus χ T d c n) ξ = (Real.sqrt (volumeScale n) : ℂ) *
      𝓕 (fun u : Space => (profile u : ℂ) *
        CoupledMinusDecay.transform χ T (firstScale q n*u 0) (secondScale q d n*(u 1*u 2))
          (4*Real.pi*argumentScale n c*Real.sqrt (u 0*u 1*u 2))) (scale n ξ) := by
  rw [fourier_scale n]
  simp_rw [normalized_minus_scale,Complex.ofReal_div,div_eq_mul_inv]
  have he : (fun u : Space => (profile u : ℂ) * (Real.sqrt (volumeScale n) : ℂ)⁻¹ *
      CoupledMinusDecay.transform χ T (firstScale q n*u 0) (secondScale q d n*(u 1*u 2))
        (4*Real.pi*argumentScale n c*Real.sqrt (u 0*u 1*u 2))) =
      fun u : Space => (Real.sqrt (volumeScale n) : ℂ)⁻¹ • ((profile u : ℂ) *
        CoupledMinusDecay.transform χ T (firstScale q n*u 0) (secondScale q d n*(u 1*u 2))
          (4*Real.pi*argumentScale n c*Real.sqrt (u 0*u 1*u 2))) := by
    funext u
    simp only [smul_eq_mul]
    ring
  rw [he,fourier_const_smul]
  simp only [smul_eq_mul]
  have hs : (volumeScale n : ℂ) = (Real.sqrt (volumeScale n) : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt (volumeScale_pos n).le).symm
  have hn : (Real.sqrt (volumeScale n) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (volumeScale_pos n)).ne'
  rw [hs]
  field_simp

end DirichletWeylBound.DyadicFourierRescale
