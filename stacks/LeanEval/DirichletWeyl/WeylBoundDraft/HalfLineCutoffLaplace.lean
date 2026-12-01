module
public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfLineLaplace
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveHeightCutoff

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HalfLineCutoffLaplace
open Complex MeasureTheory Filter HalfLineL2Damping PositiveHeightCutoff
open scoped Topology ComplexConjugate

/-- Actual compact-height cutoffs recover the absolutely convergent Laplace integral of any upper-supported L² profile. -/
theorem tendsto_integral (R : ℝ) (F : H) (hF : ∀ᵐ r ∂volume, R<r → F r=0)
    {z : ℂ} (hz : 0<z.re) :
    Tendsto (fun N => ∫ r : ℝ, (cutoff N (Real.exp r):ℂ)*Complex.exp (z*(r:ℂ))*conj (F r))
      atTop (𝓝 (∫ r : ℝ, Complex.exp (z*(r:ℂ))*conj (F r))) := by
  have hi := HalfLineLaplace.integrable_exponential R hz F hF
  apply tendsto_integral_of_dominated_convergence (fun r : ℝ => ‖Complex.exp (z*(r:ℂ))*conj (F r)‖)
  · intro N
    apply AEStronglyMeasurable.mul
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact Complex.continuous_ofReal.comp ((continuous_cutoff N).comp Real.continuous_exp)
      · fun_prop
    · exact (Lp.aestronglyMeasurable F).star
  · exact hi.norm
  · intro N
    exact ae_of_all _ (fun r => by
      rw [mul_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cutoff_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _ _))
  · exact ae_of_all _ (fun r => tendsto_const_nhds.congr'
      ((eventually_cutoff_one (Real.exp_pos r)).mono (fun N hN => by simp [hN])))

end DirichletWeylBound.HalfLineCutoffLaplace
