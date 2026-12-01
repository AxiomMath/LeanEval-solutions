module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ModularHeightCutoffDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicProductBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CutoffGreenLimit
open UpperHalfPlane Complex Set Filter MeasureTheory
open CompactEuclideanGreen CompactQuotientGreen ModularHeightCutoff ModularHeightCutoffDifferential
open HyperbolicProductBounds
open scoped Topology ContDiff

lemma integral_cutoff_tendsto (F G : ℍ → ℂ) (μ : Measure ℍ)
    (hF : Continuous F) (hG : Continuous G)
    (hi : Integrable (fun z => star (G z)*F z) μ) :
    Tendsto (fun Y : ℝ => ∫ z, star (G z)*(cutoff Y z*F z) ∂μ) atTop
      (nhds (∫ z, star (G z)*F z ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖star (G z)*F z‖)
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with Y hY
    have hc : Continuous (cutoff Y) := continuous_of_coord (ModularHeightCutoff.smooth (by linarith : 0 < Y)).continuousOn
    exact (hG.star.mul (hc.mul hF)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with Y hY
    exact ae_of_all _ (fun z => by
      calc
        _ = ‖cutoff Y z‖*‖star (G z)*F z‖ := by simp only [norm_mul];ring
        _ ≤ 1*‖star (G z)*F z‖ := mul_le_mul_of_nonneg_right (norm_cutoff_le_one hY z) (norm_nonneg _)
        _ = _ := one_mul _)
  · exact hi.norm
  · exact ae_of_all _ (fun z => tendsto_const_nhds.congr' ((cutoff_eventually_one z).mono (fun Y hY => by dsimp only; rw [hY,one_mul])))

lemma integral_Delta_cutoff_tendsto (F G : ℍ → ℂ) (μ : Measure ℍ)
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) (hG : Continuous G)
    (h0 : Integrable (fun z => star (G z)*F z) μ)
    (hL : Integrable (fun z => star (G z)*Delta F z) μ)
    (h1 : Integrable (fun z => star (G z)*scaledDerivative F 1 z) μ)
    (hI : Integrable (fun z => star (G z)*scaledDerivative F Complex.I z) μ) :
    Tendsto (fun Y : ℝ => ∫ z, star (G z)*Delta (fun w => cutoff Y w*F w) z ∂μ) atTop
      (nhds (∫ z, star (G z)*Delta F z ∂μ)) := by
  obtain ⟨A,B,hA,hB,hb⟩ := uniform_bounds
  let bound : ℍ → ℝ := fun z => B*‖star (G z)*F z‖+‖star (G z)*Delta F z‖+
    2*A*(‖star (G z)*scaledDerivative F 1 z‖+‖star (G z)*scaledDerivative F Complex.I z‖)
  apply tendsto_integral_filter_of_dominated_convergence bound
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with Y hY
    have hf : ContDiffOn ℝ 2 (coord (fun w => cutoff Y w*F w)) CompactPoincareSeries.upper :=
      ((ModularHeightCutoff.smooth (by linarith : 0 < Y)).mul hF).of_le (by simp)
    exact (hG.star.mul (continuous_Delta hf)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with Y hY
    exact ae_of_all _ (fun z => by
      have hd := norm_Delta_mul_le (cutoff Y) F z
        (((ModularHeightCutoff.smooth (by linarith : 0 < Y)).of_le (by simp)).contDiffAt (upper_open.mem_nhds z.im_pos))
        ((hF.of_le (by simp)).contDiffAt (upper_open.mem_nhds z.im_pos)) hA hB (norm_cutoff_le_one hY z)
        (hb Y hY z).2.2 (by
          simpa only [scaledDerivative,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos z.im_pos] using (hb Y hY z).1)
        (by simpa only [scaledDerivative,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos z.im_pos] using (hb Y hY z).2.1)
      calc
        _ = ‖star (G z)‖*‖Delta (fun w => cutoff Y w*F w) z‖ := norm_mul _ _
        _ ≤ ‖star (G z)‖*(B*‖F z‖+‖Delta F z‖+2*A*(‖scaledDerivative F 1 z‖+‖scaledDerivative F Complex.I z‖)) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg _)
        _ = bound z := by dsimp [bound];simp only [norm_mul];ring)
  · exact ((h0.norm.const_mul B).add hL.norm).add ((h1.norm.add hI.norm).const_mul (2*A))
  · exact ae_of_all _ (fun z => tendsto_const_nhds.congr'
      ((eventually_Delta_mul F z).mono (fun Y hY => by dsimp only; rw [hY])))

end DirichletWeylBound.CutoffGreenLimit
