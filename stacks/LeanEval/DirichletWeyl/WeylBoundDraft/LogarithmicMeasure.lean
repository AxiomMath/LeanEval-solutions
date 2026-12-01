module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LogarithmicMeasure
open MeasureTheory Set Real

/-- The actual exponential Jacobian pushes forward to Lebesgue measure on the positive axis. -/
theorem map_exp :
    Measure.map Real.exp ((volume : Measure ℝ).withDensity
      (fun r => ENNReal.ofReal (Real.exp r))) = volume.restrict (Ioi 0) := by
  simpa [ContinuousLinearMap.det_toSpanSingleton, abs_of_pos (Real.exp_pos _),
    Set.image_univ, Real.range_exp] using
    (map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure ℝ)
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
      (fun r _ => (Real.hasDerivAt_exp r).hasDerivWithinAt.hasFDerivWithinAt)
      Real.exp_injective.injOn)

/-- The logarithm sends positive-axis Lebesgue measure to the true exponential density. -/
theorem map_log :
    Measure.map Real.log (volume.restrict (Ioi (0:ℝ))) =
      (volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (Real.exp r)) := by
  rw [← map_exp, Measure.map_map Real.measurable_log Real.measurable_exp]
  simp [Function.comp_def]

/-- Exponential composition respects genuine almost-everywhere equivalence. -/
theorem quasi_exp :
    MeasureTheory.QuasiMeasurePreserving Real.exp volume (volume.restrict (Ioi 0)) := by
  have h : MeasureTheory.QuasiMeasurePreserving Real.exp
      ((volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (Real.exp r)))
      (volume.restrict (Ioi 0)) := ⟨Real.measurable_exp, map_exp.absolutelyContinuous⟩
  exact h.mono_left (withDensity_absolutelyContinuous'
    (Real.measurable_exp.ennreal_ofReal.aemeasurable)
    (Filter.Eventually.of_forall fun r => (ENNReal.ofReal_pos.mpr (Real.exp_pos r)).ne'))

/-- Logarithmic composition respects genuine almost-everywhere equivalence. -/
theorem quasi_log :
    MeasureTheory.QuasiMeasurePreserving Real.log (volume.restrict (Ioi (0:ℝ))) volume := by
  refine ⟨Real.measurable_log, ?_⟩
  rw [map_log]
  exact withDensity_absolutelyContinuous _ _

end DirichletWeylBound.LogarithmicMeasure
