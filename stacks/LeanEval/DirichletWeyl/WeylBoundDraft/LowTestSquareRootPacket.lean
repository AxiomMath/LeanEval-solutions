module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowTestPacketCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralTest

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LowTestSquareRootPacket
open MeasureTheory Set Complex

/-- Exact original low-test factorization, with the Gamma reflection constants fully evaluated. -/
theorem normalization (T t : ℝ) :
    Real.cosh (Real.pi*t)*‖packet T (t:ℂ)‖^2=(SpectralTest.lowTest T (t:ℂ)).re := by
  rw [norm_real_sq,SpectralTest.lowTest_real,ofReal_re]
  have hc := (Real.cosh_pos (Real.pi*t)).ne'
  field_simp

lemma norm_normalization (T t : ℝ) :
    Real.cosh (Real.pi*t)*‖packet T (t:ℂ)‖^2=‖SpectralTest.lowTest T (t:ℂ)‖ := by
  rw [normalization,SpectralTest.norm_lowTest_real,SpectralTest.lowTest_real,ofReal_re]

/-- Genuine whole-line square integrability with the original KL spectral weight. -/
theorem integrable_spectral_weight {T : ℝ} (hT : 1≤T) :
    Integrable (fun t : ℝ => ‖packet T (t:ℂ)‖^2*t*Real.sinh (Real.pi*t)) := by
  have hc := continuous_real T
  apply (SpectralTest.integrable_lowTest_weighted hT 1).mono'
  · exact (by fun_prop : Continuous (fun t : ℝ => ‖packet T (t:ℂ)‖^2*t*Real.sinh (Real.pi*t))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    simp only [pow_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖packet T (t:ℂ)‖)]
    calc
      _ ≤ ‖packet T (t:ℂ)‖^2*|t| *Real.cosh (Real.pi*t) := by
        gcongr
        nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi*t),sq_abs (Real.sinh (Real.pi*t)),
          Real.cosh_pos (Real.pi*t),abs_nonneg (Real.sinh (Real.pi*t))]
      _ = _ := by rw [←norm_normalization]; ring

lemma integrableOn_spectral_weight {T : ℝ} (hT : 1≤T) :
    IntegrableOn (fun t : ℝ => ‖packet T (t:ℂ)‖^2*t*Real.sinh (Real.pi*t)) (Ioi 0) :=
  (integrable_spectral_weight hT).integrableOn

end DirichletWeylBound.LowTestSquareRootPacket
