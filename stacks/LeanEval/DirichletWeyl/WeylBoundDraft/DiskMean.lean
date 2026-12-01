module

public import LeanEval.DirichletWeyl.WeylBoundDraft.Submean
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

open Complex Metric Set MeasureTheory
open scoped Topology

namespace Submission.AnalyticBasics

lemma polarCoord_symm_add_eq_circleMap (c : ℂ) (p : ℝ × ℝ) :
    Complex.polarCoord.symm p + c = circleMap c p.1 p.2 := by
  apply Complex.ext <;> simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I] <;> ring

/-- Polar coordinates on a disk, before applying Fubini. -/
theorem integral_ball_eq_polar (f : ℂ → ℝ) (c : ℂ) (R : ℝ) :
    (∫ z in ball c R, f z) =
      ∫ p in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f (circleMap c p.1 p.2) := by
  rw [← integral_indicator measurableSet_ball,
    ← integral_add_right_eq_self ((ball c R).indicator f) c,
    ← Complex.integral_comp_polarCoord_symm]
  have hset : _root_.polarCoord.target ∩ {p : ℝ × ℝ | p.1 < R} =
      Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_ofPred_eq]
    tauto
  rw [← hset, ← setIntegral_indicator (measurableSet_lt measurable_fst measurable_const)]
  apply setIntegral_congr_fun (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have hp0 : 0 < p.1 := hp.1
  have hmem : Complex.polarCoord.symm p + c ∈ ball c R ↔ p.1 < R := by
    simp [mem_ball, dist_eq_norm, abs_of_pos hp0]
  dsimp only
  by_cases hpR : p.1 < R
  · rw [indicator_of_mem (hmem.mpr hpR), indicator_of_mem (show p ∈ {a : ℝ × ℝ | a.1 < R} from hpR), smul_eq_mul,
      polarCoord_symm_add_eq_circleMap]
  · rw [indicator_of_notMem (hmem.not.mpr hpR), indicator_of_notMem (show p ∉ {a : ℝ × ℝ | a.1 < R} from hpR), smul_zero]

lemma angular_integral_eq_circleAverage (f : ℂ → ℝ) (c : ℂ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (circleMap c r θ)) =
      (2 * Real.pi) * Real.circleAverage f c r := by
  have hp : Function.Periodic (fun θ ↦ f (circleMap c r θ)) (2 * Real.pi) :=
    (periodic_circleMap c r).comp f
  have h := hp.intervalIntegral_add_eq (-Real.pi) 0
  have hpi : -Real.pi ≤ Real.pi := neg_le_self Real.pi_pos.le
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi, h,
    Real.circleAverage_def, smul_eq_mul]
  field_simp

lemma polar_integrableOn {f : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hf : ContinuousOn f (closedBall c R)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * f (circleMap c p.1 p.2))
      (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * f (circleMap c p.1 p.2))
      (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) := by
    refine continuous_fst.continuousOn.mul (hf.comp ?_ ?_)
    · have : Continuous (fun p : ℝ × ℝ ↦ circleMap c p.1 p.2) := by
        unfold circleMap
        fun_prop
      exact this.continuousOn
    · intro p hp
      have hm := circleMap_mem_sphere' c p.1 p.2
      rw [mem_sphere, abs_of_nonneg hp.1.1] at hm
      exact hm.le.trans hp.1.2
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- The disk integral as radial integration of the circle averages. -/
theorem integral_ball_eq_circleAverage {f : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (closedBall c R)) :
    (∫ z in ball c R, f z) =
      ∫ r in 0..R, (2 * Real.pi) * r * Real.circleAverage f c r := by
  rw [integral_ball_eq_polar]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [setIntegral_prod _ (polar_integrableOn hf)]
  simp_rw [integral_const_mul, angular_integral_eq_circleAverage]
  rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
  congr 1
  funext r
  ring

/-- Area submean bound for every natural power of the norm. -/
theorem norm_pow_le_disk_integral {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball c R)) (n : ℕ) :
    Real.pi * R ^ 2 * ‖f c‖ ^ n ≤ ∫ z in ball c R, ‖f z‖ ^ n := by
  have hfc : ContinuousOn (fun z ↦ ‖f z‖ ^ n) (closedBall c R) := by
    have h := hf.2.norm.pow n
    rwa [closure_ball c hR.ne'] at h
  rw [integral_ball_eq_circleAverage hR.le hfc]
  have hca : ContinuousOn (Real.circleAverage (fun z ↦ ‖f z‖ ^ n) c) (Icc 0 R) := by
    apply Real.ContinuousOn.circleAverage
    · apply hfc.mono
      intro z hz
      simpa only [mem_closedBall, dist_eq_norm] using hz.2
    · intro r hr
      exact hr.1
  have hw : ContinuousOn
      (fun r ↦ (2 * Real.pi) * r * Real.circleAverage (fun z ↦ ‖f z‖ ^ n) c r)
      (Icc 0 R) := (continuous_const.mul continuous_id).continuousOn.mul hca
  have hle : (∫ r in 0..R, (2 * Real.pi) * r * ‖f c‖ ^ n) ≤
      ∫ r in 0..R, (2 * Real.pi) * r * Real.circleAverage (fun z ↦ ‖f z‖ ^ n) c r := by
    apply intervalIntegral.integral_mono_on hR.le
    · exact (by fun_prop : Continuous (fun r : ℝ ↦ (2 * Real.pi) * r * ‖f c‖ ^ n)).intervalIntegrable _ _
    · exact hw.intervalIntegrable_of_Icc hR.le
    · intro r hr
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hr.1)
      apply norm_pow_le_circleAverage
      rw [abs_of_nonneg hr.1]
      exact hf.mono (ball_subset_ball hr.2)
  convert hle using 1
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  norm_num
  left
  ring

end Submission.AnalyticBasics
