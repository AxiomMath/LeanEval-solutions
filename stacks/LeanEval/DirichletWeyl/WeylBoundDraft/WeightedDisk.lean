module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DiskMean
public import Mathlib.Analysis.Complex.MeanValue

set_option maxSynthPendingDepth 3

@[expose] public section

open Complex Metric Set MeasureTheory
open scoped Topology

namespace Submission.AnalyticBasics

/-- A quantitative Cauchy mean estimate away from the boundary. -/
lemma norm_sq_le_four_circleAverage {g : ℂ → ℂ} {r : ℝ} {w : ℂ}
    (hr : 0 < r) (hg : DiffContOnCl ℂ g (ball 0 r)) (hw : ‖w‖ ≤ 3 * r / 4) :
    ‖g w‖ ^ 2 ≤ 4 * Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r := by
  have hwlt : ‖w‖ < r := by linarith
  have hwr : w ∈ ball (0 : ℂ) |r| := by simpa [abs_of_pos hr] using hwlt
  have hg2 : DiffContOnCl ℂ (fun z ↦ g z ^ 2) (ball 0 |r|) := by
    simpa [abs_of_pos hr] using (show DiffContOnCl ℂ (fun z ↦ g z ^ 2) (ball 0 r) from
      ⟨hg.1.pow 2, hg.2.pow 2⟩)
  have hgc : ContinuousOn g (sphere 0 |r|) := by
    have hc := hg.2
    rw [closure_ball _ hr.ne'] at hc
    exact hc.mono (by rw [abs_of_pos hr]; exact sphere_subset_closedBall)
  have hne : ∀ z ∈ sphere (0 : ℂ) |r|, z - w ≠ 0 := by
    intro z hz h
    have hz' : ‖z‖ = r := by simpa [abs_of_pos hr] using hz
    have hzw : z = w := sub_eq_zero.mp h
    rw [hzw] at hz'
    linarith
  have hk : ContinuousOn (fun z : ℂ ↦ z / (z - w) * g z ^ 2) (sphere 0 |r|) :=
    (continuous_id.continuousOn.div (continuous_id.sub continuous_const).continuousOn hne).mul (hgc.pow 2)
  calc
    ‖g w‖ ^ 2 = ‖g w ^ 2‖ := (norm_pow _ _).symm
    _ = ‖Real.circleAverage (fun z ↦ z / (z - w) * g z ^ 2) 0 r‖ := by
      simpa only [sub_zero, smul_eq_mul] using congrArg norm (hg2.circleAverage_smul_div hwr).symm
    _ ≤ Real.circleAverage (fun z ↦ ‖z / (z - w) * g z ^ 2‖) 0 r := norm_circleAverage_le _ _ _
    _ ≤ Real.circleAverage (fun z ↦ 4 * ‖g z‖ ^ 2) 0 r := by
      apply Real.circleAverage_mono hk.norm.circleIntegrable'
        ((continuous_const.continuousOn.mul (hgc.norm.pow 2)).circleIntegrable')
      intro z hz
      have hz' : ‖z‖ = r := by simpa [abs_of_pos hr] using hz
      have hd : r / 4 ≤ ‖z - w‖ := by
        have h := norm_sub_norm_le z w
        rw [hz'] at h
        linarith
      have hdpos : 0 < ‖z - w‖ := lt_of_lt_of_le (by positivity) hd
      have hquot : ‖z / (z - w)‖ ≤ 4 := by
        rw [norm_div, hz', div_le_iff₀ hdpos]
        linarith
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right hquot (sq_nonneg _)
    _ = 4 * Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r := by
      simpa only [smul_eq_mul] using Real.circleAverage_fun_smul
        (f := fun z ↦ ‖g z‖ ^ 2) (a := (4 : ℝ)) (c := 0) (R := r)

lemma circleAverage_norm_mul_sq {g : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    Real.circleAverage (fun z ↦ ‖z * g z‖ ^ 2) 0 r =
      r ^ 2 * Real.circleAverage (fun z ↦ ‖g z‖ ^ 2) 0 r := by
  calc
    _ = Real.circleAverage (fun z ↦ r ^ 2 * ‖g z‖ ^ 2) 0 r := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hz' : ‖z‖ = r := by simpa [abs_of_nonneg hr] using hz
      dsimp only
      rw [norm_mul, mul_pow, hz']
    _ = _ := by
      simpa only [smul_eq_mul] using Real.circleAverage_fun_smul
        (f := fun z ↦ ‖g z‖ ^ 2) (a := r ^ 2) (c := 0) (R := r)

lemma outer_circle_weighted_bound {g : ℂ → ℂ} {R r : ℝ} {w : ℂ}
    (hR : 0 < R) (hg : DiffContOnCl ℂ g (ball 0 R)) (hw : ‖w‖ ≤ R / 2)
    (hr : r ∈ Icc (3 * R / 4) R) :
    R ^ 2 * ‖g w‖ ^ 2 ≤ 8 * Real.circleAverage (fun z ↦ ‖z * g z‖ ^ 2) 0 r := by
  have hrpos : 0 < r := by linarith [hr.1]
  have hwr : ‖w‖ ≤ 3 * r / 4 := by linarith [hr.1]
  have h := norm_sq_le_four_circleAverage hrpos (hg.mono (ball_subset_ball hr.2)) hwr
  have hm := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  rw [circleAverage_norm_mul_sq hrpos.le]
  have hsq : R ^ 2 ≤ 2 * r ^ 2 := by nlinarith [hr.1]
  have hsqmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖g w‖)
  nlinarith

/-- Weighted evaluation on the half disk, with a universal constant. -/
theorem weighted_disk_evaluation {g : ℂ → ℂ} {R : ℝ} {w : ℂ}
    (hR : 0 < R) (hg : DiffContOnCl ℂ g (ball 0 R)) (hw : ‖w‖ ≤ R / 2) :
    R ^ 4 * ‖g w‖ ^ 2 ≤ (128 / Real.pi) * ∫ z in ball 0 R, ‖z * g z‖ ^ 2 := by
  let A : ℝ → ℝ := fun r ↦ (2 * Real.pi) * r *
    Real.circleAverage (fun z ↦ ‖z * g z‖ ^ 2) 0 r
  have hgc : ContinuousOn g (closedBall 0 R) := by
    simpa only [closure_ball _ hR.ne'] using hg.2
  have hfc : ContinuousOn (fun z ↦ ‖z * g z‖ ^ 2) (closedBall 0 R) :=
    (continuous_id.continuousOn.mul hgc).norm.pow 2
  have hca : ContinuousOn (Real.circleAverage (fun z ↦ ‖z * g z‖ ^ 2) 0) (Icc 0 R) := by
    apply Real.ContinuousOn.circleAverage
    · apply hfc.mono
      intro z hz
      simpa only [mem_closedBall, dist_eq_norm] using hz.2
    · intro r hr
      exact hr.1
  have hAc : ContinuousOn A (Icc 0 R) :=
    (continuous_const.mul continuous_id).continuousOn.mul hca
  have hAi : IntervalIntegrable A volume 0 R := hAc.intervalIntegrable_of_Icc hR.le
  have hlo : 0 ≤ 3 * R / 4 := by positivity
  have hlor : 3 * R / 4 ≤ R := by linarith
  have hAia : IntervalIntegrable A volume (3 * R / 4) R :=
    (hAc.mono (Icc_subset_Icc hlo le_rfl)).intervalIntegrable_of_Icc hlor
  have hmass : (∫ r in 3 * R / 4..R, A r) ≤ ∫ z in ball 0 R, ‖z * g z‖ ^ 2 := by
    rw [integral_ball_eq_circleAverage hR.le hfc]
    apply intervalIntegral.integral_mono_interval hlo hlor le_rfl _ hAi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg (mul_nonneg (by positivity) hr.1.le)
      (Real.circleAverage_nonneg_of_nonneg (fun _ _ ↦ sq_nonneg _))
  have hbound : (∫ r in 3 * R / 4..R, (2 * Real.pi) * r * (R ^ 2 * ‖g w‖ ^ 2)) ≤
      8 * ∫ r in 3 * R / 4..R, A r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlor
    · exact (by fun_prop : Continuous (fun r : ℝ ↦ (2 * Real.pi) * r * (R ^ 2 * ‖g w‖ ^ 2))).intervalIntegrable _ _
    · exact hAia.const_mul 8
    · intro r hr
      have h := mul_le_mul_of_nonneg_left (outer_circle_weighted_bound hR hg hw hr)
        (show 0 ≤ (2 * Real.pi) * r from mul_nonneg (by positivity) (hlo.trans hr.1))
      dsimp [A]
      nlinarith
  have heval : (∫ r in 3 * R / 4..R, (2 * Real.pi) * r * (R ^ 2 * ‖g w‖ ^ 2)) =
      (7 * Real.pi / 16) * R ^ 4 * ‖g w‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [heval] at hbound
  have hnonneg : 0 ≤ Real.pi * R ^ 4 * ‖g w‖ ^ 2 := by positivity
  have hmain : Real.pi * (R ^ 4 * ‖g w‖ ^ 2) ≤
      128 * ∫ z in ball 0 R, ‖z * g z‖ ^ 2 := by nlinarith
  rw [mul_comm Real.pi] at hmain
  apply (le_div_iff₀ Real.pi_pos).2 at hmain
  calc _ ≤ _ := hmain
    _ = _ := by ring

theorem exists_weighted_disk_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ) (_hR : 0 < R) (g : ℂ → ℂ) (_hg : DiffContOnCl ℂ g (ball 0 R))
      (w : ℂ) (_hw : ‖w‖ ≤ R / 2),
      R ^ 4 * ‖g w‖ ^ 2 ≤ C * ∫ z in ball 0 R, ‖z * g z‖ ^ 2 := by
  refine ⟨128 / Real.pi, by positivity, ?_⟩
  intro R hR g hg w hw
  exact weighted_disk_evaluation hR hg hw

end Submission.AnalyticBasics
