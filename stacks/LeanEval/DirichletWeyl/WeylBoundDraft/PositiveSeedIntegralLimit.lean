module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveSeedApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveSeedIntegralLimit
open Complex MeasureTheory Set Filter PositiveSeedApproximation PositiveHeightCutoff
open scoped Topology

lemma norm_le (n : ℕ) (f : ℝ→ℂ) (y : ℝ) : ‖approximation n f y‖≤‖f y‖ := by
  rw [eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cutoff_nonneg n y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one n y)

/-- Any absolutely integrable vertical pairing is preserved in the compact cutoff limit. -/
theorem tendsto_pair {f g : ℝ→ℂ}
    (hi : IntegrableOn (fun y => f y*g y) (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫y in Ioi (0:ℝ),approximation n f y*g y) atTop
      (𝓝 (∫y in Ioi (0:ℝ),f y*g y)) := by
  have he (n : ℕ) : (fun y => approximation n f y*g y) =
      (fun y => (cutoff n y:ℂ)*(f y*g y)) := by
    funext y
    rw [eq_mul,mul_assoc]
  have hm (n : ℕ) : AEStronglyMeasurable (fun y => approximation n f y*g y)
      (volume.restrict (Ioi 0)) := by
    rw [he]
    exact ((Complex.continuous_ofReal.comp (continuous_cutoff n)).aestronglyMeasurable).mul hi.aestronglyMeasurable
  apply tendsto_integral_of_dominated_convergence (fun y => ‖f y*g y‖) hm hi.norm
  · intro n
    exact Eventually.of_forall (fun y => by
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_le n f y) (norm_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_eq f hy] with n hn
    rw [hn]

/-- Compact truncation also preserves the actual positive-height diagonal mass. -/
theorem tendsto_mass {f : ℝ→ℂ}
    (hi : IntegrableOn (fun y:ℝ => ‖f y‖^2/y^2) (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫y:ℝ in Ioi 0,‖approximation n f y‖^2/y^2) atTop
      (𝓝 (∫y:ℝ in Ioi 0,‖f y‖^2/y^2)) := by
  have he (n : ℕ) : (fun y:ℝ => ‖approximation n f y‖^2/y^2)=
      (fun y:ℝ => cutoff n y^2*(‖f y‖^2/y^2)) := by
    funext y
    rw [eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cutoff_nonneg n y),mul_pow]
    ring
  have hm (n : ℕ) : AEStronglyMeasurable (fun y:ℝ => ‖approximation n f y‖^2/y^2)
      (volume.restrict (Ioi 0)) := by
    rw [he]
    exact ((continuous_cutoff n).pow 2).aestronglyMeasurable.mul hi.aestronglyMeasurable
  apply tendsto_integral_of_dominated_convergence (fun y:ℝ => ‖f y‖^2/y^2) hm hi
  · intro n
    exact Eventually.of_forall (fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le n f y) 2) (sq_nonneg y))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_eq f hy] with n hn
    rw [hn]

end DirichletWeylBound.PositiveSeedIntegralLimit
