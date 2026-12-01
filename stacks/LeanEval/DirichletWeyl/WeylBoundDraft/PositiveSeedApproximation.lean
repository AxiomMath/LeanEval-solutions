module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveHeightCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveSeedApproximation
open Complex MeasureTheory Set Filter PositiveHeightCutoff
open scoped Topology

/-- Clamp away from zero before applying a merely positive-axis continuous seed. -/
@[expose] def approximation (n : ℕ) (f : ℝ→ℂ) (y : ℝ) : ℂ :=
  (cutoff n y:ℂ)*f (max y (1/radius n))

lemma eq_mul (n : ℕ) (f : ℝ→ℂ) (y : ℝ) :
    approximation n f y=(cutoff n y:ℂ)*f y := by
  by_cases h : cutoff n y=0
  · simp [approximation,h]
  · simp only [approximation,max_eq_left (support_cutoff n h).1]

lemma continuous (n : ℕ) {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0)) :
    Continuous (approximation n f) := by
  have hl : 0<1/radius n := one_div_pos.mpr (radius_pos n)
  have hc : Continuous (fun y : ℝ => f (max y (1/radius n))) :=
    hf.comp_continuous (by fun_prop) (fun y => hl.trans_le (le_max_right _ _))
  exact (Complex.continuous_ofReal.comp (continuous_cutoff n)).mul hc

lemma support (n : ℕ) (f : ℝ→ℂ) :
    Function.support (approximation n f)⊆Icc (1/radius n) (radius n) := by
  intro y hy
  apply support_cutoff n
  intro hz
  exact hy (by simp [eq_mul,hz])

lemma compact (n : ℕ) (f : ℝ→ℂ) : HasCompactSupport (approximation n f) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support n f)

lemma norm_sub_le (n : ℕ) (f : ℝ→ℂ) (y : ℝ) : ‖approximation n f y-f y‖≤‖f y‖ := by
  rw [eq_mul,←sub_one_mul,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (cutoff_le_one n y))]
  apply mul_le_of_le_one_left (norm_nonneg _)
  linarith [cutoff_nonneg n y]

lemma eventually_eq (f : ℝ→ℂ) {y : ℝ} (hy : 0<y) :
    ∀ᶠ n : ℕ in atTop,approximation n f y=f y := by
  filter_upwards [eventually_cutoff_one hy] with n hn
  simp [eq_mul,hn]

/-- Explicit compact positive-height truncations converge in the original vertical energy norm. -/
theorem tendsto_energy {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0))
    (hi : IntegrableOn (fun y:ℝ => ‖f y‖^2/y^2) (Ioi 0)) :
    Tendsto (fun n : ℕ => ∫y:ℝ in Ioi 0,‖approximation n f y-f y‖^2/y^2) atTop (𝓝 0) := by
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun y:ℝ => ‖approximation n f y-f y‖^2/y^2) (volume.restrict (Ioi 0)) := by
    exact ((((continuous n hf).continuousOn.sub hf).norm.pow 2).div
      (by fun_prop) (fun y hy => pow_ne_zero _ (ne_of_gt hy))).aestronglyMeasurable measurableSet_Ioi
  have hb (n : ℕ) : ∀ᵐ y:ℝ ∂volume.restrict (Ioi 0),
      ‖‖approximation n f y-f y‖^2/y^2‖≤‖f y‖^2/y^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le n f y) 2) (sq_nonneg y)
  have ht : ∀ᵐ y:ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n : ℕ => ‖approximation n f y-f y‖^2/y^2) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_eq f hy] with n hn
    simp [hn]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun y:ℝ => ‖f y‖^2/y^2) hm hi hb ht

end DirichletWeylBound.PositiveSeedApproximation
