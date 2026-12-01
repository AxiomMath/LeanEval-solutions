module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LinearVolterraSolution

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LegendreFirstOrderSystem
open Complex
open scoped ContDiff

/-- The genuine real-linear first-order Legendre field. -/
def field (L s : ℝ) : (ℂ × ℂ)→L[ℝ](ℂ × ℂ) :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).prod 0+
    (-(L/(1+s^2))) • (0 : (ℂ × ℂ)→L[ℝ]ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)+
    (-(2*s/(1+s^2))) • (0 : (ℂ × ℂ)→L[ℝ]ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)

lemma apply_field (L s : ℝ) (v : ℂ × ℂ) :
    field L s v=(v.2,(-(L/(1+s^2))) • v.1+(-(2*s/(1+s^2))) • v.2) := by
  simp [field]

lemma smooth_field (L : ℝ) : ContDiff ℝ ∞ (field L) := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ=>1+s^2) := by fun_prop
  have hn (s : ℝ) : (1+s^2)≠0 := by positivity
  have h1 : ContDiff ℝ ∞ (fun s : ℝ=> -(L/(1+s^2))) :=
    (contDiff_const.div hc hn).neg
  have h2 : ContDiff ℝ ∞ (fun s : ℝ=> -(2*s/(1+s^2))) :=
    ((contDiff_const.mul contDiff_id).div hc hn).neg
  exact (contDiff_const.add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

lemma coefficient_bounds (L s : ℝ) :
    |-(L/(1+s^2))|≤|L| ∧ |-(2*s/(1+s^2))|≤1 := by
  have hp : 0<1+s^2 := by positivity
  simp only [abs_neg,abs_div,abs_of_pos hp]
  constructor
  · apply (div_le_iff₀ hp).mpr
    nlinarith [abs_nonneg L,sq_nonneg s]
  · apply (div_le_iff₀ hp).mpr
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [sq_nonneg (|s|-1),sq_abs s]

lemma norm_field (L s : ℝ) : ‖field L s‖≤2+|L| := by
  refine (field L s).opNorm_le_bound (by positivity) ?_
  intro v
  rw [apply_field,Prod.norm_def]
  apply max_le
  · exact (norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg v) (by have := abs_nonneg L;linarith))
  · calc
      _≤‖(-(L/(1+s^2))) • v.1‖+‖(-(2*s/(1+s^2))) • v.2‖ := norm_add_le _ _
      _=|-(L/(1+s^2))| * ‖v.1‖+|-(2*s/(1+s^2))| * ‖v.2‖ := by simp only [norm_smul,Real.norm_eq_abs]
      _≤|L| * ‖v‖+1*‖v‖ := add_le_add
        (mul_le_mul (coefficient_bounds L s).1 (norm_fst_le v) (norm_nonneg _) (abs_nonneg L))
        (mul_le_mul (coefficient_bounds L s).2 (norm_snd_le v) (norm_nonneg _) zero_le_one)
      _≤(2+|L|)*‖v‖ := by nlinarith [norm_nonneg v]

/-- Actual global solution, supplied by the proved convergent Volterra construction. -/
def solution (L : ℝ) (x y : ℂ) : ℝ → ℂ × ℂ := LinearVolterraSolution.solution (field L) (x,y)

lemma hasDerivAt_solution (L : ℝ) (x y : ℂ) (s : ℝ) :
    HasDerivAt (solution L x y) (field L s (solution L x y s)) s :=
  LinearVolterraSolution.hasDerivAt (smooth_field L).continuous (by positivity) (norm_field L) (x,y) s

lemma smooth_solution (L : ℝ) (x y : ℂ) : ContDiff ℝ ∞ (solution L x y) :=
  LinearVolterraSolution.smooth (smooth_field L) (by positivity) (norm_field L) (x,y)

lemma initial_solution (L : ℝ) (x y : ℂ) : solution L x y 0=(x,y) :=
  LinearVolterraSolution.initial _ _

end DirichletWeylBound.LegendreFirstOrderSystem
