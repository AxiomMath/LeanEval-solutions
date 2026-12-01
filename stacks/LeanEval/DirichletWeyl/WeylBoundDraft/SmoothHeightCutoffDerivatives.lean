module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import all Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SmoothHeightCutoffDerivatives
open Set Filter
open scoped ContDiff Topology

def profile (t : ℝ) : ℝ := 1-Real.smoothTransition (t-1)

lemma smooth_profile : ContDiff ℝ ∞ profile :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma profile_one {t : ℝ} (ht : t ≤ 1) : profile t = 1 := by
  rw [profile,Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]

lemma profile_zero {t : ℝ} (ht : 2 ≤ t) : profile t = 0 := by
  rw [profile,Real.smoothTransition.one_of_one_le (by linarith),sub_self]

lemma derivative_compact : HasCompactSupport (deriv profile) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=0) (b:=3))
  intro t ht
  by_contra h
  have hh : t < 0 ∨ 3 < t := by simpa only [mem_Icc,not_and_or,not_le] using h
  rcases hh with hh | hh
  · have he : profile =ᶠ[nhds t] fun _ => (1:ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hh] with s hs
      change s < 0 at hs
      exact profile_one (by linarith)
    exact ht (he.deriv_eq.trans (deriv_const _ _))
  · have he : profile =ᶠ[nhds t] fun _ => (0:ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hh] with s hs
      change 3 < s at hs
      exact profile_zero (by linarith)
    exact ht (he.deriv_eq.trans (deriv_const _ _))

lemma second_compact : HasCompactSupport (deriv (deriv profile)) := derivative_compact.deriv

lemma derivative_smooth : ContDiff ℝ ∞ (deriv profile) := (contDiff_infty_iff_deriv.mp smooth_profile).2

lemma second_smooth : ContDiff ℝ ∞ (deriv (deriv profile)) := (contDiff_infty_iff_deriv.mp derivative_smooth).2

lemma weighted_bounds : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    (∀ t : ℝ, |t*deriv profile t| ≤ C₁) ∧
    (∀ t : ℝ, |t^2*deriv (deriv profile) t| ≤ C₂) := by
  have h1 := (continuous_id.mul derivative_smooth.continuous).norm.bddAbove_range_of_hasCompactSupport
    (derivative_compact.mul_left.norm)
  have h2 := ((continuous_id.pow 2).mul second_smooth.continuous).norm.bddAbove_range_of_hasCompactSupport
    (second_compact.mul_left.norm)
  obtain ⟨A,hA⟩ := h1
  obtain ⟨B,hB⟩ := h2
  exact ⟨max A 0,max B 0,le_max_right _ _,le_max_right _ _,
    fun t => (hA ⟨t,rfl⟩).trans (le_max_left _ _),fun t => (hB ⟨t,rfl⟩).trans (le_max_left _ _)⟩

lemma derivative_scaled (Y y : ℝ) :
    deriv (fun t => profile (t/Y)) y = deriv profile (y/Y)/Y := by
  have h := (smooth_profile.differentiable (by simp)).differentiableAt.hasDerivAt.scomp y
    ((hasDerivAt_id y).div_const Y)
  simpa only [Function.comp_def,id_eq,one_div,smul_eq_mul,mul_one,mul_comm,div_eq_mul_inv] using h.deriv

lemma second_scaled (Y y : ℝ) :
    deriv (deriv (fun t => profile (t/Y))) y = deriv (deriv profile) (y/Y)/Y^2 := by
  rw [show deriv (fun t => profile (t/Y)) = (fun t => deriv profile (t/Y)/Y) from
    funext (derivative_scaled Y)]
  have h := ((derivative_smooth.differentiable (by simp)).differentiableAt.hasDerivAt.scomp y
    ((hasDerivAt_id y).div_const Y)).div_const Y
  convert h.deriv using 1 <;>
    simp only [Function.comp_def,id_eq,smul_eq_mul,div_eq_mul_inv]
  rw [←inv_pow]
  ring

lemma uniform_scaled_bounds : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ Y y : ℝ, 0 < y →
      y*|deriv (fun t => profile (t/Y)) y| ≤ C₁ ∧
      y^2*|deriv (deriv (fun t => profile (t/Y))) y| ≤ C₂ := by
  obtain ⟨A,B,hA,hB,ha,hb⟩ := weighted_bounds
  refine ⟨A,B,hA,hB,?_⟩
  intro Y y hy
  rw [derivative_scaled,second_scaled]
  constructor
  · convert ha (y/Y) using 1
    rw [abs_mul,abs_div,abs_div,abs_of_pos hy]
    ring
  · convert hb (y/Y) using 1
    rw [abs_mul,abs_pow,abs_div,abs_div,abs_pow,abs_of_pos hy,div_pow]
    ring

end DirichletWeylBound.SmoothHeightCutoffDerivatives
