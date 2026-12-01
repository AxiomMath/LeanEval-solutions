module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowPlusBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenCoshProductL1
public import Mathlib.Analysis.Calculus.DSlope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.JDifferenceSmoothing
open Complex Set
open scoped Topology

/-- The opposite-order difference, retaining its cancellation at zero. -/
def difference (x t : ℝ) : ℂ :=
  BesselJ.J (I * (2 * t : ℝ)) x - BesselJ.J (-(I * (2 * t : ℝ))) x

@[simp] lemma difference_zero (x : ℝ) : difference x 0 = 0 := by simp [difference]

lemma differentiable_difference {x : ℝ} (hx : 0 < x) : Differentiable ℝ (difference x) := by
  intro t
  have hp := (LowPlusBessel.differentiableAt_J_order
    (ν := I * (2 * t : ℝ)) (by simp) hx).restrictScalars ℝ
  have hn := (LowPlusBessel.differentiableAt_J_order
    (ν := -(I * (2 * t : ℝ))) (by simp) hx).restrictScalars ℝ
  have hpc : DifferentiableAt ℝ (fun u : ℝ => I * (2 * u : ℝ)) t := by fun_prop
  have hnc : DifferentiableAt ℝ (fun u : ℝ => -(I * (2 * u : ℝ))) t := by fun_prop
  exact (hp.comp t hpc).sub (hn.comp t hnc)

lemma continuous_dslope {x : ℝ} (hx : 0 < x) : Continuous (dslope (difference x) 0) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    exact continuousAt_dslope_same.mpr (differentiable_difference hx 0)
  · exact (continuousAt_dslope_of_ne ht).mpr (differentiable_difference hx t).continuousAt

lemma norm_difference_le_cosh {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖difference x t‖ ≤ (2 * Real.sqrt 2) * Real.cosh (Real.pi * t) := by
  have h (u : ℝ) : ‖BesselJ.J (I * (2 * u : ℝ)) x‖ ≤
      Real.sqrt 2 * Real.cosh (Real.pi * u) := by
    have h := BesselJ.norm_J_two_imaginary_div_cosh_le u hx
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _)] at h
    exact (div_le_iff₀ (Real.cosh_pos _)).mp h
  have hn := h (-t)
  simp only [mul_neg, ofReal_neg, Real.cosh_neg] at hn
  unfold difference
  exact (norm_sub_le _ _).trans (by linarith [h t])

/-- A genuine global bound for the combined multiplier; neither separate J term is divided
by sinh near zero. -/
theorem bound {x : ℝ} (hx : 0 < x) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
    ‖difference x t‖ ≤ C * Real.sinh (Real.pi * t) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_dslope hx).continuousOn
  refine ⟨max (max C 0) (4 * Real.sqrt 2), le_trans (le_max_right C 0) (le_max_left _ _), ?_⟩
  intro t ht
  have hs : 0 ≤ Real.sinh (Real.pi * t) := le_of_lt (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht))
  by_cases ht1 : t ≤ 1
  · have hd : ‖difference x t‖ = t * ‖dslope (difference x) 0 t‖ := by
      have he := sub_smul_dslope (difference x) 0 t
      simp only [sub_zero, difference_zero] at he
      rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hc := hC t (show t ∈ Icc (0:ℝ) 1 from ⟨ht.le,ht1⟩)
    have hts : t ≤ Real.sinh (Real.pi * t) := by
      calc t ≤ Real.pi * t := by nlinarith [Real.pi_gt_three]
           _ ≤ Real.sinh (Real.pi * t) := Real.self_le_sinh_iff.mpr (mul_nonneg Real.pi_pos.le ht.le)
    rw [hd]
    calc
      t * ‖dslope (difference x) 0 t‖ ≤ t * max C 0 := mul_le_mul_of_nonneg_left (hc.trans (le_max_left _ _)) ht.le
      _ ≤ Real.sinh (Real.pi * t) * max C 0 := mul_le_mul_of_nonneg_right hts (le_max_right _ _)
      _ ≤ max (max C 0) (4 * Real.sqrt 2) * Real.sinh (Real.pi * t) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs
  · calc
      ‖difference x t‖ ≤ (2 * Real.sqrt 2) * Real.cosh (Real.pi * t) := norm_difference_le_cosh hx t
      _ ≤ (2 * Real.sqrt 2) * (2 * Real.sinh (Real.pi * t)) :=
        mul_le_mul_of_nonneg_left (EvenCoshProductL1.cosh_le_two_sinh (le_of_not_ge ht1)) (by positivity)
      _ = (4 * Real.sqrt 2) * Real.sinh (Real.pi * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hs

end DirichletWeylBound.JDifferenceSmoothing
