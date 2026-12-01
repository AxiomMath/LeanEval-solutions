module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.WeightedTailExclusion
open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- A genuine positive linear lower bound makes the weighted L² tail infinite. -/
theorem infinite_of_linear_lower {u : ℝ → ℂ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ᶠ y in atTop, c*y ≤ ‖u y‖) (B : ℝ) :
    (∫⁻ y in Ioi B, ENNReal.ofReal (‖u y‖^2/y^2)) = ∞ := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hu
  let A := max B (max Y 1)
  have hlow : (∫⁻ y in Ioi A, ENNReal.ofReal (c^2)) ≤
      ∫⁻ y in Ioi B, ENNReal.ofReal (‖u y‖^2/y^2) := by
    apply le_trans _ (lintegral_mono_set (Ioi_subset_Ioi (le_max_left B (max Y 1))))
    apply setLIntegral_mono' measurableSet_Ioi
    intro y hy
    have hy1 : 1 < y := lt_of_le_of_lt ((le_max_right Y 1).trans (le_max_right B (max Y 1))) hy
    have hyY : Y ≤ y := ((le_max_left Y 1).trans (le_max_right B (max Y 1))).trans hy.le
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (sq_pos_of_pos (lt_trans zero_lt_one hy1))).mpr
    have hs := pow_le_pow_left₀ (mul_nonneg hc.le (lt_trans zero_lt_one hy1).le) (hY y hyY) 2
    simpa only [mul_pow] using hs
  have hi : (∫⁻ y in Ioi A, ENNReal.ofReal (c^2)) = ∞ := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi,
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hc))]
  exact top_unique (hi ▸ hlow)

/-- A nonzero exponential-growth limit is incompatible with the actual finite weighted L² tail. -/
theorem limit_eq_zero {u : ℝ → ℂ} {a : ℝ} (ha : 0 < a) {d : ℂ}
    (hlim : Tendsto (fun y => (Real.exp (-a*y):ℂ) * u y) atTop (𝓝 d))
    {B : ℝ} (hfin : (∫⁻ y in Ioi B, ENNReal.ofReal (‖u y‖^2/y^2)) < ∞) :
    d = 0 := by
  by_contra hd
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hl := hlim.norm.eventually (lt_mem_nhds (by linarith : ‖d‖/2 < ‖d‖))
  have hgrowth : ∀ᶠ y in atTop, (‖d‖/2*a)*y ≤ ‖u y‖ := by
    filter_upwards [hl] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hy
    have hmult := mul_le_mul_of_nonneg_left hy.le (Real.exp_pos (a*y)).le
    have he : Real.exp (a*y) * Real.exp (-a*y) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    rw [← mul_assoc, he, one_mul] at hmult
    have hExp : a*y ≤ Real.exp (a*y) := le_trans (by linarith) (Real.add_one_le_exp (a*y))
    calc
      (‖d‖/2*a)*y = ‖d‖/2*(a*y) := by ring
      _ ≤ ‖d‖/2*Real.exp (a*y) := mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = Real.exp (a*y)*(‖d‖/2) := mul_comm _ _
      _ ≤ ‖u y‖ := hmult
  have hi := infinite_of_linear_lower (mul_pos (half_pos hdn) ha) hgrowth B
  exact (ne_of_lt hfin) hi

end DirichletWeylBound.WeightedTailExclusion
