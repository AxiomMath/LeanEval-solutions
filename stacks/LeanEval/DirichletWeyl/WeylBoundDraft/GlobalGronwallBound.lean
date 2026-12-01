module
public import Mathlib.Analysis.ODE.Gronwall

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.GlobalGronwallBound
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma nonneg {f f' : ℝ→E} {K : ℝ} (hd : ∀x,HasDerivAt f (f' x) x)
    (hb : ∀x,‖f' x‖≤K*‖f x‖) {x : ℝ} (hx : 0≤x) :
    ‖f x‖≤‖f 0‖*Real.exp (K*x) := by
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (show ContinuousOn f (Icc 0 x) from (continuous_iff_continuousAt.mpr (fun y=>(hd y).continuousAt)).continuousOn)
    (fun y _=>(hd y).hasDerivWithinAt) (le_refl ‖f 0‖)
    (ε:=0) (fun y _=>by simpa only [add_zero] using hb y) x ⟨hx,le_rfl⟩
  simpa only [sub_zero,gronwallBound_ε0] using H

/-- Genuine differential control on the whole line gives a two-sided exponential envelope. -/
lemma bound {f f' : ℝ→E} {K : ℝ} (hd : ∀x,HasDerivAt f (f' x) x)
    (hb : ∀x,‖f' x‖≤K*‖f x‖) (x : ℝ) :
    ‖f x‖≤‖f 0‖*Real.exp (K*|x|) := by
  by_cases hx : 0≤x
  · simpa only [abs_of_nonneg hx] using nonneg hd hb hx
  · have hdneg (y : ℝ) : HasDerivAt (fun t=>f (-t)) (-f' (-y)) y := by
      have H := (hd (-y)).scomp y (hasDerivAt_neg y)
      simpa only [Function.comp_def,neg_one_smul] using! H
    have hbneg (y : ℝ) : ‖-f' (-y)‖≤K*‖f (-y)‖ := by simpa only [norm_neg] using hb (-y)
    have H := nonneg hdneg hbneg (neg_nonneg.mpr (le_of_not_ge hx))
    simpa only [neg_neg,neg_zero,abs_of_neg (lt_of_not_ge hx)] using H

end DirichletWeylBound.GlobalGronwallBound
