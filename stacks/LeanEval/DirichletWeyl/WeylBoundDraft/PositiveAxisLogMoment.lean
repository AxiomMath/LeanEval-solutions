module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LogExponentialMoment

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveAxisLogMoment
open Set MeasureTheory

lemma continuous_profile {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0)) {c : ℝ} (hc : 0<c) :
    Continuous (fun r : ℝ => f (c*Real.exp r)) :=
  hf.comp_continuous (by fun_prop) (fun r => mul_pos hc (Real.exp_pos r))

lemma profile_bounds {f : ℝ→ℂ} {A B c : ℝ} (hc : 0<c)
    (hs : ∀x : ℝ,0<x → ‖f x‖≤A*x^(5/4:ℝ)) (hl : ∀x : ℝ,0<x → ‖f x‖≤B) :
    (∀r : ℝ,‖f (c*Real.exp r)‖≤(A*c^(5/4:ℝ))*Real.exp ((5/4)*r)) ∧
      (∀r : ℝ,‖f (c*Real.exp r)‖≤B) := by
  constructor
  · intro r
    have h:=hs (c*Real.exp r) (mul_pos hc (Real.exp_pos r))
    rw [Real.mul_rpow hc.le (Real.exp_pos r).le,←Real.exp_mul] at h
    exact h.trans_eq (by rw [mul_comm r (5/4:ℝ)];ring)
  · intro r
    exact hl _ (mul_pos hc (Real.exp_pos r))

lemma integrable_profile {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0)) {A B c : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hc : 0<c)
    (hs : ∀x : ℝ,0<x → ‖f x‖≤A*x^(5/4:ℝ)) (hl : ∀x : ℝ,0<x → ‖f x‖≤B) :
    Integrable (fun r : ℝ => Real.exp (-r)*‖f (c*Real.exp r)‖) := by
  have hb:=profile_bounds hc hs hl
  exact LogExponentialMoment.integrable_moment (continuous_profile hf hc)
    (mul_nonneg hA (Real.rpow_nonneg hc.le _)) hB hb.1 hb.2

lemma integrable_moment {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0)) {A B : ℝ}
    (hA : 0≤A) (hB : 0≤B)
    (hs : ∀x : ℝ,0<x → ‖f x‖≤A*x^(5/4:ℝ)) (hl : ∀x : ℝ,0<x → ‖f x‖≤B) :
    IntegrableOn (fun x : ℝ => ‖f x‖/x^2) (Ioi 0) := by
  apply (integrable_comp_exp (fun x : ℝ => ‖f x‖/x^2)).mp
  have hi:=integrable_profile hf hA hB (by norm_num : (0:ℝ)<1) hs hl
  apply hi.congr
  filter_upwards [] with r
  simp only [one_mul,Real.exp_neg,smul_eq_mul]
  field_simp

end DirichletWeylBound.PositiveAxisLogMoment
