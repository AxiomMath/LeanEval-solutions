module

public import Mathlib.Analysis.Complex.Liouville

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory
open scoped Topology

namespace DirichletWeylBound.SpectralCauchy

lemma iteratedDeriv_real_eq {f : ℂ → ℂ} (hf : ∀ t : ℝ, AnalyticAt ℂ f (t : ℂ)) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun u : ℝ => f (u : ℂ)) t = iteratedDeriv n f (t : ℂ) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih]
    have hd : DifferentiableAt ℂ (iteratedDeriv n f) (t : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hf t).iterated_deriv n).differentiableAt
    simpa only [iteratedDeriv_succ] using hd.hasDerivAt.comp_ofReal.deriv

lemma hasDerivAt_real_iteratedDeriv {f : ℂ → ℂ} (hf : ∀ t : ℝ, AnalyticAt ℂ f (t : ℂ))
    (n : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv n (fun u : ℝ => f (u : ℂ)))
      (iteratedDeriv (n+1) (fun u : ℝ => f (u : ℂ)) t) t := by
  have hd : DifferentiableAt ℂ (iteratedDeriv n f) (t : ℂ) := by
    rw [iteratedDeriv_eq_iterate]
    exact ((hf t).iterated_deriv n).differentiableAt
  simpa only [funext (iteratedDeriv_real_eq hf n), iteratedDeriv_real_eq hf (n+1),
    iteratedDeriv_succ] using hd.hasDerivAt.comp_ofReal

lemma stronglyMeasurable_real_iteratedDeriv {F : ℂ → ℝ → ℂ}
    (hF : ∀ t : ℝ, Continuous (F (t : ℂ)))
    (ha : ∀ t v : ℝ, AnalyticAt ℂ (fun z => F z v) (t : ℂ)) (n : ℕ) (t : ℝ) :
    StronglyMeasurable (fun v : ℝ => iteratedDeriv n (fun u : ℝ => F (u : ℂ) v) t) := by
  induction n generalizing t with
  | zero => exact (hF t).stronglyMeasurable
  | succ n ih =>
    apply stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
      (f := fun N v => (N : ℝ) •
        (iteratedDeriv n (fun u : ℝ => F (u : ℂ) v) (t+(N : ℝ)⁻¹) -
          iteratedDeriv n (fun u : ℝ => F (u : ℂ) v) t))
    · intro N
      exact ((ih _).sub (ih _)).const_smul (N : ℝ)
    · rw [tendsto_pi_nhds]
      intro v
      have h := ((hasDerivAt_real_iteratedDeriv (fun t => ha t v) n t).hasFDerivAt.lim_real (1 : ℝ)).comp
        (show Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def] using h

lemma norm_iteratedDeriv_real_le_strip {f : ℂ → ℂ} {A L : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hf : ∀ z : ℂ, |z.im| < 1/8 → AnalyticAt ℂ f z)
    (hb : ∀ z : ℂ, |z.im| ≤ 1/8 → ‖f z‖ ≤ A*Real.exp (L*|z.re|))
    (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n (fun u : ℝ => f (u : ℂ)) t‖ ≤
      ((n.factorial : ℝ)*Real.exp L/(1/16 : ℝ)^n)*A*Real.exp (L*|t|) := by
  have him {z : ℂ} (hz : z ∈ Metric.closedBall (t : ℂ) (1/16 : ℝ)) : |z.im| < 1/8 := by
    have hh := Complex.abs_im_le_norm (z-(t : ℂ))
    have hn : ‖z-(t : ℂ)‖ ≤ (1/16 : ℝ) := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    simp only [sub_im,ofReal_im,sub_zero] at hh
    linarith
  have hc : DiffContOnCl ℂ f (Metric.ball (t : ℂ) (1/16 : ℝ)) := by
    apply DifferentiableOn.diffContOnCl_ball (U := {z : ℂ | |z.im| < 1/8})
    · exact fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
    · exact fun z hz => him hz
  rw [iteratedDeriv_real_eq (fun u => hf (u : ℂ) (by norm_num))]
  have hbound : ∀ z ∈ Metric.sphere (t : ℂ) (1/16 : ℝ),
      ‖f z‖ ≤ A*Real.exp L*Real.exp (L*|t|) := by
    intro z hz
    have hz' := Metric.sphere_subset_closedBall hz
    have hh := Complex.abs_re_le_norm (z-(t : ℂ))
    have hn : ‖z-(t : ℂ)‖ ≤ (1/16 : ℝ) := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz'
    simp only [sub_re,ofReal_re] at hh
    have hr : |z.re| ≤ |t|+1 := by
      have := abs_add_le (z.re-t) t
      rw [sub_add_cancel] at this
      linarith
    calc
      _ ≤ A*Real.exp (L*|z.re|) := hb z (him hz').le
      _ ≤ A*Real.exp (L*(|t|+1)) := by gcongr
      _ = _ := by rw [mul_add,mul_one,Real.exp_add]; ring
  calc
    _ ≤ (n.factorial : ℝ)*(A*Real.exp L*Real.exp (L*|t|))/(1/16 : ℝ)^n :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) hc hbound
    _ = _ := by ring

end DirichletWeylBound.SpectralCauchy
