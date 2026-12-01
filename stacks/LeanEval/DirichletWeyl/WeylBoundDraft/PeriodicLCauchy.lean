module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLValueGrowth
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.MeanValue

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PeriodicLCauchy
open Complex Set Metric

lemma regularized_derivative_bound (q : ℕ+) (A : ZMod q → ℂ) {C : ℝ} (hC : 0<C)
    (hb : ∀ z : ℂ,(1/4:ℝ)≤z.re → ‖PeriodicLRegularized.regularized q A z‖≤C*(1+‖z‖)^2)
    {s : ℂ} (hs : (1/2:ℝ)≤s.re) :
    ‖deriv (PeriodicLRegularized.regularized q A) s‖≤16*C*(1+‖s‖)^2 := by
  have hf := PeriodicLRegularized.differentiable_regularized q A
  have hd : DiffContOnCl ℂ (PeriodicLRegularized.regularized q A) (ball s (1/4)) :=
    DiffContOnCl.mk_ball hf.differentiableOn hf.continuous.continuousOn
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/4) hd
    (C:=4*C*(1+‖s‖)^2) (fun z hz=>by
      have hdist : ‖z-s‖=1/4 := by simpa only [mem_sphere,dist_eq_norm] using hz
      have hre := Complex.abs_re_le_norm (z-s)
      rw [hdist] at hre
      have hzr : (1/4:ℝ)≤z.re := by
        simp only [sub_re] at hre
        have hr := (abs_le.mp hre).1
        linarith
      have hn : ‖z‖≤‖s‖+1/4 := by
        calc ‖z‖=‖s+(z-s)‖ := by congr 1; ring
             _ ≤ ‖s‖+‖z-s‖ := norm_add_le _ _
             _ = _ := by rw [hdist]
      calc
        _ ≤ C*(1+‖z‖)^2 := hb z hzr
        _ ≤ C*(2*(1+‖s‖))^2 := by gcongr; linarith [norm_nonneg s]
        _ = _ := by ring)
  convert h using 1; ring

lemma regularized_horizontal_bound (q : ℕ+) (A : ZMod q → ℂ) {C : ℝ} (hC : 0<C)
    (hb : ∀ z : ℂ,(1/4:ℝ)≤z.re → ‖PeriodicLRegularized.regularized q A z‖≤C*(1+‖z‖)^2)
    {x : ℝ} (hx : 0≤x) (hx1 : x≤1) (t : ℝ) :
    ‖PeriodicLRegularized.regularized q A (1+(x:ℂ)+I*(t:ℂ))-
      PeriodicLRegularized.regularized q A (1+I*(t:ℂ))‖≤144*C*(1+|t|)^2*x := by
  let S : Set ℂ := {z | (1/2:ℝ)≤z.re} ∩ closedBall 0 (2+|t|)
  have hS : Convex ℝ S := (convex_halfSpace_ge Complex.reLm.isLinear (1/2)).inter (convex_closedBall 0 _)
  have hmem (u : ℝ) (hu : 0≤u) (hu1 : u≤1) : 1+(u:ℂ)+I*(t:ℂ) ∈ S := by
    constructor
    · simp only [mem_ofPred_eq,add_re,one_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,mul_zero,sub_self,add_zero]
      linarith
    · rw [mem_closedBall,dist_zero_right]
      have h := Complex.norm_le_abs_re_add_abs_im (1+(u:ℂ)+I*(t:ℂ))
      simp [abs_of_nonneg (by linarith : 0≤1+u)] at h
      linarith
  have hd (z : ℂ) (hz : z∈S) : ‖deriv (PeriodicLRegularized.regularized q A) z‖≤144*C*(1+|t|)^2 := by
    have hn : ‖z‖≤2+|t| := by simpa only [mem_closedBall,dist_zero_right] using hz.2
    calc
      _ ≤ 16*C*(1+‖z‖)^2 := regularized_derivative_bound q A hC hb hz.1
      _ ≤ 16*C*(3*(1+|t|))^2 := by gcongr; linarith [abs_nonneg t]
      _ = _ := by ring
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _=>PeriodicLRegularized.differentiable_regularized q A z) hd hS
    (hmem 0 (by norm_num) (by norm_num)) (hmem x hx hx1)
  have he : (1+(x:ℂ)+I*(t:ℂ))-(1+(0:ℂ)+I*(t:ℂ))=(x:ℂ) := by ring
  simp only [Complex.ofReal_zero] at H
  rw [he] at H
  simpa only [add_zero,norm_real,Real.norm_eq_abs,abs_of_nonneg hx] using H

end DirichletWeylBound.PeriodicLCauchy
