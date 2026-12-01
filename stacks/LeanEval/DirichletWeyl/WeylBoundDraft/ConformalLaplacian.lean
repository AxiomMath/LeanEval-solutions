module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactEuclideanGreen
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ConformalLaplacian
open Complex CompactEuclideanGreen Filter
open scoped Topology ContDiff

/-- Rotation/dilation covariance of a real bilinear trace; no symmetry premise is needed. -/
theorem trace_mul (H : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (a : ℂ) :
    H a a + H (a*I) (a*I) = (‖a‖^2 : ℝ) • (H 1 1 + H I I) := by
  have ha : a = a.re • (1 : ℂ) + a.im • I := by
    apply Complex.ext <;> simp
  have haI : a*I = (-a.im) • (1 : ℂ) + a.re • I := by
    apply Complex.ext <;> simp
  rw [haI]
  conv_lhs => lhs; rw [ha]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_add, smul_smul]
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, RCLike.real_smul_eq_coe_mul]
  push_cast
  ring

theorem real_fderiv {m : ℂ → ℂ} {z : ℂ} (hm : DifferentiableAt ℂ m z) (v : ℂ) :
    fderiv ℝ m z v = deriv m z * v := by
  rw [hm.fderiv_restrictScalars (𝕜 := ℝ)]
  exact fderiv_eq_deriv_mul

/-- First real directional chain rule for a holomorphic inner map. -/
theorem D_comp {f m : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (m z)) (hm : DifferentiableAt ℂ m z) (v : ℂ) :
    D (f ∘ m) v z = fderiv ℝ f (m z) (deriv m z * v) := by
  rw [D, fderiv_comp z hf (hm.restrictScalars ℝ), ContinuousLinearMap.comp_apply, real_fderiv hm]

/-- Full second-direction chain rule including the acceleration term. -/
theorem DD_comp {f m : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f (m z)) (hm : ContDiffAt ℂ 2 m z) (v : ℂ) :
    D (D (f ∘ m) v) v z =
      fderiv ℝ (fderiv ℝ f) (m z) (deriv m z*v) (deriv m z*v) +
      fderiv ℝ f (m z) (deriv (deriv m) z*v*v) := by
  have hmd := hm.differentiableAt (by norm_num)
  have hfd := hf.differentiableAt (by norm_num)
  have hF : DifferentiableAt ℝ (fderiv ℝ f) (m z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hM : DifferentiableAt ℂ (deriv m) z :=
    (hm.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : D (f ∘ m) v =ᶠ[𝓝 z] (fun w => fderiv ℝ f (m w) (deriv m w*v)) := by
    filter_upwards [hmd.continuousAt.eventually (hf.eventually (by norm_num)),
      hm.eventually (by norm_num)] with w hwf hwm
    exact D_comp (hwf.differentiableAt (by norm_num)) (hwm.differentiableAt (by norm_num)) v
  rw [D, he.fderiv_eq]
  change (fderiv ℝ (fun w => ((fderiv ℝ f ∘ m) w) ((fun w => deriv m w * v) w)) z) v = _
  rw [fderiv_clm_apply (hF.comp z (hmd.restrictScalars ℝ))
    ((hM.restrictScalars ℝ).mul_const v)]
  rw [fderiv_comp z hF (hmd.restrictScalars ℝ),
    fderiv_mul_const (hM.restrictScalars ℝ)]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul, Function.comp_def]
  rw [real_fderiv hmd, real_fderiv hM]
  rw [show v * (deriv (deriv m) z * v) = deriv (deriv m) z * v * v by ring]
  exact add_comm _ _

/-- A repeated fixed-direction derivative is the actual Hessian on that direction. -/
theorem DD_eq_hessian {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    D (D f v) v z = fderiv ℝ (fderiv ℝ f) z v v := by
  have hF : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold D
  rw [fderiv_clm_apply hF (differentiableAt_const v)]
  simp

/-- Exact two-dimensional conformal covariance, including cancellation of acceleration. -/
theorem lap_comp {f m : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f (m z)) (hm : ContDiffAt ℂ 2 m z) :
    lap (f ∘ m) z = (‖deriv m z‖^2 : ℝ) • lap f (m z) := by
  rw [lap, DD_comp hf hm 1, DD_comp hf hm I]
  simp only [mul_one, mul_assoc, I_mul_I, mul_neg, map_neg]
  have he := trace_mul (fderiv ℝ (fderiv ℝ f) (m z)) (deriv m z)
  rw [show (fderiv ℝ (fderiv ℝ f) (m z) (deriv m z) (deriv m z) +
      fderiv ℝ f (m z) (deriv (deriv m) z)) +
      (fderiv ℝ (fderiv ℝ f) (m z) (deriv m z*I) (deriv m z*I) +
      -fderiv ℝ f (m z) (deriv (deriv m) z)) =
      fderiv ℝ (fderiv ℝ f) (m z) (deriv m z) (deriv m z) +
      fderiv ℝ (fderiv ℝ f) (m z) (deriv m z*I) (deriv m z*I) by ring]
  rw [he, lap, DD_eq_hessian hf 1, DD_eq_hessian hf I, smul_neg]

end DirichletWeylBound.ConformalLaplacian
