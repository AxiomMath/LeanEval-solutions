module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKMellinKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKConnection
public import Mathlib.Analysis.MellinTransform

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselKMellin

open Complex MeasureTheory Set

lemma kernel_eq_gamma (ν s : ℂ) (y v : ℝ) :
    BesselKMellinKernel.kernel ν s y v =
      (y : ℂ)^(s-ν-1) * BesselKConnection.gammaKernel ν (2*y) v := by
  unfold BesselKMellinKernel.kernel BesselKConnection.gammaKernel
  push_cast
  rw [show -(v : ℂ)-(2*(y : ℂ))^2/(4*(v : ℂ)) =
    -(v : ℂ)-(y : ℂ)^2/(v : ℂ) by ring]
  ring

lemma integral_kernel (ν s : ℂ) {y : ℝ} (hy : 0 < y) :
    (∫ v : ℝ in Ioi 0, BesselKMellinKernel.kernel ν s y v) =
      2*((y : ℂ)^(s-1) * BesselK.K ν (2*y)) := by
  simp_rw [kernel_eq_gamma]
  rw [integral_const_mul, BesselKConnection.gamma_representation ν (by positivity)]
  rw [show 2*y/2=y by ring]
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp : (y : ℂ)^(s-ν-1)*(y : ℂ)^ν = (y : ℂ)^(s-1) := by
    rw [← Complex.cpow_add _ _ hyC]
    congr 1; ring
  linear_combination 2*BesselK.K ν (2*y)*hp

lemma integrable_two {ν s : ℂ} (h : |ν.re| < s.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ)^(s-1)*BesselK.K ν (2*y)) (Ioi 0) := by
  refine ((BesselKMellinKernel.integrable h).integral_prod_left.const_mul (1/2 : ℂ)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simp only [Function.uncurry_apply_pair]
  rw [integral_kernel ν s hy]
  ring

lemma integral_two {ν s : ℂ} (h : |ν.re| < s.re) :
    (∫ y : ℝ in Ioi 0, (y : ℂ)^(s-1)*BesselK.K ν (2*y)) =
      (1/4 : ℂ)*Complex.Gamma ((s+ν)/2)*Complex.Gamma ((s-ν)/2) := by
  have ht := BesselKMellinKernel.integral_integral h
  have he : (∫ y : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, BesselKMellinKernel.kernel ν s y v) =
      2*∫ y : ℝ in Ioi 0, (y : ℂ)^(s-1)*BesselK.K ν (2*y) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => integral_kernel ν s hy
  rw [he] at ht
  linear_combination (1/2 : ℂ)*ht

/-- Absolute convergence of the Mellin transform of the original cosh-integral K kernel. -/
theorem integrable {ν s : ℂ} (h : |ν.re| < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => (y : ℂ)^(s-1)*BesselK.K ν (a*y)) (Ioi 0) := by
  have hi : MellinConvergent (fun y : ℝ => BesselK.K ν (2*y)) s := by
    simpa only [MellinConvergent, smul_eq_mul] using integrable_two h
  have hi' := (MellinConvergent.comp_mul_left (f := fun y : ℝ => BesselK.K ν (2*y))
    (s := s) (show 0 < a/2 by positivity)).mpr hi
  simpa only [MellinConvergent, smul_eq_mul, show ∀ y : ℝ, 2*(a/2*y)=a*y by intro y; ring] using hi'

/-- The exact two-Gamma Mellin identity for the original K, including exceptional complex orders. -/
theorem integral {ν s : ℂ} (h : |ν.re| < s.re) {a : ℝ} (ha : 0 < a) :
    (∫ y : ℝ in Ioi 0, (y : ℂ)^(s-1)*BesselK.K ν (a*y)) =
      (2 : ℂ)^(s-2)*(a : ℂ)^(-s)*Complex.Gamma ((s+ν)/2)*Complex.Gamma ((s-ν)/2) := by
  have he := mellin_comp_mul_left (fun y : ℝ => BesselK.K ν (2*y)) s
    (show 0 < a/2 by positivity)
  simp only [mellin, smul_eq_mul, show ∀ y : ℝ, 2*(a/2*y)=a*y by intro y; ring] at he
  rw [he, integral_two h]
  have hp : ((a/2 : ℝ) : ℂ)^(-s) = (a : ℂ)^(-s)*(2 : ℂ)^s := by
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg ha.le (by norm_num)]
    simp [Complex.cpow_neg, div_eq_mul_inv]
  rw [hp, Complex.cpow_sub _ _ (by norm_num : (2 : ℂ)≠0)]
  norm_num [Complex.cpow_ofNat]
  ring

end DirichletWeylBound.BesselKMellin
