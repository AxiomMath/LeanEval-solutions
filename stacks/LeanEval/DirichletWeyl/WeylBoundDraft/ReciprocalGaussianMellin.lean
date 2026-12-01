module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKConnection
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReciprocalGaussianMellin
open Complex MeasureTheory Set

/-- The genuine positive reciprocal-Gaussian Mellin kernel. -/
def kernel (ν : ℂ) (a r u : ℝ) : ℂ :=
  Complex.exp (-(a:ℂ)*u-(a:ℂ)*(r:ℂ)^2/u)*(u:ℂ)^(ν-1)

lemma kernel_scale (ν : ℂ) {a r u : ℝ} (ha : 0<a) (hu : 0<u) :
    kernel ν a r u=(a:ℂ)^(1-ν)*BesselKConnection.gammaKernel ν (2*a*r) (a*u) := by
  have haC : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have huC : (u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have he : -((a*u:ℝ):ℂ)-((2*a*r:ℝ):ℂ)^2/(4*((a*u:ℝ):ℂ)) =
      -(a:ℂ)*u-(a:ℂ)*(r:ℂ)^2/u := by
    push_cast
    field_simp
    ring
  have hp : (a:ℂ)^(1-ν)*(a:ℂ)^(ν-1)=1 := by
    rw [←Complex.cpow_add _ _ haC]
    simp
  rw [kernel,BesselKConnection.gammaKernel,he,Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ha.le hu.le]
  linear_combination -Complex.exp (-(a:ℂ)*u-(a:ℂ)*(r:ℂ)^2/u)*(u:ℂ)^(ν-1)*hp

lemma integrable_kernel {ν : ℂ} (hν : 0<ν.re) {a : ℝ} (ha : 0<a) (r : ℝ) :
    IntegrableOn (kernel ν a r) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (BesselKConnection.gammaKernel ν (2*a*r)) 0 ha).mpr
    (by simpa using BesselKConnection.integrable_gammaKernel hν (2*a*r))
  apply (h.const_mul ((a:ℂ)^(1-ν))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (kernel_scale ν ha hu).symm

/-- Exact positive scaling of the actual Schläfli integral. -/
lemma integral_kernel (ν : ℂ) {a r : ℝ} (ha : 0<a) (hr : 0<r) :
    (∫u : ℝ in Ioi 0,kernel ν a r u)=2*(r:ℂ)^ν*BesselK.K ν (2*a*r) := by
  calc
    _ = (a:ℂ)^(1-ν)*(∫u : ℝ in Ioi 0,BesselKConnection.gammaKernel ν (2*a*r) (a*u)) := by
      rw [←integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu=>kernel_scale ν ha hu
    _ = _ := by
      rw [integral_comp_mul_left_Ioi _ 0 ha,mul_zero,BesselKConnection.gamma_representation ν (by positivity),
        Complex.real_smul,show 2*a*r/2=a*r by ring,Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg ha.le hr.le]
      have haC : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hp : (a:ℂ)^(1-ν)*(a:ℂ)^ν=(a:ℂ) := by
        rw [←Complex.cpow_add _ _ haC]
        simp
      simp only [Complex.ofReal_inv]
      calc
        _=2*((a:ℂ)⁻¹*((a:ℂ)^(1-ν)*(a:ℂ)^ν))*(r:ℂ)^ν*BesselK.K ν (2*a*r) := by ring
        _=_ := by rw [hp,inv_mul_cancel₀ haC];ring

end DirichletWeylBound.ReciprocalGaussianMellin
