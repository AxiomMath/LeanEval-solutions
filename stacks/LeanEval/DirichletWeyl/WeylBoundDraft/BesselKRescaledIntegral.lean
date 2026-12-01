module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselK
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselKRescaledIntegral
open Complex MeasureTheory Filter
open scoped Topology

/-- The literal kernel after u=v/sqrt(x) and multiplication by exp(x). -/
def kernel (ν : ℂ) (x v : ℝ) : ℂ :=
  Complex.exp (-((x*(Real.cosh (v/Real.sqrt x)-1) : ℝ) : ℂ)+ν*((v/Real.sqrt x : ℝ) : ℂ))

lemma kernel_eq (ν : ℂ) (x v : ℝ) :
    kernel ν x v = (Real.exp x : ℂ)*BesselK.integrand ν x (v/Real.sqrt x) := by
  rw [kernel,BesselK.integrand,Complex.ofReal_exp,← Complex.exp_add,← Complex.ofReal_cosh]
  congr 1
  push_cast
  ring

/-- Exact whole-line change of variables for the original K integral. -/
theorem integral_eq (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    ((Real.sqrt x*Real.exp x : ℝ) : ℂ)*BesselK.K ν x = (1/2 : ℂ)*∫v : ℝ, kernel ν x v := by
  simp_rw [kernel_eq]
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos (Real.sqrt_pos.mpr hx),BesselK.K]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

lemma norm_kernel (ν : ℂ) (x v : ℝ) :
    ‖kernel ν x v‖ = Real.exp (-x*(Real.cosh (v/Real.sqrt x)-1)+ν.re*(v/Real.sqrt x)) := by
  simp only [kernel,Complex.norm_exp,add_re,neg_re,ofReal_re,mul_re,ofReal_im,mul_zero,sub_zero]
  congr 1
  ring

lemma norm_kernel_le (ν : ℂ) {x : ℝ} (hx : 1 ≤ x) (v : ℝ) :
    ‖kernel ν x v‖ ≤ Real.exp (ν.re^2)*Real.exp (-(1/4)*v^2) := by
  have hx0 : 0 < x := by linarith
  have hs := Real.sq_sqrt hx0.le
  have hs1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hn := (Real.sqrt_pos.mpr hx0).ne'
  have he : x*(v/Real.sqrt x)^2=v^2 := by
    rw [div_pow,hs]
    field_simp
  have hc := mul_le_mul_of_nonneg_left (BesselK.cosh_quadratic_lower (v/Real.sqrt x)) hx0.le
  have hu : ν.re*(v/Real.sqrt x) ≤ |ν.re| * |v| := by
    calc
      _ ≤ |ν.re*(v/Real.sqrt x)| := le_abs_self _
      _ = |ν.re| * (|v| / Real.sqrt x) := by rw [abs_mul,abs_div,abs_of_pos (Real.sqrt_pos.mpr hx0)]
      _ ≤ |ν.re| * |v| := mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hs1) (abs_nonneg _)
  have hy : |ν.re| * |v| ≤ ν.re^2+v^2/4 := by
    nlinarith [sq_nonneg (|ν.re|-|v| / 2),sq_abs ν.re,sq_abs v]
  rw [norm_kernel,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

lemma continuous_kernel (ν : ℂ) (x : ℝ) : Continuous (kernel ν x) := by
  unfold kernel
  fun_prop

lemma integrable_majorant (ν : ℂ) :
    Integrable (fun v : ℝ => Real.exp (ν.re^2)*Real.exp (-(1/4)*v^2)) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).const_mul _

end DirichletWeylBound.BesselKRescaledIntegral
