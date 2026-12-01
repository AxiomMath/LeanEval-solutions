module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselK
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLProductDamping

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLSpatialKernel
open Complex Set Filter MeasureTheory

/-- Joint measurability follows from the actual defining hyperbolic integral. -/
@[fun_prop] lemma measurable_K : Measurable (fun p:ℝ×ℝ => BesselK.K (I*p.1) p.2) := by
  have hi : Continuous (fun p:(ℝ×ℝ)×ℝ => BesselK.integrand (I*p.1.1) p.1.2 p.2) := by
    unfold BesselK.integrand
    fun_prop
  exact (hi.stronglyMeasurable.integral_prod_right'.const_mul (1/2:ℂ)).measurable

lemma real_K (t x : ℝ) : starRingEnd ℂ (BesselK.K (I*t) x)=BesselK.K (I*t) x :=
  Complex.conj_eq_iff_im.mpr (BesselK.K_imaginary_order_im t x)

lemma zero_order {x : ℝ} (hx : 0<x) :
    BesselK.K 0 x=((1/2*(∫u:ℝ,Real.exp (-x*Real.cosh u)):ℝ):ℂ) := by
  simpa using BesselK.K_imaginary_order_cosine 0 hx

lemma norm_zero_order {x : ℝ} (hx : 0<x) :
    ‖BesselK.K 0 x‖=1/2*(∫u:ℝ,Real.exp (-x*Real.cosh u)) := by
  rw [zero_order hx,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact mul_nonneg (by norm_num) (integral_nonneg (fun u => (Real.exp_pos _).le))

/-- Every actual imaginary-order K is dominated by the actual zero-order K. -/
lemma norm_K_le_zero (t : ℝ) {x : ℝ} (hx : 0<x) :
    ‖BesselK.K (I*t) x‖≤‖BesselK.K 0 x‖ := by
  rw [norm_zero_order hx,BesselK.K,norm_mul]
  norm_num only [norm_div,norm_one,Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num : (0:ℝ)≤1/2) |>.trans_eq
  congr 1
  congr 1
  funext u
  simp [BesselK.norm_integrand]

/-- The zero-order product supplies a genuine integrable spatial majorant for every e>0. -/
lemma integrable_majorant {e : ℝ} (he : 0<e) :
    IntegrableOn (fun x:ℝ => x^(2*e-1)*‖BesselK.K 0 x‖^2) (Ioi 0) := by
  have hi := (KLProductDamping.integrable he 0 0).norm
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [Complex.ofReal_zero,mul_zero,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  norm_num
  ring

end DirichletWeylBound.KLSpatialKernel
