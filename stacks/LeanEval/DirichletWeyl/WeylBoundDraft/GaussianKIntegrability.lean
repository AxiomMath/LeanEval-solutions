module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKOrderDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpatialKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussianKIntegrability
open Complex Real MeasureTheory Set Filter BesselKOrderDecay

lemma zero_bound {c x : ℝ} (hc : 0<c) (hx : 0<x) :
    ‖BesselK.K 0 (c*x)‖≤Real.sqrt (Real.pi/(2*c))*x^(-(1/2:ℝ)) := by
  rw [K_zero_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zeroOrder_nonneg _)]
  apply (zeroOrder_le (mul_pos hc hx)).trans
  calc
    _≤1*Real.sqrt (Real.pi/(2*(c*x))) := by
      gcongr
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hc hx).le)
    _=_ := by
      rw [one_mul,show Real.pi/(2*(c*x))=(Real.pi/(2*c))/x by ring,
        Real.sqrt_div (by positivity : 0≤Real.pi/(2*c)),
        Real.rpow_neg hx.le,←Real.sqrt_eq_rpow,div_eq_mul_inv]

lemma gaussian_zero {p c : ℝ} (hp : 0<p) (hc : 0<c) :
    IntegrableOn (fun x : ℝ => Real.exp (-p*x^2)*‖BesselK.K 0 (c*x)‖) (Ioi 0) := by
  apply ((integrableOn_rpow_mul_exp_neg_mul_sq hp (s:=-(1/2:ℝ)) (by norm_num)).const_mul
    (Real.sqrt (Real.pi/(2*c)))).mono'
  · have hk : Measurable (fun x : ℝ => BesselK.K 0 (c*x)) := by
      simpa only [Function.comp_def,mul_zero,ofReal_zero] using KLSpatialKernel.measurable_K.comp
        (f:=fun x : ℝ => (0,c*x)) (by fun_prop)
    exact ((by fun_prop : Measurable (fun x : ℝ => Real.exp (-p*x^2))).mul hk.norm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    convert mul_le_mul_of_nonneg_left (zero_bound hc hx) (Real.exp_pos (-p*x^2)).le using 1 <;> first | rfl | ring

lemma gaussian_K {p : ℝ} (hp : 0<p) (t : ℝ) :
    IntegrableOn (fun x : ℝ => (Real.exp (-p*x^2):ℂ)*BesselK.K (I*(t:ℂ)) x) (Ioi 0) := by
  have hi := gaussian_zero hp (c:=1) (by norm_num)
  simp only [one_mul] at hi
  apply hi.mono'
  · exact ((by fun_prop : Measurable (fun x : ℝ => (Real.exp (-p*x^2):ℂ))).mul
      (KLSpatialKernel.measurable_K.comp (f:=fun x : ℝ => (t,x)) (by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (KLSpatialKernel.norm_K_le_zero t hx) (Real.exp_pos _).le

/-- Absolute product domination for every strictly interior rotation angle. -/
theorem joint {p c : ℝ} (hp : 0<p) (hc : 0<c) :
    Integrable (fun z : ℝ×ℝ => Real.exp (-p*z.1^2)*Real.exp (-(c*z.1)*Real.cosh z.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : AEStronglyMeasurable (fun z : ℝ×ℝ => Real.exp (-p*z.1^2)*Real.exp (-(c*z.1)*Real.cosh z.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by fun_prop
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact ((integrable_zero_kernel (mul_pos hc hx)).integrableOn).const_mul _
  · apply ((gaussian_zero hp hc).const_mul 2).mono' hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hnon : 0≤∫u : ℝ in Ioi 0,‖Real.exp (-p*x^2)*Real.exp (-(c*x)*Real.cosh u)‖ :=
      integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hnon]
    have he (u : ℝ) : ‖Real.exp (-p*x^2)*Real.exp (-(c*x)*Real.cosh u)‖=
        Real.exp (-p*x^2)*Real.exp (-(c*x)*Real.cosh u) := by
      rw [Real.norm_eq_abs,abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    simp_rw [he,integral_const_mul]
    have hh := setIntegral_le_integral (integrable_zero_kernel (mul_pos hc hx))
      (Eventually.of_forall (fun u => (Real.exp_pos (-(c*x)*Real.cosh u)).le))
      (s:=Ioi (0:ℝ))
    have hz : (∫u : ℝ,Real.exp (-(c*x)*Real.cosh u))=2*‖BesselK.K 0 (c*x)‖ := by
      rw [KLSpatialKernel.norm_zero_order (mul_pos hc hx)]
      ring
    rw [hz] at hh
    convert mul_le_mul_of_nonneg_left hh (Real.exp_pos (-p*x^2)).le using 1 <;> first | rfl | ring

end DirichletWeylBound.GaussianKIntegrability
