module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MacdonaldProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLSpatialKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLHilbertMeasures

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MacdonaldKernelBounds
open Complex MeasureTheory Set MacdonaldProductCoordinates KLHilbertMeasures PositiveWeightedL2Core

lemma weight_pos (a b d : ℝ) : 0<weight a b d := Real.exp_pos _
lemma weight_symm (a b d : ℝ) : weight a b d=weight b a d := by unfold weight; congr 1; ring
lemma weight_rotate (a b d : ℝ) : weight b d a=weight a b d := by unfold weight; congr 1; ring

lemma weight_le_one {a b d : ℝ} (ha : 0<a) (hb : 0<b) (hd : 0<d) : weight a b d≤1 := by
  apply Real.exp_le_one_iff.mpr
  change -(a*b/d+a*d/b+b*d/a)/2≤0
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)

def majorant (d b a : ℝ) : ℝ := Real.exp (-(d/2)*(a/b+b/a))

lemma weight_le_majorant {a b d : ℝ} (ha : 0<a) (hb : 0<b) (hd : 0<d) :
    weight a b d≤majorant d b a := by
  apply Real.exp_le_exp.mpr
  have h := (div_pos (mul_pos ha hb) hd).le
  change -(a*b/d+a*d/b+b*d/a)/2≤-(d/2)*(a/b+b/a)
  have he : -(a*b/d+a*d/b+b*d/a)/2= -(d/2)*(a/b+b/a)-a*b/d/2 := by ring
  rw [he]
  linarith

lemma majorant_exp {b : ℝ} (hb : 0<b) (d s : ℝ) :
    majorant d b (Real.exp s)=Real.exp (-d*Real.cosh (s-Real.log b)) := by
  rw [majorant,Real.cosh_eq,Real.exp_neg,Real.exp_sub,Real.exp_log hb]
  congr 1
  field_simp

lemma integrable_majorant {b d : ℝ} (hb : 0<b) (hd : 0<d) :
    IntegrableOn (fun a : ℝ => majorant d b a/a) (Ioi 0) := by
  apply (integrable_comp_exp _).mp
  have hi : Integrable (fun u : ℝ => Real.exp (-d*Real.cosh u)) := by
    simpa only [BesselK.norm_integrand,Complex.zero_re,zero_mul,add_zero] using
      (BesselK.integrable_integrand 0 hd).norm
  have hh := hi.comp_add_right (-Real.log b)
  convert hh using 1
  funext s
  rw [smul_eq_mul,mul_div_cancel₀ _ (Real.exp_ne_zero _),majorant_exp hb]
  rfl

lemma integral_majorant {b d : ℝ} (hb : 0<b) (hd : 0<d) :
    (∫a : ℝ in Ioi 0, majorant d b a/a)=2*‖BesselK.K 0 d‖ := by
  rw [←integral_comp_exp]
  have he (s : ℝ) : Real.exp s • (majorant d b (Real.exp s)/Real.exp s)=
      Real.exp (-d*Real.cosh (s+ -Real.log b)) := by
    rw [smul_eq_mul,mul_div_cancel₀ _ (Real.exp_ne_zero _),majorant_exp hb]
    rfl
  simp_rw [he]
  rw [show (∫ x : ℝ, Real.exp (-d*Real.cosh (x+ -Real.log b)))=
    ∫ x : ℝ, Real.exp (-d*Real.cosh x) from
    integral_add_right_eq_self (fun x : ℝ => Real.exp (-d*Real.cosh x)) (-Real.log b),
    KLSpatialKernel.norm_zero_order hd]
  ring

/-- A uniform Schur row majorant follows directly from the true K-zero cosh integral. -/
lemma integrable_row {b d : ℝ} (hb : 0<b) (hd : 0<d) :
    IntegrableOn (fun a : ℝ => weight a b d/a) (Ioi 0) := by
  have hm : Measurable (fun a : ℝ => weight a b d/a) := by unfold weight; fun_prop
  apply (integrable_majorant hb hd).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (weight_pos _ _ _) ha)]
  exact div_le_div_of_nonneg_right (weight_le_majorant ha hb hd) ha.le

lemma integral_row_le {b d : ℝ} (hb : 0<b) (hd : 0<d) :
    (∫a : ℝ in Ioi 0, weight a b d/a)≤2*‖BesselK.K 0 d‖ := by
  rw [←integral_majorant hb hd]
  apply integral_mono_ae (integrable_row hb hd) (integrable_majorant hb hd)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  exact div_le_div_of_nonneg_right (weight_le_majorant ha hb hd) ha.le

lemma integrable_spatial_row (b : Positive) {d : ℝ} (hd : 0<d) :
    Integrable (fun a : Positive => weight a b d) spatial := by
  rw [KLHilbertMeasures.integrable_spatial (fun a : ℝ => weight a b d)]
  simpa only [spatialWeight,smul_eq_mul,one_div,div_eq_mul_inv,mul_one,mul_comm] using integrable_row b.property hd

lemma integral_spatial_row_le (b : Positive) {d : ℝ} (hd : 0<d) :
    (∫a : Positive, weight a b d ∂spatial)≤2*‖BesselK.K 0 d‖ := by
  rw [KLHilbertMeasures.integral_spatial (fun a : ℝ => weight a b d)]
  simpa only [spatialWeight,smul_eq_mul,one_div,div_eq_mul_inv,mul_one,mul_comm] using integral_row_le b.property hd

end DirichletWeylBound.MacdonaldKernelBounds
