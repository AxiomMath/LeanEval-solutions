module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselK
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhExpChangeVariables
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLComplexOrderBound
open Complex Real MeasureTheory Set Filter

lemma integrable_exp_abs {x : ℝ} (hx : 0<x) :
    Integrable (fun u : ℝ => Real.exp (-x*|u|)) := by
  have hp : IntegrableOn (fun u : ℝ => Real.exp (-x*|u|)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hx) 0).congr_fun
      (fun u hu => by rw [abs_of_pos hu]) measurableSet_Ioi
  have hn : IntegrableOn (fun u : ℝ => Real.exp (-x*|u|)) (Iic 0) := by
    simpa only [neg_zero,abs_neg] using IntegrableOn.comp_neg_Iic (μ:=volume) (c:=(0:ℝ))
      (f:=fun u : ℝ => Real.exp (-x*|u|)) (by simpa only [neg_zero] using hp)
  simpa only [Iic_union_Ici,integrableOn_univ] using hn.union hp

lemma integral_exp_abs {x : ℝ} (hx : 0<x) :
    (∫ u : ℝ, Real.exp (-x*|u|))=2/x := by
  have hi := integrable_exp_abs hx
  have hp : (∫u in Ioi (0:ℝ),Real.exp (-x*|u|))=1/x := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu =>
      show Real.exp (-x*|u|)=Real.exp (-x*u) by rw [abs_of_pos hu]),
      integral_exp_mul_Ioi (neg_neg_of_pos hx)]
    simp
  have hn := integral_comp_neg_Ioi 0 (fun u : ℝ => Real.exp (-x*|u|))
  simp only [neg_zero,abs_neg] at hn
  have hs := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hi
  rw [compl_Ioi,←hn,hp] at hs
  rw [←hs]
  ring

lemma cosh_majorant_integrable {x : ℝ} (hx : 0<x) :
    Integrable (fun u : ℝ => Real.cosh u*Real.exp (-x*|Real.sinh u|)) := by
  simpa only [one_mul,smul_eq_mul] using
    (SinhExpChangeVariables.integrable_scaled_sinh
      (fun v : ℝ => Real.exp (-x*|v|)) zero_lt_one).mpr (integrable_exp_abs hx)

lemma cosh_majorant_integral {x : ℝ} (hx : 0<x) :
    (∫ u : ℝ, Real.cosh u*Real.exp (-x*|Real.sinh u|))=2/x := by
  have h := SinhExpChangeVariables.integral_scaled_sinh
    (fun v : ℝ => Real.exp (-x*|v|)) zero_lt_one
  simpa only [one_mul,smul_eq_mul,integral_exp_abs hx] using h

lemma norm_integrand_le {ν : ℂ} (hν : |ν.re|≤1) {x : ℝ} (hx : 0<x) (u : ℝ) :
    ‖BesselK.integrand ν x u‖≤2*(Real.cosh u*Real.exp (-x*|Real.sinh u|)) := by
  rw [BesselK.norm_integrand,Real.exp_add]
  have hcu : |Real.sinh u|≤Real.cosh u := by
    nlinarith [Real.cosh_sq_sub_sinh_sq u,sq_abs (Real.sinh u),
      Real.cosh_pos u,abs_nonneg (Real.sinh u)]
  have he : Real.exp (-x*Real.cosh u)≤Real.exp (-x*|Real.sinh u|) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hr : ν.re*u≤|u| := by
    calc
      _ ≤ |ν.re*u| := le_abs_self _
      _ = |ν.re| * |u| := abs_mul _ _
      _ ≤ 1*|u| := mul_le_mul_of_nonneg_right hν (abs_nonneg _)
      _ = _ := one_mul _
  have hea : Real.exp |u|≤2*Real.cosh u := by
    rw [Real.cosh_eq]
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu]; linarith [Real.exp_pos u]
  have hh := mul_le_mul he ((Real.exp_le_exp.mpr hr).trans hea)
    (Real.exp_pos _).le (Real.exp_pos _).le
  nlinarith

/-- Uniform in the whole vertical order strip, with the actual sinh Jacobian majorant. -/
theorem norm_K_le {ν : ℂ} (hν : |ν.re|≤1) {x : ℝ} (hx : 0<x) :
    ‖BesselK.K ν x‖≤2/x := by
  rw [BesselK.K,norm_mul]
  norm_num only [norm_div,norm_one,Complex.norm_ofNat]
  have hi := (BesselK.integrable_integrand ν hx).norm
  have hb := (cosh_majorant_integrable hx).const_mul 2
  have h := integral_mono_ae hi hb (Eventually.of_forall (norm_integrand_le hν hx))
  rw [integral_const_mul,cosh_majorant_integral hx] at h
  have hn := norm_integral_le_integral_norm (μ:=volume) (BesselK.integrand ν x)
  nlinarith

end DirichletWeylBound.KLComplexOrderBound
