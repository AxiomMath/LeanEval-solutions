module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselK
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MacdonaldProductCoordinates
open Complex MeasureTheory Set

/-- The positive symmetric Macdonald kernel. -/
def weight (a b d : ℝ) : ℝ := Real.exp (-(a*b/d+a*d/b+b*d/a)/2)

/-- Opposite Fourier signs turn the order into the difference of the two cosh variables. -/
def original (a b t : ℝ) (u x : ℝ) : ℂ :=
  BesselK.integrand (-(I*(t:ℂ))) a x * BesselK.integrand (I*(t:ℂ)) b (x+u)

/-- The logarithmic Macdonald kernel before its inner K integral is evaluated. -/
def transformed (a b t : ℝ) (u s : ℝ) : ℂ :=
  (weight a b (Real.exp s):ℂ)*BesselK.integrand (I*(t:ℂ)) (Real.exp s) u

/-- The fiber map is a reflection followed by a translation, so has absolute Jacobian one. -/
def center (a b u : ℝ) : ℝ := Real.log (a*b/(a+b*Real.exp u))

lemma exp_center {a b : ℝ} (ha : 0<a) (hb : 0<b) (u : ℝ) :
    Real.exp (center a b u)=a*b/(a+b*Real.exp u) := by
  apply Real.exp_log
  exact div_pos (mul_pos ha hb) (add_pos ha (mul_pos hb (Real.exp_pos _)))

lemma hyperbolic_identity {a b : ℝ} (ha : 0<a) (hb : 0<b) (u s : ℝ) :
    a*Real.cosh (center a b u-s)+b*Real.cosh (center a b u-s+u)=
      (a*b/Real.exp s+a*Real.exp s/b+b*Real.exp s/a)/2+Real.exp s*Real.cosh u := by
  have ha0 := ha.ne'
  have hb0 := hb.ne'
  have hu0 := (Real.exp_pos u).ne'
  have hs0 := (Real.exp_pos s).ne'
  have hA0 := (add_pos ha (mul_pos hb (Real.exp_pos u))).ne'
  simp only [Real.cosh_eq,Real.exp_add,Real.exp_sub,Real.exp_neg,exp_center ha hb]
  field_simp
  ring

lemma original_eq_transformed {a b : ℝ} (ha : 0<a) (hb : 0<b) (t u s : ℝ) :
    original a b t u (center a b u-s)=transformed a b t u s := by
  simp only [original,transformed,BesselK.integrand,←Complex.ofReal_cosh,weight,
    Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  have h := congrArg Complex.ofReal (hyperbolic_identity ha hb u s)
  push_cast at h ⊢
  linear_combination -h

lemma continuous_original (a b t : ℝ) : Continuous (Function.uncurry (original a b t)) := by
  unfold Function.uncurry original BesselK.integrand
  fun_prop

lemma continuous_transformed (a b t : ℝ) : Continuous (Function.uncurry (transformed a b t)) := by
  unfold Function.uncurry transformed weight BesselK.integrand
  have he : Continuous (fun p : ℝ×ℝ => Real.exp p.2) := Real.continuous_exp.comp continuous_snd
  have hw : Continuous (fun p : ℝ×ℝ => Real.exp (-(a*b/Real.exp p.2+a*Real.exp p.2/b+b*Real.exp p.2/a)/2)) :=
    Real.continuous_exp.comp (((continuous_const.div he (fun p => Real.exp_ne_zero _)).add
      ((continuous_const.mul he).div_const b) |>.add ((continuous_const.mul he).div_const a)).neg.div_const 2)
  exact (continuous_ofReal.comp hw).mul (by fun_prop)

/-- Absolute integrability is inherited from the two genuine defining K integrals. -/
theorem integrable_original {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : ℝ) :
    Integrable (Function.uncurry (original a b t)) (volume.prod volume) := by
  apply (integrable_prod_iff' (continuous_original a b t).aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro x
    simpa only [Function.uncurry, original] using
      ((BesselK.integrable_integrand (I*(t:ℂ)) hb).comp_add_left x).const_mul
        (BesselK.integrand (-(I*(t:ℂ))) a x)
  · have he (x : ℝ) : (∫ u : ℝ, ‖original a b t u x‖)=
        ‖BesselK.integrand (-(I*(t:ℂ))) a x‖ * ∫ v : ℝ, ‖BesselK.integrand (I*(t:ℂ)) b v‖ := by
      simp only [original,norm_mul,integral_const_mul]
      rw [integral_add_left_eq_self (fun v : ℝ => ‖BesselK.integrand (I*(t:ℂ)) b v‖) x]
    simp only [Function.uncurry]
    simp_rw [he]
    exact (BesselK.integrable_integrand (-(I*(t:ℂ))) ha).norm.mul_const _

/-- Reflection-translation in each fiber transports absolute integrability to the Macdonald side. -/
theorem integrable_transformed {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : ℝ) :
    Integrable (Function.uncurry (transformed a b t)) (volume.prod volume) := by
  have h := (integrable_prod_iff (continuous_original a b t).aestronglyMeasurable).mp
    (integrable_original ha hb t)
  apply (integrable_prod_iff (continuous_transformed a b t).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [h.1] with u hu
    have hh := (integrable_comp_sub_left (original a b t u) (center a b u)).mpr hu
    simpa only [Function.uncurry, original_eq_transformed ha hb] using hh
  · have he (u : ℝ) : (∫ s : ℝ, ‖transformed a b t u s‖)=
        ∫ x : ℝ, ‖original a b t u x‖ := by
      simp_rw [←original_eq_transformed ha hb]
      exact integral_sub_left_eq_self (fun x => ‖original a b t u x‖) volume _
    simpa only [Function.uncurry, he] using h.2

/-- The fiber integrals agree exactly, before either Fubini interchange. -/
lemma integral_fiber {a b : ℝ} (ha : 0<a) (hb : 0<b) (t u : ℝ) :
    (∫ x : ℝ, original a b t u x)=∫ s : ℝ, transformed a b t u s := by
  simp_rw [←original_eq_transformed ha hb]
  exact (integral_sub_left_eq_self (original a b t u) volume _).symm

end DirichletWeylBound.MacdonaldProductCoordinates
