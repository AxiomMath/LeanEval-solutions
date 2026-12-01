module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MacdonaldProductCoordinates
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MacdonaldProduct
open Complex MeasureTheory Set MacdonaldProductCoordinates

lemma integral_original_order (a b t x : ℝ) :
    (∫ u : ℝ, original a b t u x)=
      BesselK.integrand (-(I*(t:ℂ))) a x*(2*BesselK.K (I*(t:ℂ)) b) := by
  simp only [original,integral_const_mul]
  rw [integral_add_left_eq_self,BesselK.K]
  ring

lemma integral_transformed_order (a b t s : ℝ) :
    (∫ u : ℝ, transformed a b t u s)=
      2*((weight a b (Real.exp s):ℂ)*BesselK.K (I*(t:ℂ)) (Real.exp s)) := by
  simp only [transformed,integral_const_mul,BesselK.K]
  ring

/-- The Macdonald integral converges absolutely in logarithmic coordinates. -/
theorem integrable_logarithmic {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : ℝ) :
    Integrable (fun s : ℝ => (weight a b (Real.exp s):ℂ)*BesselK.K (I*(t:ℂ)) (Real.exp s)) := by
  have hi := (integrable_transformed ha hb t).integral_prod_right
  simp only [Function.uncurry,integral_transformed_order] at hi
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ)≠0)) _).mp hi

/-- Macdonald's product formula from the literal two K integrals, in logarithmic coordinates. -/
theorem logarithmic {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : ℝ) :
    BesselK.K (I*(t:ℂ)) a*BesselK.K (I*(t:ℂ)) b=
      (1/2:ℂ)*∫ s : ℝ, (weight a b (Real.exp s):ℂ)*BesselK.K (I*(t:ℂ)) (Real.exp s) := by
  have ho := integral_integral_swap (integrable_original ha hb t)
  have ht := integral_integral_swap (integrable_transformed ha hb t)
  simp_rw [integral_original_order] at ho
  simp_rw [integral_transformed_order] at ht
  rw [integral_mul_const] at ho
  simp_rw [integral_fiber ha hb] at ho
  rw [ht,integral_const_mul] at ho
  have hK : (∫ x : ℝ, BesselK.integrand (-(I*(t:ℂ))) a x)=2*BesselK.K (I*(t:ℂ)) a := by
    rw [←BesselK.K_neg_order (I*(t:ℂ)) a,BesselK.K]
    ring
  rw [hK] at ho
  linear_combination -ho/4

/-- The positive-height Macdonald kernel is absolutely integrable, not an improper placeholder. -/
theorem integrable {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : ℝ) :
    IntegrableOn (fun d : ℝ => (weight a b d:ℂ)*BesselK.K (I*(t:ℂ)) d/(d:ℂ)) (Ioi 0) := by
  apply (integrable_comp_exp _).mp
  convert integrable_logarithmic ha hb t using 1
  funext s
  rw [Complex.real_smul]
  field_simp

/-- The genuine absolutely convergent Macdonald product formula, with its classical factor 1/2. -/
theorem integral {a b : ℝ} (ha : 0<a) (hb : 0<b) (t : ℝ) :
    BesselK.K (I*(t:ℂ)) a*BesselK.K (I*(t:ℂ)) b=
      (1/2:ℂ)*∫ d : ℝ in Ioi 0, (weight a b d:ℂ)*BesselK.K (I*(t:ℂ)) d/(d:ℂ) := by
  rw [logarithmic ha hb t,←integral_comp_exp]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with s
  rw [Complex.real_smul]
  field_simp

end DirichletWeylBound.MacdonaldProduct
