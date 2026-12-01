module

public import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real
namespace DirichletWeylBound.ScalarSchwartzReciprocal

def weight (c t : ℝ) : ℝ := (c+(2*Real.pi*t)^2)⁻¹

lemma denominator_pos {c : ℝ} (hc : 0<c) (t : ℝ) : 0<c+(2*Real.pi*t)^2 := by positivity

lemma weight_mul {c : ℝ} (hc : 0<c) (t : ℝ) : weight c t*(c+(2*Real.pi*t)^2)=1 :=
  inv_mul_cancel₀ (denominator_pos hc t).ne'

lemma weight_eq {c : ℝ} (hc : 0<c) (t : ℝ) :
    weight c t=c⁻¹*(1+‖(2*Real.pi/Real.sqrt c)*t‖^2)^(-1 : ℝ) := by
  have hs := Real.sq_sqrt hc.le
  have hcs : Real.sqrt c≠0 := (Real.sqrt_pos.mpr hc).ne'
  have he : c+(2*Real.pi*t)^2=c*(1+‖(2*Real.pi/Real.sqrt c)*t‖^2) := by
    simp only [Real.norm_eq_abs,sq_abs,mul_pow,div_pow,hs]
    field_simp
  rw [weight,he,Real.rpow_neg_one,mul_inv_rev,mul_comm]

/-- True all-order temperate growth of the positive scalar resolvent weight. -/
lemma temperate_weight {c : ℝ} (hc : 0<c) : (weight c).HasTemperateGrowth := by
  have hs : (fun t : ℝ => (2*Real.pi/Real.sqrt c)*t).HasTemperateGrowth := by fun_prop
  have hb := (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (-1)).comp hs
  have hm := (Function.HasTemperateGrowth.const c⁻¹).mul hb
  have he : weight c=(fun t : ℝ => c⁻¹*(1+‖(2*Real.pi/Real.sqrt c)*t‖^2)^(-1 : ℝ)) := funext (weight_eq hc)
  rw [he]
  exact hm

lemma temperate_complex_weight {c : ℝ} (hc : 0<c) :
    (fun t : ℝ => (weight c t : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (temperate_weight hc)

end DirichletWeylBound.ScalarSchwartzReciprocal
