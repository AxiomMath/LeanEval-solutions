module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LogarithmicMeasure
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.L2Space

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LogarithmicL2Functions
open MeasureTheory Set Real
open scoped ComplexConjugate

/-- The exact normalized logarithmic representative. -/
@[expose] def lift (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  (Real.exp (r/2) : ℂ) * f (Real.exp r)

/-- The exact inverse representative, used on the positive axis. -/
@[expose] def lower (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  ((y ^ (-1/2 : ℝ) : ℝ) : ℂ) * g (Real.log y)

lemma weight_sq (r : ℝ) : Real.exp (r/2) ^ 2 = Real.exp r := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  exact add_halves r

lemma norm_lift_sq (f : ℝ → ℂ) (r : ℝ) :
    ‖lift f r‖ ^ 2 = Real.exp r * ‖f (Real.exp r)‖ ^ 2 := by
  simp only [lift, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, weight_sq]

lemma lift_lower (g : ℝ → ℂ) (r : ℝ) : lift (lower g) r = g r := by
  simp only [lift, lower, Real.rpow_def_of_pos (Real.exp_pos r), Real.log_exp]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have he : r / 2 + r * (-1 / 2) = 0 := by ring
  simp [he]

lemma lower_lift (f : ℝ → ℂ) {y : ℝ} (hy : 0 < y) : lower (lift f) y = f y := by
  simp only [lift, lower, Real.rpow_def_of_pos hy, Real.exp_log hy]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have he : Real.log y * (-1 / 2) + Real.log y / 2 = 0 := by ring
  simp [he]

lemma ae_lift {f g : ℝ → ℂ} (h : f =ᵐ[volume.restrict (Ioi 0)] g) :
    lift f =ᵐ[volume] lift g := by
  filter_upwards [LogarithmicMeasure.quasi_exp.ae h] with r hr
  simp only [lift, hr]

lemma ae_lower {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    lower f =ᵐ[volume.restrict (Ioi 0)] lower g := by
  filter_upwards [LogarithmicMeasure.quasi_log.ae h] with y hy
  simp only [lower, hy]

lemma measurable_lift {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    AEStronglyMeasurable (lift f) volume := by
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_id.div_const 2))).aestronglyMeasurable.mul
      (hf.comp_quasiMeasurePreserving LogarithmicMeasure.quasi_exp)

lemma measurable_lower {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (lower g) (volume.restrict (Ioi 0)) := by
  have hw : Measurable (fun y : ℝ => ((y ^ (-1/2 : ℝ) : ℝ) : ℂ)) := by fun_prop
  exact hw.aestronglyMeasurable.mul
    (hg.comp_quasiMeasurePreserving LogarithmicMeasure.quasi_log)

/-- Membership follows from the actual exponential substitution and exact half-density. -/
theorem memLp_lift {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    MemLp (lift f) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_lift hf.aestronglyMeasurable)]
  simp_rw [norm_lift_sq]
  exact (integrable_comp_exp (fun y => ‖f y‖ ^ 2)).mpr
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)

/-- The inverse half-density also gives genuine L² representatives. -/
theorem memLp_lower {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (lower g) 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_lower hg.aestronglyMeasurable)]
  apply (integrable_comp_exp (fun y => ‖lower g y‖ ^ 2)).mp
  have he : (fun r => Real.exp r • ‖lower g (Real.exp r)‖ ^ 2) =
      (fun r => ‖g r‖ ^ 2) := by
    funext r
    rw [smul_eq_mul, ← norm_lift_sq, lift_lower]
  rw [he]
  exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg

lemma inner_lift (f g : ℝ → ℂ) (r : ℝ) :
    inner ℂ (lift f r) (lift g r) = Real.exp r • inner ℂ (f (Real.exp r)) (g (Real.exp r)) := by
  simp only [lift, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Algebra.smul_def]
  have hw : (Real.exp (r/2):ℂ) * (Real.exp (r/2):ℂ) = (Real.exp r:ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, weight_sq]
  calc
    _ = ((Real.exp (r/2):ℂ) * (Real.exp (r/2):ℂ)) *
        (g (Real.exp r) * conj (f (Real.exp r))) := mul_mul_mul_comm _ _ _ _
    _ = _ := by rw [hw]; rfl

/-- Exact scalar-product substitution, before passage to L² classes. -/
theorem integral_inner_lift (f g : ℝ → ℂ) :
    (∫ r, inner ℂ (lift f r) (lift g r)) =
      ∫ y in Ioi (0:ℝ), inner ℂ (f y) (g y) := by
  simp_rw [inner_lift]
  exact integral_comp_exp (fun y => inner ℂ (f y) (g y))

end DirichletWeylBound.LogarithmicL2Functions
