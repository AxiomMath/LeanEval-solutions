module
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Arsinh

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SinhExpChangeVariables
open MeasureTheory Set Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma scaled_sinh_surjective {y : ℝ} (hy : 0<y) : Function.Surjective (fun u => y*sinh u) := by
  intro v
  refine ⟨arsinh (v/y),?_⟩
  change y*sinh (arsinh (v/y))=v
  rw [sinh_arsinh]
  exact mul_div_cancel₀ v hy.ne'

lemma scaled_sinh_injective {y : ℝ} (hy : 0<y) : Function.Injective (fun u => y*sinh u) :=
  (mul_right_injective₀ hy.ne').comp sinh_injective

/-- The whole real-line hyperbolic substitution, with its exact positive Jacobian. -/
theorem integral_scaled_sinh (g : ℝ→E) {y : ℝ} (hy : 0<y) :
    (∫u : ℝ,(y*cosh u) • g (y*sinh u))=∫v : ℝ,g v := by
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ => ((hasDerivAt_sinh u).const_mul y).hasDerivWithinAt)
    (scaled_sinh_injective hy).injOn g
  simpa only [image_univ,(scaled_sinh_surjective hy).range_eq,Measure.restrict_univ,
    abs_of_pos (mul_pos hy (cosh_pos _))] using h.symm

/-- The same substitution preserves absolute integrability with its positive Jacobian. -/
theorem integrable_scaled_sinh (g : ℝ→E) {y : ℝ} (hy : 0<y) :
    Integrable (fun u : ℝ => (y*cosh u) • g (y*sinh u)) ↔ Integrable g := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun u _ => ((hasDerivAt_sinh u).const_mul y).hasDerivWithinAt)
    (scaled_sinh_injective hy).injOn g
  simpa only [image_univ,(scaled_sinh_surjective hy).range_eq,integrableOn_univ,
    abs_of_pos (mul_pos hy (cosh_pos _))] using h.symm

/-- The full two-variable Jacobian in logarithmic and hyperbolic coordinates. -/
def transform (K : ℝ→ℝ→E) (r u : ℝ) : E :=
  (exp r*(exp r*cosh u)) • K (exp r) (exp r*sinh u)

lemma integral_norm_transform (K : ℝ→ℝ→E) (r : ℝ) :
    (∫u : ℝ,‖transform K r u‖)=exp r*(∫v : ℝ,‖K (exp r) v‖) := by
  simp only [transform,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos (exp_pos r)
    (mul_pos (exp_pos r) (cosh_pos _))),mul_assoc]
  rw [integral_const_mul]
  congr 1
  simpa only [smul_eq_mul,mul_assoc] using
    integral_scaled_sinh (fun v => ‖K (exp r) v‖) (exp_pos r)

/-- Exact iterated coordinate change, valid also for total integrals. -/
theorem integral_transform (K : ℝ→ℝ→E) :
    (∫r : ℝ,∫u : ℝ,transform K r u)=∫y in Ioi (0:ℝ),∫v : ℝ,K y v := by
  have h (r : ℝ) : (∫u : ℝ,transform K r u) = exp r • (∫v : ℝ,K (exp r) v) := by
    calc
      _ = exp r • (∫u : ℝ,(exp r*cosh u) • K (exp r) (exp r*sinh u)) := by
        rw [←integral_smul]
        congr 1
        funext u
        exact mul_smul (exp r) (exp r*cosh u) _
      _ = _ := congrArg (fun z : E => exp r • z)
        (integral_scaled_sinh (K (exp r)) (exp_pos r))
  simp_rw [h]
  exact integral_comp_exp (fun y => ∫v : ℝ,K y v)

/-- Absolute integrability follows from a jointly integrable transformed kernel and integrable
transformed fibres. The latter hypothesis will be supplied by a literal product majorant. -/
theorem integrable_of_transform (K : ℝ→ℝ→E)
    (hK : AEStronglyMeasurable (Function.uncurry K) ((volume.restrict (Ioi (0:ℝ))).prod volume))
    (hf : ∀r,Integrable (transform K r))
    (ht : Integrable (Function.uncurry (transform K)) (volume.prod volume)) :
    Integrable (Function.uncurry K) ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  apply (integrable_prod_iff hK).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply (integrable_scaled_sinh (K y) hy).mp
    have h := hf (log y)
    change Integrable (fun u => (exp (log y)*(exp (log y)*cosh u)) •
      K (exp (log y)) (exp (log y)*sinh u)) at h
    simp only [exp_log hy,mul_smul] at h
    apply (integrable_fun_smul_iff (show (0:ℝ) < y from hy).ne' _).mp
    simpa only [Pi.smul_apply,mul_smul] using h
  · apply (integrable_comp_exp (fun y => ∫v : ℝ,‖K y v‖)).mp
    have h := ht.norm.integral_prod_left
    simpa only [Function.uncurry,integral_norm_transform,smul_eq_mul] using h

end DirichletWeylBound.SinhExpChangeVariables
