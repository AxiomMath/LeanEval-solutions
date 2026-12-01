module
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaProbabilityBounds

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GammaProbabilityKernel
open Complex MeasureTheory

/-- The exact normalizing coefficient of the Gamma approximate identity. -/
def coefficient (e : ℝ) : ℝ := (2:ℝ)^(2*e)/(2*Real.pi*Real.Gamma (2*e))

/-- The genuine Gamma probability kernel, with ordinary Lebesgue measure in v. -/
def kappa (e v : ℝ) : ℝ := coefficient e*‖Gamma ((e:ℂ)+I*v)‖^2

lemma coefficient_pos {e : ℝ} (he : 0<e) : 0<coefficient e := by
  unfold coefficient
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith)))

lemma nonneg {e : ℝ} (he : 0<e) (v : ℝ) : 0≤kappa e v :=
  mul_nonneg (coefficient_pos he).le (sq_nonneg _)

lemma integrable {e : ℝ} (he : 0<e) : Integrable (kappa e) :=
  (GammaProbabilityBounds.integrable_norm_sq he).const_mul _

lemma continuous {e : ℝ} (he : 0<e) : Continuous (kappa e) :=
  ((GammaProbabilityBounds.gamma_continuous he).norm.pow 2).const_mul _

lemma gamma_product (e v : ℝ) :
    Gamma ((e:ℂ)+I*v)*Gamma ((e:ℂ)-I*v)=(‖Gamma ((e:ℂ)+I*v)‖^2:ℝ) := by
  have h : (e:ℂ)-I*v=starRingEnd ℂ ((e:ℂ)+I*v) := by simp [sub_eq_add_neg]
  rw [h,Complex.Gamma_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end DirichletWeylBound.GammaProbabilityKernel
