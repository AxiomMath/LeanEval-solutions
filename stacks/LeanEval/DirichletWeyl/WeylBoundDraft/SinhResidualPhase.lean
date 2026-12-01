module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLogMellinPhase

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real Set
namespace DirichletWeylBound.SinhResidualPhase

/-- Positive magnitude of the MINUS residual phase; its value at zero is only a totalization. -/
def shape (v : ℝ) : ℝ := 1+(Real.sinh v)⁻¹^2

def factor (x v : ℝ) : ℂ := Complex.exp (I*((-2*Real.pi*x*shape v:ℝ):ℂ))

lemma shape_pos (v : ℝ) : 0<shape v := by unfold shape;positivity

lemma shape_even (v : ℝ) : shape (-v)=shape v := by simp [shape]

lemma shape_eq_coth_sq {v : ℝ} (hv : v≠0) :
    shape v=(Real.cosh v/Real.sinh v)^2 := by
  unfold shape
  have hs := Real.sinh_ne_zero.mpr hv
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq v]

lemma shape_eq_inv_cosh_shape {v : ℝ} (hv : v≠0) :
    shape v=(CoshResidualPhase.shape v)⁻¹ := by
  rw [shape_eq_coth_sq hv,CoshResidualPhase.shape_eq_tanh_sq,Real.tanh_eq_sinh_div_cosh]
  simp [div_pow]

/-- Globally equal logarithms, including the harmless totalized zero value. -/
lemma log_shape (v : ℝ) : Real.log (shape v)= -Real.log (CoshResidualPhase.shape v) := by
  by_cases hv : v=0
  · subst v; simp [shape,CoshResidualPhase.shape_zero]
  · rw [shape_eq_inv_cosh_shape hv,Real.log_inv]

lemma norm_factor (x v : ℝ) : ‖factor x v‖=1 := by
  rw [factor,Complex.norm_exp]
  simp

/-- Carrier plus the actual MINUS logarithmic Mellin phase. -/
def phase (b y v : ℝ) : ℝ := 2*b*v+y*Real.log (shape v)

lemma phase_eq (b y v : ℝ) : phase b y v=CoshLogMellinPhase.phase b (-y) v := by
  simp only [phase,CoshLogMellinPhase.phase,log_shape]
  ring

lemma hasDerivAt_log_shape {v : ℝ} (hv : v≠0) :
    HasDerivAt (fun w=>Real.log (shape w)) (-2/(Real.sinh v*Real.cosh v)) v := by
  have h := (CoshResidualPhase.hasDerivAt_log_shape hv).neg
  have e : (fun w=>Real.log (shape w)) = fun w=>-Real.log (CoshResidualPhase.shape w) :=
    funext log_shape
  rw [e]
  rw [neg_div]
  exact h

lemma second_deriv (b y : ℝ) {v : ℝ} (hv : v≠0) :
    iteratedDeriv 2 (phase b y) v=
      2*y*((Real.cosh v)^2+(Real.sinh v)^2)/(Real.sinh v*Real.cosh v)^2 := by
  rw [show phase b y=CoshLogMellinPhase.phase b (-y) from funext (phase_eq b y)]
  rw [CoshLogMellinPhase.second_deriv b (-y) hv,CoshLogMellinPhase.curvature]
  ring

/-- Exact MINUS curvature on a small punctured interval, with no Taylor approximation. -/
lemma curvature_lower (b y : ℝ) {R v : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hv : v≠0) (hvR : |v|≤R) :
    2*|y|/(Real.cosh 1^2*R^2)≤|iteratedDeriv 2 (phase b y) v| := by
  rw [show phase b y=CoshLogMellinPhase.phase b (-y) from funext (phase_eq b y)]
  rw [CoshLogMellinPhase.second_deriv b (-y) hv]
  simpa only [abs_neg] using CoshLogMellinPhase.curvature_lower (-y) hR hR1 hv hvR

end DirichletWeylBound.SinhResidualPhase
