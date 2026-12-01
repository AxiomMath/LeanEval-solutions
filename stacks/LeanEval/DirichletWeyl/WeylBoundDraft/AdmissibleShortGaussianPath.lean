module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductDerivativeBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGaussianPath
open AdmissibleShortGaussianAmplitude AdmissibleShortGaussianParameters

/-- Derivative vector of the actual physical spectral path. -/
def velocity (Δ : ℝ) : Param := parameters 1 (fun _ => 0) Δ

lemma parameters_affine (Δ v : ℝ) (a : Fin 3 → ℝ) :
    parameters v a (Δ*v)=v • velocity Δ+parameters 0 a 0 := by
  ext i
  fin_cases i <;> simp [parameters,velocity,mul_comm]

lemma hasDerivAt_parameters (Δ v : ℝ) (a : Fin 3 → ℝ) :
    HasDerivAt (fun w => parameters w a (Δ*w)) (velocity Δ) v := by
  have h := ((hasDerivAt_id v).smul_const (velocity Δ)).add_const (parameters 0 a 0)
  simpa only [one_smul,parameters_affine,id_eq] using h

lemma norm_velocity {Δ : ℝ} (hΔ : 1 ≤ Δ) : ‖velocity Δ‖ ≤ 2*Δ := by
  have hs : ‖velocity Δ‖^2=1+Δ^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [velocity,parameters,Fin.sum_univ_succ]
  nlinarith [norm_nonneg (velocity Δ)]

lemma hasDerivAt_log_cosh {X : ℝ} (hX : 0<X) (v : ℝ) :
    HasDerivAt (fun w => Real.log (X*Real.cosh w)) (Real.sinh v/Real.cosh v) v := by
  have h := ((Real.hasDerivAt_cosh v).const_mul X).log (mul_pos hX (Real.cosh_pos v)).ne'
  convert h using 1
  field_simp

lemma abs_sinh_div_cosh_le (v : ℝ) : |Real.sinh v/Real.cosh v| ≤ 1 := by
  rw [abs_div,abs_of_pos (Real.cosh_pos v),div_le_one (Real.cosh_pos v)]
  have h := Real.cosh_sq_sub_sinh_sq v
  have habs := sq_abs (Real.sinh v)
  nlinarith [Real.cosh_pos v,abs_nonneg (Real.sinh v)]

lemma cosh_scale_ge {X : ℝ} (hX : 0 ≤ X) (v : ℝ) : X ≤ X*Real.cosh v := by
  nlinarith [Real.one_le_cosh v]

end DirichletWeylBound.AdmissibleShortGaussianPath
