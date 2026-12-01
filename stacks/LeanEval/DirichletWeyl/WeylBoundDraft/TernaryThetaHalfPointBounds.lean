module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfCuspCoercivity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfPointBounds
open TernaryThetaSelectedDilation TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularVectorKernel

/-- The fixed determinant-one physical dilation distorts the supremum norm by at most two. -/
lemma norm_dilate_upper (w : Fin 3 → ℝ) : ‖dilateVector w‖ ≤ 2*‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h := norm_le_pi_norm w i
  fin_cases i <;> simp [dilateVector,Real.norm_eq_abs] at h ⊢
  · linarith [norm_nonneg w]
  · linarith
  · linarith [norm_nonneg w]

/-- All polynomial Gaussian series on the actual half-source physical points converge. -/
lemma summable_polynomial (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable (fun w => (1+‖dilateVector (point M R r w)‖)^k *
      Real.exp (-a*‖dilateVector (point M R r w)‖^2)) := by
  apply ((TernaryThetaRectangularVectorBounds.summable_point_polynomial M R r
    (show 0 < a/4 by positivity) k).mul_left (2^k)).of_nonneg_of_le (fun _ => by positivity)
  intro w
  have hlo := TernaryThetaHalfCuspCoercivity.norm_dilate_lower (point M R r w)
  have hhi := norm_dilate_upper (point M R r w)
  have hp : (1+‖dilateVector (point M R r w)‖)^k ≤ (2*(1+‖point M R r w‖))^k := by
    gcongr
    linarith
  have he : Real.exp (-a*‖dilateVector (point M R r w)‖^2) ≤
      Real.exp (-(a/4)*‖point M R r w‖^2) := by
    apply Real.exp_le_exp.mpr
    have hs : ‖point M R r w‖^2 ≤ 4*‖dilateVector (point M R r w)‖^2 := by
      nlinarith [norm_nonneg (point M R r w),norm_nonneg (dilateVector (point M R r w))]
    nlinarith [mul_le_mul_of_nonneg_left hs ha.le]
  calc
    _ ≤ (2*(1+‖point M R r w‖))^k * Real.exp (-(a/4)*‖point M R r w‖^2) :=
      mul_le_mul hp he (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_pow,mul_assoc]

end DirichletWeylBound.TernaryThetaHalfPointBounds
