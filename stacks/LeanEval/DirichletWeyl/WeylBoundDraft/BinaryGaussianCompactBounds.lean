module
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryGaussianCoordinates

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryGaussianCompactBounds
open UpperHalfPlane Set BinaryGaussianCoordinates

/-- An explicit positive coordinate bound for the original binary cusp form. -/
def budget (z : ℍ) : ℝ := 2*z.im+(2*z.re^2+1)/z.im

lemma budget_pos (z : ℍ) : 0<budget z := by
  unfold budget
  positivity

lemma continuous_budget : Continuous budget := by
  unfold budget
  exact (continuous_const.mul continuous_im).add
    (((continuous_const.mul (continuous_re.pow 2)).add continuous_const).div continuous_im
      (fun z => z.im_pos.ne'))

lemma quadratic_budget (z : ℍ) (v : Space) : ‖v‖^2≤budget z*quadratic z v := by
  have hy := z.im_pos
  have hQ : 0≤quadratic z v := by rw [←norm_coordinates]; positivity
  have hu : (v 0+z.re*v 1)^2≤z.im*quadratic z v := by
    unfold quadratic
    field_simp
    nlinarith [sq_nonneg (z.im*v 1)]
  have hv : z.im*(v 1)^2≤quadratic z v := by
    unfold quadratic
    exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hy.le)
  have hx : (v 0)^2≤2*(v 0+z.re*v 1)^2+2*z.re^2*(v 1)^2 := by
    nlinarith [sq_nonneg (v 0+2*z.re*v 1)]
  have hw := mul_le_mul_of_nonneg_left hv (show 0≤2*z.re^2+1 by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  unfold budget
  apply (mul_le_mul_iff_right₀ hy).mp
  field_simp
  nlinarith

/-- A genuine uniform ellipticity constant on every compact subset of the original upper half-plane. -/
lemma compact_lower {K : Set ℍ} (hK : IsCompact K) :
    ∃ c : ℝ, 0<c ∧ ∀ z∈K, ∀ v : Space, c*‖v‖^2≤quadratic z v := by
  by_cases hn : K.Nonempty
  · obtain ⟨z₀,hz₀,hmax⟩ := hK.exists_isMaxOn hn continuous_budget.continuousOn
    refine ⟨(budget z₀)⁻¹,inv_pos.mpr (budget_pos z₀),?_⟩
    intro z hz v
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ (budget_pos z₀)).mpr
    have hQ : 0≤quadratic z v := by rw [←norm_coordinates]; positivity
    exact (quadratic_budget z v).trans ((mul_le_mul_of_nonneg_right (hmax hz) hQ).trans_eq (mul_comm _ _))
  · refine ⟨1,by norm_num,?_⟩
    intro z hz
    exact (hn ⟨z,hz⟩).elim

end DirichletWeylBound.BinaryGaussianCompactBounds
