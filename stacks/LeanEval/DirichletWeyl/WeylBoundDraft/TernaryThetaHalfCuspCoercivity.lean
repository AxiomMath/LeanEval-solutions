module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSelectedDilation
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCuspCoercivity

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfCuspCoercivity
open UpperHalfPlane Matrix TernaryThetaSelectedDilation TernaryThetaMajorant
open scoped MatrixGroups

lemma continuous_halfSource : Continuous halfSource := by
  apply continuous_induced_rng.mpr
  exact UpperHalfPlane.continuous_coe.div_const 2

lemma norm_dilate_lower (w : Fin 3→ℝ) : ‖w‖≤2*‖dilateVector w‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h := norm_le_pi_norm (dilateVector w) i
  have hn : 0≤‖![w 0,2*w 1,w 2/2]‖ := norm_nonneg _
  fin_cases i <;> simp [dilateVector,Real.norm_eq_abs] at h ⊢
  all_goals linarith only [h,hn]

/-- Genuine cusp coercivity of the rational half-source transform on every original integral tile. -/
lemma tile_lower (σ : SL(2,ℤ)) :
    ∃c : ℝ,0<c ∧ ∀z : ℍ,|z.re|≤1/2 → 1≤z.im → ∀w : Fin 3→ℝ,
      c*‖w‖^2≤z.im^2*majorant (halfSource (σ • z)) w := by
  obtain ⟨c,hc,h⟩ := TernaryThetaCuspCoercivity.tile_lower σ
  refine ⟨c/4,by positivity,?_⟩
  intro z hx hy w
  have hn := norm_dilate_lower w
  have hs : ‖w‖^2≤4*‖dilateVector w‖^2 := by
    nlinarith [norm_nonneg w,norm_nonneg (dilateVector w)]
  have hh := h z hx hy (dilateVector w)
  rw [majorant_dilate] at hh
  nlinarith [mul_le_mul_of_nonneg_left hs hc.le]

end DirichletWeylBound.TernaryThetaHalfCuspCoercivity
