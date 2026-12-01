module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshResidualPhase

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Real Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.CoshLogMellinPhase

/-- The exact spectral carrier plus the logarithmic residual Mellin phase. -/
def phase (T y v : ℝ) : ℝ := 2*T*v+y*Real.log (CoshResidualPhase.shape v)

def slope (T y v : ℝ) : ℝ := 2*T+y*(2/(Real.sinh v*Real.cosh v))

def curvature (y v : ℝ) : ℝ :=
  -2*y*((Real.cosh v)^2+(Real.sinh v)^2)/(Real.sinh v*Real.cosh v)^2

lemma hasDerivAt_phase (T y : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (phase T y) (slope T y v) v := by
  have h := ((hasDerivAt_id v).const_mul (2*T)).add ((CoshResidualPhase.hasDerivAt_log_shape hv).const_mul y)
  refine HasDerivAt.congr_deriv h ?_
  simp only [slope,mul_one]

lemma hasDerivAt_slope (T y : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (slope T y) (curvature y v) v := by
  have h := (hasDerivAt_const v (2*T)).add ((CoshResidualPhase.hasDerivAt_log_shape_slope hv).const_mul y)
  refine HasDerivAt.congr_deriv h ?_
  unfold curvature
  ring

lemma second_deriv (T y : ℝ) {v : ℝ} (hv : v ≠ 0) :
    iteratedDeriv 2 (phase T y) v=curvature y v := by
  have he : deriv (phase T y)=ᶠ[𝓝 v] slope T y := by
    filter_upwards [eventually_ne_nhds hv] with w hw
    exact (hasDerivAt_phase T y hw).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  rw [he.deriv_eq]
  exact (hasDerivAt_slope T y hv).deriv

lemma contDiffOn_phase (T y : ℝ) : ContDiffOn ℝ ∞ (phase T y) ({0}ᶜ : Set ℝ) := by
  have hlog : ContDiffOn ℝ ∞ (fun v => Real.log (CoshResidualPhase.shape v)) ({0}ᶜ : Set ℝ) :=
    CoshResidualPhase.contDiff_shape.contDiffOn.log
      (fun v hv => (CoshResidualPhase.shape_pos (by simpa only [mem_compl_iff,mem_singleton_iff] using hv)).ne')
  exact (contDiff_const.mul contDiff_id).contDiffOn.add (contDiffOn_const.mul hlog)

lemma sinh_bound {v : ℝ} (hv : |v| ≤ 1) : |Real.sinh v| ≤ Real.cosh 1*|v| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w (_hw : w ∈ Icc (-1:ℝ) 1) => (Real.hasDerivAt_sinh w).hasDerivWithinAt)
    (fun w (hw : w ∈ Icc (-1:ℝ) 1) => show ‖Real.cosh w‖≤Real.cosh 1 from by
      rw [Real.norm_eq_abs,abs_of_pos (Real.cosh_pos w)]
      apply Real.cosh_le_cosh.mpr
      simpa only [abs_one] using abs_le.mpr hw)
    (convex_Icc (-1:ℝ) 1) (by norm_num : (0:ℝ)∈Icc (-1:ℝ) 1) (abs_le.mp hv)
  simpa only [Real.sinh_zero,sub_zero,Real.norm_eq_abs] using h

/-- Exact second derivative lower bound on any small punctured interval. -/
theorem curvature_lower (y : ℝ) {R v : ℝ} (_hR : 0<R) (hR1 : R≤1)
    (hv : v≠0) (hvR : |v|≤R) :
    2*|y|/(Real.cosh 1^2*R^2) ≤ |curvature y v| := by
  have hs := Real.sinh_ne_zero.mpr hv
  have hc := (Real.cosh_pos v).ne'
  have hs2 : 0 < Real.sinh v^2 := sq_pos_of_ne_zero hs
  have hcs : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hsbound : |Real.sinh v| ≤ Real.cosh 1*R :=
    (sinh_bound (hvR.trans hR1)).trans (mul_le_mul_of_nonneg_left hvR hcs.le)
  have hsupper : Real.sinh v^2 ≤ Real.cosh 1^2*R^2 := by
    have h := mul_self_le_mul_self (abs_nonneg (Real.sinh v)) hsbound
    nlinarith [sq_abs (Real.sinh v)]
  rw [curvature,abs_div,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (show 0 ≤ Real.cosh v^2+Real.sinh v^2 from add_nonneg (sq_nonneg _) (sq_nonneg _)),
    abs_of_nonneg (sq_nonneg (Real.sinh v*Real.cosh v))]
  calc
    _ ≤ 2*|y|/(Real.sinh v)^2 := by gcongr
    _ = 2*|y| *(Real.cosh v)^2/(Real.sinh v*Real.cosh v)^2 := by field_simp
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)

end DirichletWeylBound.CoshLogMellinPhase
