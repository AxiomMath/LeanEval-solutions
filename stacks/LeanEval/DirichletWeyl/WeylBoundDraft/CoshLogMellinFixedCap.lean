module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLogMellinPhase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLogMellinVanDerCorput

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CoshLogMellinFixedCap
open Real Set

lemma sinh_bound {W v : ℝ} (hW : 0≤W) (hv : |v|≤W) :
    |Real.sinh v|≤Real.cosh W*|v| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w (_hw : w∈Icc (-W) W) => (Real.hasDerivAt_sinh w).hasDerivWithinAt)
    (fun w (hw : w∈Icc (-W) W) => show ‖Real.cosh w‖≤Real.cosh W from by
      rw [Real.norm_eq_abs,abs_of_pos (Real.cosh_pos w)]
      apply Real.cosh_le_cosh.mpr
      simpa only [abs_of_nonneg hW] using abs_le.mpr hw)
    (convex_Icc (-W) W) (by constructor <;> linarith : (0:ℝ)∈Icc (-W) W) (abs_le.mp hv)
  simpa only [Real.sinh_zero,sub_zero,Real.norm_eq_abs] using h

/-- The genuine curvature bound holds on any fixed compact interval, with its exact cosh loss. -/
theorem curvature_lower (y : ℝ) {W R v : ℝ} (hR : 0<R) (hRW : R≤W)
    (hv : v≠0) (hvR : |v|≤R) :
    2*|y|/(Real.cosh W^2*R^2)≤|CoshLogMellinPhase.curvature y v| := by
  have hs := Real.sinh_ne_zero.mpr hv
  have hc := (Real.cosh_pos v).ne'
  have hs2 : 0<Real.sinh v^2 := sq_pos_of_ne_zero hs
  have hcs : 0<Real.cosh W := Real.cosh_pos W
  have hsbound : |Real.sinh v|≤Real.cosh W*R :=
    (sinh_bound (hR.le.trans hRW) (hvR.trans hRW)).trans (mul_le_mul_of_nonneg_left hvR hcs.le)
  have hsupper : Real.sinh v^2≤Real.cosh W^2*R^2 := by
    have h := mul_self_le_mul_self (abs_nonneg (Real.sinh v)) hsbound
    nlinarith [sq_abs (Real.sinh v)]
  rw [CoshLogMellinPhase.curvature,abs_div,abs_mul,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (show 0≤Real.cosh v^2+Real.sinh v^2 from add_nonneg (sq_nonneg _) (sq_nonneg _)),
    abs_of_nonneg (sq_nonneg (Real.sinh v*Real.cosh v))]
  calc
    _ ≤ 2*|y|/(Real.sinh v)^2 := by gcongr
    _ = 2*|y| *(Real.cosh v)^2/(Real.sinh v*Real.cosh v)^2 := by field_simp
    _ ≤ _ := by gcongr;exact le_add_of_nonneg_right (sq_nonneg _)

lemma decay_factor {y R : ℝ} (W : ℝ) (hy : y≠0) (hR : 0<R) :
    (2*|y|/(Real.cosh W^2*R^2))^(-1/2:ℝ)≤Real.cosh W*R/Real.sqrt |y| := by
  have hy' : 0< |y| := abs_pos.mpr hy
  rw [←mul_pow,CoshLogMellinVanDerCorput.negative_half_div (by positivity)
    (mul_pos (Real.cosh_pos W) hR)]
  gcongr
  nlinarith [abs_nonneg y]

end DirichletWeylBound.CoshLogMellinFixedCap
