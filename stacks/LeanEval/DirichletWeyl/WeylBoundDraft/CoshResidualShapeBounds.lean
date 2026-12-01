module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLogMellinPhase

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.CoshResidualShapeBounds

lemma abs_self_le_sinh (v : ℝ) : |v|≤|Real.sinh v| := by
  by_cases hv : 0≤v
  · rw [abs_of_nonneg hv,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hv)]
    exact Real.self_le_sinh_iff.mpr hv
  · have hv' : v≤0 := le_of_not_ge hv
    rw [abs_of_nonpos hv',abs_of_nonpos (Real.sinh_nonpos_iff.mpr hv')]
    exact neg_le_neg (Real.sinh_le_self_iff.mpr hv')

/-- Uniform two-sided quadratic comparability of the exact residual on the unit interval. -/
theorem quadratic {v : ℝ} (hv : |v|≤1) :
    v^2/(Real.cosh 1)^2≤CoshResidualPhase.shape v ∧
      CoshResidualPhase.shape v≤(Real.cosh 1)^2*v^2 := by
  have hc : 1≤Real.cosh v := Real.one_le_cosh v
  have hcu : Real.cosh v≤Real.cosh 1 := Real.cosh_le_cosh.mpr (by simpa only [abs_one] using hv)
  have hlo : v^2≤Real.sinh v^2 := by
    have h := mul_self_le_mul_self (abs_nonneg v) (abs_self_le_sinh v)
    simpa only [←sq, sq_abs] using h
  have hup : Real.sinh v^2≤Real.cosh 1^2*v^2 := by
    have h := mul_self_le_mul_self (abs_nonneg (Real.sinh v)) (CoshLogMellinPhase.sinh_bound hv)
    nlinarith [sq_abs (Real.sinh v),sq_abs v]
  rw [CoshResidualPhase.shape_eq_tanh_sq,Real.tanh_eq_sinh_div_cosh,div_pow]
  constructor
  · exact div_le_div₀ (sq_nonneg (Real.sinh v)) hlo (by positivity) (by nlinarith)
  · apply (div_le_self (sq_nonneg (Real.sinh v)) (by nlinarith : 1≤Real.cosh v^2)).trans hup

/-- On a normalized physical annulus, the residual argument lies in a fixed positive interval. -/
theorem normalized_annulus {x U R d D v : ℝ} (hx : 0<x) (hU : 0<U)
    (hd : 0<d) (_hD : 0≤D) (hv : |v|≤1)
    (hl : d*R≤|v|) (hu : |v|≤D*R) (hR : 0≤R) (hscale : x*R^2=U) :
    d^2/(Real.cosh 1)^2≤(x/U)*CoshResidualPhase.shape v ∧
      (x/U)*CoshResidualPhase.shape v≤Real.cosh 1^2*D^2 := by
  obtain ⟨hlo,hup⟩ := quadratic hv
  have hvl : d^2*R^2≤v^2 := by
    have h := mul_self_le_mul_self (mul_nonneg hd.le hR) hl
    nlinarith [sq_abs v]
  have hvu : v^2≤D^2*R^2 := by
    have h := mul_self_le_mul_self (abs_nonneg v) hu
    nlinarith [sq_abs v]
  constructor
  · calc
      _ = (x/U)*(d^2*R^2/Real.cosh 1^2) := by
        field_simp
        nlinarith [hscale]
      _ ≤ (x/U)*(v^2/Real.cosh 1^2) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  · calc
      _ ≤ (x/U)*(Real.cosh 1^2*v^2) := mul_le_mul_of_nonneg_left hup (by positivity)
      _ ≤ (x/U)*(Real.cosh 1^2*(D^2*R^2)) := by gcongr
      _ = _ := by field_simp;nlinarith [hscale]

end DirichletWeylBound.CoshResidualShapeBounds
