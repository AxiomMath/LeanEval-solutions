module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselCoefficientBounds

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselKScaledBandMass

open Complex MeasureTheory Set FourierBesselCoefficientBounds BesselKSpatialJets

lemma mass_integrand (ν z : ℂ) (A : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖z*radial ν A y‖^2/y^2 = ‖z‖^2*‖BesselK.K ν (A*y)‖^2/y := by
  rw [radial_eq ν A hy, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg y), mul_pow, mul_pow, Real.sq_sqrt hy.le]
  field_simp

/-- Exact invariance of the genuine weighted radial band mass under positive dilation. -/
theorem scale (ν z : ℂ) (A : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    bandMass ν z (A*c) (a/c) = bandMass ν z A a := by
  unfold bandMass
  calc
    _ = ∫ y in a/c..2*(a/c), c*(‖z*radial ν A (c*y)‖^2/(c*y)^2) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le (by linarith [div_pos ha hc] : a/c ≤ 2*(a/c))] at hy
      have hy0 : 0 < y := (div_pos ha hc).trans_le hy.1
      dsimp only
      rw [mass_integrand ν z (A*c) hy0, mass_integrand ν z A (mul_pos hc hy0)]
      rw [mul_assoc A c y]
      field_simp
    _ = c*(c⁻¹*∫ y in a..2*a, ‖z*radial ν A y‖^2/y^2) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun y : ℝ => ‖z*radial ν A y‖^2/y^2) hc.ne', smul_eq_mul]
      congr 2; field_simp
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- A fixed annulus at a genuinely nonvanishing large K argument controls every rescaled mode. -/
theorem exists_lower (ν : ℂ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ D : ℝ, 0 < D ∧ ∀ N : ℝ, 0 < N → ∀ z : ℂ,
      D*‖z‖^2 ≤ bandMass ν z (2*Real.pi*N) (R/N) := by
  obtain ⟨d,hd,X,hX,h⟩ := exists_bandMass_lower ν (a := 1) zero_lt_one
  let R := max 1 X
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R,le_max_left _ _,d/R*Real.exp (-(8*Real.pi)*R),by positivity,fun N hN z => ?_⟩
  have hb := h R (le_max_right _ _) z
  have he := scale ν z (2*Real.pi*R) (a := 1) (c := N/R) zero_lt_one (div_pos hN hR)
  have hA : (2*Real.pi*R)*(N/R)=2*Real.pi*N := by field_simp
  have ha : 1/(N/R)=R/N := by field_simp
  rw [hA,ha] at he
  rw [he]
  simpa only [mul_one, mul_comm (‖z‖^2)] using hb

end DirichletWeylBound.BesselKScaledBandMass
