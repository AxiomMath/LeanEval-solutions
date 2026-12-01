module
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.PositiveGramCutoff

/-- The common positive-support Gram cutoff is exactly bounded by N/l. -/
theorem common {C l N : ℝ} (_hC : 0≤C) (hl : 0<l) (hN : 0<N)
    (h : C^2*(l/N)≤1/(l/N)) : C≤N/l := by
  have ha : 0<l/N := div_pos hl hN
  have hm := mul_le_mul_of_nonneg_right h ha.le
  rw [one_div_mul_cancel ha.ne'] at hm
  have hx : C*(l/N)≤1 := by nlinarith
  exact ((le_div_iff₀ ha).mpr hx).trans_eq (one_div_div _ _)

/-- Distinct seed scales have the sharper geometric-mean cutoff. -/
theorem pair {C l n m : ℝ} (hC : 0≤C) (hl : 0<l) (hn : 0<n) (hm : 0<m)
    (h : C^2*(l/n)≤1/(l/m)) : C≤Real.sqrt (n*m)/l := by
  rw [one_div_div] at h
  have h1 : C^2*l/n≤m/l := by simpa only [mul_div_assoc] using h
  have h2 := (div_le_iff₀ hn).mp h1
  have h3 : C^2*l≤m*n/l := h2.trans_eq (by ring)
  have h4 := (le_div_iff₀ hl).mp h3
  have hs : (C*l)^2≤(Real.sqrt (n*m))^2 := by
    rw [Real.sq_sqrt (mul_nonneg hn.le hm.le)]
    nlinarith
  exact (le_div_iff₀ hl).mpr ((sq_le_sq₀ (mul_nonneg hC hl.le) (Real.sqrt_nonneg _)).mp hs)

end DirichletWeylBound.PositiveGramCutoff
