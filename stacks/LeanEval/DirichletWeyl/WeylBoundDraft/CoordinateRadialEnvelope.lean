module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoordinateIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CoordinateRadialEnvelope
open ProductMellin CoordinateIntegral

/-- The distinguished coordinate retains its full Euclidean size. -/
theorem abs_le_norm {d : ℕ} (j : Fin (d+1)) (r : ℝ) (u : Fin d → ℝ) :
    |r| ≤ ‖insert j r u‖ := by
  simpa [CoordinateIntegral.insert,Real.norm_eq_abs] using PiLp.norm_apply_le (insert j r u) j

/-- The remaining sup norm is bounded by the original Euclidean norm. -/
theorem norm_le_norm {d : ℕ} (j : Fin (d+1)) (r : ℝ) (u : Fin d → ℝ) :
    ‖u‖ ≤ ‖insert j r u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa [CoordinateIntegral.insert] using PiLp.norm_apply_le (insert j r u) (j.succAbove i)

/-- On a genuine horizontal edge, radial decay gives both an arbitrary radius
saving and an independent integrable envelope in the remaining coordinates. -/
theorem bound {d : ℕ} (j : Fin (d+1)) (r R : ℝ) (u : Fin d → ℝ)
    (n N m : ℕ) (hR : 0<R) (hr : R≤|r|) (W : Space (d+1) → ℂ) (B : ℝ)
    (hb : (1+‖insert j r u‖)^(n+N+m)*‖W (insert j r u)‖≤B) :
    (1+‖insert j r u‖)^n*‖W (insert j r u)‖≤B/R^N/(1+‖u‖)^m := by
  apply (le_div_iff₀ (by positivity : 0<(1+‖u‖)^m)).mpr
  apply (le_div_iff₀ (by positivity : 0<R^N)).mpr
  calc
    _ ≤ ((1+‖insert j r u‖)^n*‖W (insert j r u)‖)*(1+‖insert j r u‖)^m*
        (1+‖insert j r u‖)^N := by
      gcongr
      · exact (norm_le_norm j r u).trans (by linarith)
      · exact (hr.trans (abs_le_norm j r u)).trans (by linarith)
    _ = (1+‖insert j r u‖)^(n+N+m)*‖W (insert j r u)‖ := by
      simp only [pow_add];ring
    _ ≤ B := hb

/-- The transverse envelope is integrable in its actual sup-norm coordinates,
without replacing their product Lebesgue measure by another normalization. -/
theorem integrable_envelope (d : ℕ) :
    Integrable (fun u : Fin d → ℝ => 1/(1+‖u‖)^(d+1)) := by
  have h : Integrable (fun u : Fin d → ℝ => (1+‖u‖)^(-((d+1 : ℕ) : ℝ))) := integrable_one_add_norm
    (by simp : (Module.finrank ℝ (Fin d → ℝ) : ℝ) < ((d+1 : ℕ) : ℝ))
  simpa only [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div] using h

/-- Polynomial complex-line and scalar-frequency growth reduces to radial growth
with a constant uniform on a bounded set of real contours. -/
theorem line_weight {d : ℕ} (ρ : Fin d → ℝ) (H : ℝ) (hH : 0≤H) (hρ : ‖ρ‖≤H)
    (t : Space d) (y : ℝ) (n : ℕ) :
    (1+‖verticalLine ρ t‖+|y|)^n ≤ (2+H)^n*(1+|y|)^n*(1+‖t‖)^n := by
  have hl : ‖verticalLine ρ t‖≤H+‖t‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    calc
      ‖verticalLine ρ t i‖≤|ρ i|+|t i| := by
        simpa [verticalLine] using norm_add_le ((ρ i):ℂ) ((t i:ℂ)*I)
      _ ≤ H+‖t‖ := add_le_add
        ((show |ρ i|≤‖ρ‖ from by simpa only [Real.norm_eq_abs] using norm_le_pi_norm ρ i).trans hρ)
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t i)
  have hb : 1+‖verticalLine ρ t‖+|y|≤(2+H)*(1+|y|)*(1+‖t‖) := by
    nlinarith [norm_nonneg t,norm_nonneg (verticalLine ρ t),abs_nonneg y,
      mul_nonneg hH (abs_nonneg y),mul_nonneg hH (norm_nonneg t),
      mul_nonneg (abs_nonneg y) (norm_nonneg t),
      mul_nonneg hH (mul_nonneg (abs_nonneg y) (norm_nonneg t))]
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : 0≤1+‖verticalLine ρ t‖+|y|) hb n

end DirichletWeylBound.CoordinateRadialEnvelope
