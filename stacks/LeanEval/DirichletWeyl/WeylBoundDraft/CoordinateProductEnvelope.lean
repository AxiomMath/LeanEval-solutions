module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoordinateRadialEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CoordinateProductEnvelope
open ProductMellin CoordinateIntegral

/-- Coordinate-product radial envelope keeps an integrable factor in both the
moving coordinate and all remaining coordinates, with an independent exterior saving. -/
theorem bound {d : ℕ} (j : Fin (d+1)) (r R : ℝ) (u : Fin d → ℝ)
    (n N a b : ℕ) (hR : 0<R) (hr : R≤1+‖insert j r u‖)
    (W : Space (d+1) → ℂ) (B : ℝ)
    (hb : (1+‖insert j r u‖)^(n+N+a+b)*‖W (insert j r u)‖≤B) :
    (1+‖insert j r u‖)^n*‖W (insert j r u)‖≤
      B/R^N/(1+|r|)^a/(1+‖u‖)^b := by
  apply (le_div_iff₀ (by positivity : 0<(1+‖u‖)^b)).mpr
  apply (le_div_iff₀ (by positivity : 0<(1+|r|)^a)).mpr
  apply (le_div_iff₀ (by positivity : 0<R^N)).mpr
  calc
    _ ≤ (((1+‖insert j r u‖)^n*‖W (insert j r u)‖)*(1+‖insert j r u‖)^b)*
        (1+‖insert j r u‖)^a*(1+‖insert j r u‖)^N := by
      gcongr
      · exact (CoordinateRadialEnvelope.norm_le_norm j r u).trans (by linarith)
      · exact CoordinateRadialEnvelope.abs_le_norm j r u
    _ = (1+‖insert j r u‖)^(n+N+a+b)*‖W (insert j r u)‖ := by
      simp only [pow_add];ring
    _ ≤ B := hb

end DirichletWeylBound.CoordinateProductEnvelope
