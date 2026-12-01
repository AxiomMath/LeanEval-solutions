module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ConformalGradient
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientEnergyCoordinates
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MobiusGradient
open Complex UpperHalfPlane CompactEuclideanGreen CompactQuotientGreen
open CompactQuotientEnergy CompactQuotientEnergyCoordinates

/-- Exact gradient covariance for the genuine upper-half-plane action. -/
theorem flatEnergy_smul (F : ℍ → ℂ) (g : GL (Fin 2) ℝ)
    (hg : 0 < g.val.det) (z : ℍ)
    (hF : DifferentiableAt ℝ (coord F) (g • z : ℍ)) :
    flatEnergy (fun w => F (g • w)) z =
      ‖(g.val.det : ℂ) / denom g z ^ 2‖ ^ 2 * flatEnergy F (g • z : ℍ) := by
  let m : ℂ → ℂ := fun w => ↑(g • ofComplex w)
  have he : coord (fun w => F (g • w)) = coord F ∘ m := by
    ext w
    simp [coord, m]
  have hm := (hasStrictDerivAt_smul hg z).hasStrictFDerivAt.restrictScalars ℝ
  rw [flatEnergy, he]
  simpa [D, flatEnergy, m] using
    ConformalGradient.norm_sq_comp (by simpa [m] using hF) hm.hasFDerivAt

/-- The hyperbolic factor cancels the genuine conformal derivative scale. -/
theorem scale_height (g : GL (Fin 2) ℝ) (z : ℍ) :
    z.im ^ 2 * ‖(g.val.det : ℂ) / denom g z ^ 2‖ ^ 2 = (g • z).im ^ 2 := by
  rw [im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  change z.im ^ 2 * ‖(g.val.det : ℂ) / denom g z ^ 2‖ ^ 2 =
    (|g.val.det| * z.im / ‖denom g z‖ ^ 2) ^ 2
  simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_pow]
  ring

/-- Actual hyperbolic energy density is covariant under every positive-determinant matrix. -/
theorem energyDensity_smul (F : ℍ → ℂ) (g : GL (Fin 2) ℝ)
    (hg : 0 < g.val.det) (z : ℍ)
    (hF : DifferentiableAt ℝ (coord F) (g • z : ℍ)) :
    energyDensity (fun w => F (g • w)) z = energyDensity F (g • z) := by
  change z.im ^ 2 * flatEnergy (fun w => F (g • w)) z =
    (g • z).im ^ 2 * flatEnergy F (g • z : ℍ)
  rw [flatEnergy_smul F g hg z hF, ← mul_assoc, scale_height]

end DirichletWeylBound.MobiusGradient
