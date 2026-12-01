module

public import Mathlib.Analysis.MellinInversion

set_option maxSynthPendingDepth 3

/-!
# Uniqueness of the Mellin transform on a vertical line

If `f` is Mellin convergent at `σ`, continuous at `x > 0`, and `mellin f (σ + i t) = 0` for all real `t`, then `f x = 0`.
(Fourier inversion applied to `u ↦ e^{-σu} f(e^{-u})`, whose Fourier transform vanishes.)
-/

@[expose] public section

open MeasureTheory Set Real Complex
open scoped FourierTransform

namespace DirichletWeylBound.POS.Unit.Xi

/-- Mellin uniqueness on a vertical line. -/
theorem eq_zero_of_mellin_eq_zero (σ : ℝ) (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x)
    (hf : MellinConvergent f σ) (h0 : ∀ t : ℝ, mellin f (σ + t * I) = 0)
    (hfx : ContinuousAt f x) : f x = 0 := by
  have hv : VerticalIntegrable (mellin f) σ := by
    have : (fun t : ℝ => mellin f (σ + t * I)) = 0 := funext h0
    simp only [VerticalIntegrable, this]
    exact integrable_zero _ _ _
  have := mellinInv_mellin_eq σ f hx hf hv hfx
  rw [← this]
  simp [mellinInv, h0]

end DirichletWeylBound.POS.Unit.Xi
