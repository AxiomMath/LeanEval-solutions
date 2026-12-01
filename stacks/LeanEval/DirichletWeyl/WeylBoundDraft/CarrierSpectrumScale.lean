module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.CarrierSpectrumScale

/-- The actual width and cubic-phase budgets give an explicit third-power conductor loss
per transverse derivative; no analytic error estimate is assumed. -/
lemma polynomial {Q Δ x B : ℝ} (hQ : 1≤Q) (hΔ0 : 0≤Δ) (hΔ : Δ≤Q)
    (_hB : 0≤B) (hx : |x|≤B*Q^2) (N : ℕ) :
    (Δ*(1+|x|))^N≤(B+1)^N*Q^(3*N) := by
  have hq2 : 1≤Q^2 := by nlinarith
  have hx' : 1+|x|≤(B+1)*Q^2 := by nlinarith
  have hs : Δ*(1+|x|)≤(B+1)*Q^3 := by
    calc
      _ ≤ Q*((B+1)*Q^2) := mul_le_mul hΔ hx' (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ((B+1)*Q^3)^N := pow_le_pow_left₀ (by positivity) hs N
    _ = _ := by rw [mul_pow,pow_mul]

end DirichletWeylBound.CarrierSpectrumScale
