module

public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

/-!
# The exponent identity behind the `S`-law of a Poisson class

Pure `ℂ`-algebra: with `σ = −1/t`, `Im σ = b/(t(t − 2bI))` (`b = Im t`), the exponents of the dual Gaussian of the
`A`-Poisson summation on the `S`-transformed side equal those of the class `vS` at `τ`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open Complex

theorem expo_algebra (p I t b x y N v0 v1 R n : ℂ) (ht : t ≠ 0) (hb : b ≠ 0) (hN : N ≠ 0)
    (hht : t - 2 * b * I ≠ 0) :
    (2 * p * I * ((v0 / 2 * (-t⁻¹) + v1 / 2) * (v0 / 2 * (x ^ 2 + y ^ 2))) +
        (-p * (y ^ 2 / (b / (t * (t - 2 * b * I)))) * (v0 / 2 * (-t⁻¹) + v1 / 2) ^ 2) +
        2 * p * I * (R ^ 2 * (-t⁻¹) / (16 * N ^ 2) - (2 * (v0 / 2 * (-t⁻¹) + v1 / 2) * x) * R / (4 * N)) +
        (-p * I * (R * (-t⁻¹) - 2 * N * (2 * (v0 / 2 * (-t⁻¹) + v1 / 2) * x)) ^ 2 / (8 * N ^ 2 * (-t⁻¹))) +
        (2 * p * I * (-n) * ((R * (-t⁻¹) - 2 * N * (2 * (v0 / 2 * (-t⁻¹) + v1 / 2) * x)) / (8 * N ^ 2 * (-t⁻¹))) +
          p * I * (-n) ^ 2 * (-1 / (8 * N ^ 2 * (-t⁻¹))))) =
    (2 * p * I * ((v1 / 2 * t - v0 / 2) * (v1 / 2 * (x ^ 2 + y ^ 2))) +
        (-p * (y ^ 2 / b) * (v1 / 2 * t - v0 / 2) ^ 2) +
        2 * p * I * (-R * n / (8 * N ^ 2)) +
        (2 * p * I * t * (n / (4 * N)) ^ 2 - 2 * p * I * (2 * (v1 / 2 * t - v0 / 2) * x) * (n / (4 * N)))) := by
  field_simp
  ring

end DirichletWeylBound.POS.Unit.Xi
