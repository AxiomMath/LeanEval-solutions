module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.Eichler
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.PosDet

set_option maxSynthPendingDepth 3

/-!
# Phases of the coefficients of the period polynomial

For `r = Δ̃ - Δ̃|S`: `Δ̃(z) = i (2π)¹¹/10! ∫_z^{i∞} Δ(w)(w - z)¹⁰ dw` (both sides have 11th derivative
`(2πi)¹¹ Δ` and tend to `0` at `i∞`), hence by `Δ|S = Δ`
`r(X) = i (2π)¹¹/10! ∫_0^{i∞} Δ(w)(X - w)¹⁰ dw`, and the coefficient of `X^{10-j}` is
`-(−i)ʲ (2π)¹¹/10! · binom(10, j) ∫_0^∞ Δ(it) tʲ dt`, which is `-(−i)ʲ` times a positive real
since `Δ(it) = e^{-2πt} ∏ (1 - e^{-2πnt})²⁴ > 0` (`ModularForm.discriminant_eq_q_prod`).
(Alternative without integrals: `g(t) = Δ̃(it)` has `g⁽¹¹⁾ = (-2π)¹¹ Δ(it) < 0`... and `g⁽ᵏ⁾ → 0`.)
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

/-- **Node B4-7.** -/
theorem period_coeff_phase {r : ℂ[X]} (hrV : r ∈ V10)
    (hr : ∀ z : ℂ, 0 < z.im → etilde z - z ^ 10 * etilde (-1 / z) = r.eval z) :
    ∀ j ≤ 10, ∃ c : ℝ, 0 < c ∧ r.coeff (10 - j) = -(-Complex.I) ^ j * c := by
  obtain ⟨c, hc0, hc⟩ := etilde_period
  have : r = periodPoly (fun j => -(-Complex.I) ^ j * c j) := by
    apply eq_of_eval_eq_on_upper
    intro z hz
    rw [periodPoly_eval, ← hr z hz, hc z hz]
  intro j hj
  refine ⟨c j, hc0 j hj, ?_⟩
  rw [this, periodPoly_coeff _ hj]

end RamanujanPetersson
