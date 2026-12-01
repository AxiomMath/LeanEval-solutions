module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.W10Basis
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.Eichler
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.PeriodAlg
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.PeriodPositive
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.TauReal

set_option maxSynthPendingDepth 3

/-!
# The period polynomial of `Δ` and its Hecke equivariance

`r(X) = Δ̃(X) - X¹⁰ Δ̃(-1/X)` (a polynomial of degree `≤ 10`, `Δ̃` the Eichler integral, see
`Eichler.lean`) satisfies: `r ∈ W10` and `r|ξ = τ(n) r` under (A) (`PeriodAlg.lean`), and
`r.coeff (10 - j) = -(-i)ʲ c_j` with `c_j > 0` (`PeriodPositive.lean`; numerically
`r = 0.989 X¹⁰ ...`: `-0.989 X¹⁰ + 6.156 i X⁹ + 18.99 X⁸ - 38.48 i X⁷ - 56.97 X⁶ + 64.64 i X⁵ ...`).
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

/-- The period polynomial of `Δ`: a Hecke eigenvector in `W10` with explicit coefficient phases
(`r.coeff (10 - j) = -(-i)ʲ c_j`, `c_j > 0`; the even-`j` coefficients are real, the odd-`j` ones
purely imaginary, all nonzero). -/
theorem exists_period_poly :
    ∃ r : ℂ[X], r ∈ W10 ∧
      (∀ (n : ℕ) (ξ : HeckeAlg), 1 ≤ n → SupportedDet n ξ → PropA n ξ →
        algAct ξ r = tau n • r) ∧
      ∀ j ≤ 10, ∃ c : ℝ, 0 < c ∧ r.coeff (10 - j) = -(-Complex.I) ^ j * c := by
  obtain ⟨r, hrV, hr⟩ := etilde_sub_S
  exact ⟨r, period_mem_W10 hrV hr, fun n ξ hn hS hA => period_eigen hrV hr n ξ hn hS hA,
    period_coeff_phase hrV hr⟩

end RamanujanPetersson
