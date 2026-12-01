module

public import Mathlib.LinearAlgebra.Trace
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.Action
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.TraceVHelper
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.TraceVAux

set_option maxSynthPendingDepth 3

/-!
# `tr(T̃ | V10)` via conjugacy classes and class numbers

`tr(M | V10) = p₁₀(tr M, det M)` (`= symTrace 10`), so (C) gives
`tr(ξ | V10) = ∑_X w(X) p₁₀(t_X, n)`; with the bijection `[[a, b], [c, d]] ↔ cx² + (d - a)xy - by²`
between matrices of determinant `n`, trace `t` and quadratic forms of discriminant `t² - 4n`,
`∑_{X : tr X = ±t} w(X) = -2 H(4n - t²)` (`t ≠ 0`), `-H(4n)` (`t = 0`), with the extended
`H` (`hurwitzExt`; Popa–Zagier (HD)).
-/

@[expose] public section

namespace RamanujanPetersson

open Finset Polynomial

/-- **Node B3a.** `tr(M | V10) = p₁₀(tr M, det M)`. -/
theorem trace_polyAct (M : Mat2) :
    LinearMap.trace ℂ V10 ((polyAct M).restrict (fun P _ => polyAct_mem_V10 M P)) =
      (symTrace 10 M.trace M.det : ℂ) := by
  exact trace_polyAct_eq M _

/-- **Node B3.** Under (C), `tr(ξ | V10) = -∑_t p₁₀(t, n) H_ext(4n - t²)`. -/
theorem trace_V10_eq_classSum (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hS : SupportedDet n ξ)
    (hC : PropC n ξ) :
    LinearMap.trace ℂ V10 ((algAct ξ).restrict (fun P _ => algAct_mem_V10 ξ P)) =
      -∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n),
        (symTrace 10 t n : ℂ) * (hurwitzExt (4 * n - t ^ 2) : ℂ) := by
  rw [trace_algAct]
  have h1 : ∀ M ∈ ξ.coeff.support,
      (ξ.coeff M : ℂ) * LinearMap.trace ℂ V10 ((polyAct M).restrict (fun P _ => polyAct_mem_V10 M P))
        = ((ξ.coeff M * (symTrace 10 M.trace n : ℚ) : ℚ) : ℂ) := by
    intro M hM
    rw [trace_polyAct_eq, hS M hM]
    push_cast; rfl
  rw [Finset.sum_congr rfl h1, ← Rat.cast_sum, class_sum_trace n hn ξ hS hC]
  push_cast
  rfl

end RamanujanPetersson
