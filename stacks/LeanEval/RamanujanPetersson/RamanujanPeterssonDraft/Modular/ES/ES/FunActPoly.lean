module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.FunAct
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.ES.W10Basis

set_option maxSynthPendingDepth 3

/-!
# `polyAct` is the restriction of the function action to polynomials
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

theorem fa_eval (M : Mat2) (P : ℂ[X]) (hP : P ∈ V10) (z : ℂ) (hz : jj M z ≠ 0) :
    fa M (fun w => P.eval w) z = (polyAct M P).eval z := by
  have e : fa M (fun w => P.eval w) z = jj M z ^ 10 * P.eval (((M 0 0 : ℂ) * z + M 0 1) / jj M z) :=
    rfl
  rw [e]
  conv_lhs => rw [sum_form P hP]
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk, eval_finset_sum, eval_mul, eval_C, eval_pow,
    eval_X, eval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ 10 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have : jj M z ^ 10 = jj M z ^ i * jj M z ^ (10 - i) := by rw [← pow_add]; congr 1; omega
  unfold jj at *
  rw [this, div_pow]
  field_simp

theorem faAlg_eval (ξ : HeckeAlg) (P : ℂ[X]) (hP : P ∈ V10) (z : ℂ)
    (h : ∀ M ∈ ξ.coeff.support, jj M z ≠ 0) :
    faAlg ξ (fun w => P.eval w) z = (algAct ξ P).eval z := by
  unfold faAlg algAct
  rw [LinearMap.sum_apply, eval_finset_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [LinearMap.smul_apply, fa_eval M P hP z (h M hM)]
  simp [Polynomial.smul_eq_C_mul]

end RamanujanPetersson
