module

public import LeanEval.Ore.Lie.POmegaPlus.Piv.Mk

/-!
# Eichler maps in `mk`-coordinates, and the shape of `M` with pivot `1` and Schur complement `−1`
-/

public section

namespace CFSG.LeanEval.Ore.Piv

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem eich_f0_mk_plus (a b : K) (v w : Fin n ⊕ Fin n → K) :
    eichFun_plus (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (mk n 0 0 w) (mk n a b v) =
      mk n a (b - Bp v w - StatedQuadPlus n K w * a) (v + a • w) := by
  unfold eichFun_plus
  rw [Bp_f0_right, mk_inl0, Bp_mk, quad_mk, mk_f0, mk_smul, mk_smul, mk_smul, mk_add, mk_sub, mk_sub]
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, smul_zero, sub_zero, one_mul]

theorem eich_e0_mk_plus (a b : K) (v w : Fin n ⊕ Fin n → K) :
    eichFun_plus (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (mk n 0 0 w) (mk n a b v) =
      mk n (a - Bp v w - StatedQuadPlus n K w * b) b (v + b • w) := by
  unfold eichFun_plus
  rw [Bp_e0_right, mk_inr0, Bp_mk, quad_mk, mk_e0, mk_smul, mk_smul, mk_smul, mk_add, mk_sub, mk_sub]
  simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, smul_zero, sub_zero, one_mul]

theorem Bp_f0_mk00 (w : Fin n ⊕ Fin n → K) : Bp (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (mk n 0 0 w) = 0 := by
  rw [Bp_f0_left, mk_inl0]

theorem Bp_e0_mk00 (w : Fin n ⊕ Fin n → K) : Bp (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (mk n 0 0 w) = 0 := by
  rw [Bp_e0_left, mk_inr0]

theorem quad_mk00 (w : Fin n ⊕ Fin n → K) : StatedQuadPlus (n + 1) K (mk n 0 0 w) = StatedQuadPlus n K w := by
  rw [quad_mk]; ring

end CFSG.LeanEval.Ore.Piv
