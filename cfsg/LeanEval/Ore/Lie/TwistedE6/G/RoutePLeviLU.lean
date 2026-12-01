module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviConj
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# ²E₆ Levi factor, `SL₃`: the `L·U` family

For `L₀ = [[1,0,0],[1,1,0],[c,1,1]]`, `U₀ = [[1,u₁,t],[0,1,u₂],[0,0,1]]` and an admissible `a₁`
(`RoutePLeviF25.param_exists`): `B = L₀ u`, `C = u⁻¹ U₀` with `u = [[1,a₁,b],[0,1,a₂],[0,0,1]]`,
`a₂ = a₁ / D`, `b = a₁ a₂ (1 - c)`; `B` is unipotent and `C` is `SL₃`-conjugate to `B⁻¹`
(`conj_of_cube`), so `L₀ U₀ = B C` is `Good`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6G.LeviMat

open Matrix

variable {F : Type} [Field F]

local notation "M3" => Matrix (Fin 3) (Fin 3) F

@[expose] def L0 (c : F) : M3 := !![1, 0, 0; 1, 1, 0; c, 1, 1]
@[expose] def U0 (u1 u2 t : F) : M3 := !![1, u1, t; 0, 1, u2; 0, 0, 1]

theorem good_LU0 {c u1 u2 t a1 γ : F} (hD : a1 * (c * c - c) - 1 ≠ 0)
    (hQ : a1 * ((c * c - c) * u2) - a1 - u2 ≠ 0) (hX : u1 - a1 ≠ 0)
    (hγ : γ ^ 3 = 0 - (u1 - a1) * ((a1 * ((c * c - c) * u2) - a1 - u2) *
        (a1 * ((c * c - c) * u2) - a1 - u2) * ((a1 * (c * c - c) - 1) * (a1 * (c * c - c) - 1)))) :
    Good (L0 c * U0 u1 u2 t) := by
  set D := a1 * (c * c - c) - 1 with hDdef
  set Q := a1 * ((c * c - c) * u2) - a1 - u2 with hQdef
  set a2 := a1 / D with ha2
  set b := a1 * a2 * (1 - c) with hb
  set uM : M3 := !![1, a1, b; 0, 1, a2; 0, 0, 1] with huM
  set uI : M3 := !![1, -a1, a1 * a2 - b; 0, 1, -a2; 0, 0, 1] with huI
  have huu : uM * uI = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [huM, huI, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  set B := L0 c * uM with hB
  set C := uI * U0 u1 u2 t with hC
  have hBC : B * C = L0 c * U0 u1 u2 t := by
    rw [hB, hC, mul_assoc, ← mul_assoc uM, huu, one_mul]
  have hN : B - 1 = !![0, a1, b; 1, a1, b + a2; c, c * a1 + 1, c * b + a2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hB, L0, huM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hB3 : (B - 1) ^ 3 = 0 := by
    rw [hN, pow_succ, pow_succ, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hb, ha2] <;> field_simp <;> ring
  have hBd : B.det = 1 := by
    rw [hB, det_mul]; simp [L0, huM, Matrix.det_fin_three]
  have hCN : C - 1 = !![0, u1 - a1, t - a1 * u2 + (a1 * a2 - b); 0, 0, u2 - a2; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hC, U0, huI, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hC3 : (C - 1) ^ 3 = 0 := by
    rw [hCN, pow_succ, pow_succ, pow_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hfB : (frame B (Pi.single 0 1)).det = a2 * (c * c - c) - 1 := by
    rw [Matrix.det_fin_three]
    simp [frame, hN, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply]
    ring
  have hfC : (frame C (Pi.single 2 1)).det = (u1 - a1) * ((u2 - a2) * (u2 - a2)) := by
    rw [Matrix.det_fin_three]
    simp [frame, hCN, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply]
    ring
  have e1 : a2 * (c * c - c) - 1 = D⁻¹ := by rw [ha2]; field_simp; ring
  have e2 : u2 - a2 = Q / D := by rw [ha2, hQdef]; field_simp; ring
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    have : (u1 - a1) * (Q * Q * (D * D)) = 0 := by
      linear_combination hγ
    rcases mul_eq_zero.1 this with h | h
    · exact hX h
    · rcases mul_eq_zero.1 h with h | h
      · exact hQ (mul_self_eq_zero.1 h)
      · exact hD (mul_self_eq_zero.1 h)
  obtain ⟨n, hn, hCn⟩ := conj_of_cube (inv_unip hB3) hC3 (Pi.single 0 1) (Pi.single 2 1)
    (γ := γ / D) (div_ne_zero hγ0 hD)
    (by rw [frame_inv_det hB3, hfB, e1]; exact neg_ne_zero.2 (inv_ne_zero hD))
    (by
      rw [frame_inv_det hB3, hfB, e1, hfC, e2, div_pow, hγ]
      field_simp
      ring)
  refine ⟨B, n, hB3, hBd, hn, ?_⟩
  rw [← hBC, hCn]
  simp only [mul_assoc]

end CFSG.LeanEval.Ore.TwistedE6G.LeviMat
