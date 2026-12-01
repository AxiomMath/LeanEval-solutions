module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviLU
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviF25
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs

/-!
# ²E₆ Levi factor, `SL₃(F₂₅)`: regular `L·U`

A regular unit lower `L` times a regular unit upper `U` is diagonally conjugate to `L₀ c · U₀ u₁ u₂ t`
(`L₀` with subdiagonal `1, 1`), hence `Good` by `good_LU0` and the certificate `param_exists`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6G.LeviMat

open Matrix CFSG.LeanEval.Ore

variable {F : Type} [Field F]

local notation "M3" => Matrix (Fin 3) (Fin 3) F

theorem good_reg [Finite F] (hF : Nat.card F = 25) {L U : M3} (hL : RegUnitLower L)
    (hU : RegUnitUpper U) : Good (L * U) := by
  obtain ⟨hL0, hL1, hL2⟩ := hL
  obtain ⟨hU0, hU1, hU2⟩ := hU
  have hl1 : L 1 0 ≠ 0 := hL2 1 0 rfl
  have hl2 : L 2 1 ≠ 0 := hL2 2 1 rfl
  have hu1 : U 0 1 ≠ 0 := hU2 0 1 rfl
  have hu2 : U 1 2 ≠ 0 := hU2 1 2 rfl
  set Dg : M3 := !![1, 0, 0; 0, L 1 0, 0; 0, 0, L 1 0 * L 2 1] with hDg
  set Di : M3 := !![1, 0, 0; 0, (L 1 0)⁻¹, 0; 0, 0, (L 1 0 * L 2 1)⁻¹] with hDi
  have hDD : Dg * Di = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hDg, hDi, Matrix.mul_apply, Fin.sum_univ_three, hl1, hl2] <;> field_simp
  have hDD' : Di * Dg = 1 := mul_eq_one_comm.1 hDD
  have hDi_eq : Dg⁻¹ = Di := Matrix.inv_eq_right_inv hDD
  have hdet : IsUnit Dg.det := by
    rw [isUnit_iff_ne_zero]; simp [hDg, Matrix.det_fin_three, hl1, hl2]
  set c := L 2 0 / (L 1 0 * L 2 1)
  set u1 := U 0 1 * L 1 0
  set u2 := U 1 2 * L 2 1
  set t := U 0 2 * (L 1 0 * L 2 1)
  have eL : L = Dg * L0 c * Di := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hDg, hDi, L0, Matrix.mul_apply, Fin.sum_univ_three, c, hL1,
        hL0 0 1 (by decide), hL0 0 2 (by decide), hL0 1 2 (by decide)] <;> field_simp
  have eU : U = Dg * U0 u1 u2 t * Di := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hDg, hDi, U0, Matrix.mul_apply, Fin.sum_univ_three, u1, u2, t, hU1,
        hU0 1 0 (by decide), hU0 2 0 (by decide), hU0 2 1 (by decide)] <;> field_simp
  have eLU : L * U = Dg * (L0 c * U0 u1 u2 t) * Dg⁻¹ := by
    rw [eL, eU, hDi_eq]
    simp only [mul_assoc]
    rw [← mul_assoc Di Dg, hDD', one_mul]
  rw [eLU]
  refine good_conj hdet ?_
  obtain ⟨a1, γ, hD, hQ, hX, hγ⟩ :=
    param_exists hF c u1 u2 (mul_ne_zero hu1 hl1) (mul_ne_zero hu2 hl2)
  exact good_LU0 hD hQ hX hγ

end CFSG.LeanEval.Ore.TwistedE6G.LeviMat
