module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviReg
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Algebra.CharP.Lemmas

/-!
# ²E₆ Levi factor: `SL₃(F₂₅)` matrix statements

`sl3_factor_noncentral`: every non-central `A ∈ SL₃(F)`, `|F| = 25`, is `B (n B⁻¹ n⁻¹)` with
`B⁵ = 1`, `n ∈ SL₃(F)` (transvections by `hT`, the rest via `regular_LU_ge4` and `good_reg`).
`sl3_LU_factor`: the same for every product `L U` of unit lower/upper triangular matrices.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6G.LeviMat

open Matrix CFSG.LeanEval.Ore
open scoped MatrixGroups

variable {F : Type} [Field F]

local notation "M3" => Matrix (Fin 3) (Fin 3) F

theorem unip_pow5 [CharP F 5] {B : M3} (hB : (B - 1) ^ 3 = 0) : B ^ 5 = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := sub_pow_char_of_commute (R := M3) 5 (Commute.one_right B)
  rw [one_pow, show (B - 1) ^ 5 = (B - 1) ^ 3 * (B - 1) ^ 2 by rw [← pow_add], hB, zero_mul] at h
  exact (sub_eq_zero.1 h.symm)

theorem coe_inv_SL (A : SL(3, F)) : ((A⁻¹ : SL(3, F)) : M3) = (A : M3)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem sl_of_good [CharP F 5] {A : SL(3, F)} (h : Good (A : M3)) :
    ∃ B n : SL(3, F), B ^ 5 = 1 ∧ A = B * (n * B⁻¹ * n⁻¹) := by
  obtain ⟨B, n, hB, hBd, hn, hA⟩ := h
  set B' : SL(3, F) := ⟨B, hBd⟩
  set n' : SL(3, F) := ⟨n, hn⟩
  refine ⟨B', n', Subtype.ext ?_, Subtype.ext ?_⟩
  · change ((B' ^ 5 : SL(3, F)) : M3) = ((1 : SL(3, F)) : M3)
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
    exact unip_pow5 hB
  · change (A : M3) = ((B' * (n' * B'⁻¹ * n'⁻¹) : SL(3, F)) : M3)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, coe_inv_SL, coe_inv_SL, hA]
    simp only [B', n', mul_assoc]

/-- **Non-central elements.** -/
theorem sl3_factor_noncentral [Finite F] (hF : Nat.card F = 25)
    (hT : ∀ A : M3, A.det = 1 → (A - 1).rank = 1 → Good A) (A : SL(3, F))
    (hA : A ∉ Subgroup.center SL(3, F)) :
    ∃ B n : SL(3, F), B ^ 5 = 1 ∧ A = B * (n * B⁻¹ * n⁻¹) := by
  haveI := charP_five hF
  refine sl_of_good ?_
  by_cases htv : ((A : M3) - 1).rank = 1
  · exact hT _ A.2 htv
  · obtain ⟨P, L, U, hL, hU, hAe⟩ := regular_LU_ge4 3 le_rfl F (by omega) A hA htv
    rw [hAe, Matrix.coe_units_inv]
    exact good_conj ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit) (good_reg hF hL hU)

/-- **Products of unit lower and upper triangular matrices** (the shape used by the Levi factor). -/
theorem sl3_LU_factor [Finite F] (hF : Nat.card F = 25)
    (hT : ∀ A : M3, A.det = 1 → (A - 1).rank = 1 → Good A) (L U : SL(3, F))
    (hL : ∀ i j : Fin 3, i < j → (L : M3) i j = 0) (hL1 : ∀ i, (L : M3) i i = 1)
    (hU : ∀ i j : Fin 3, j < i → (U : M3) i j = 0) (hU1 : ∀ i, (U : M3) i i = 1) :
    ∃ B n : SL(3, F), B ^ 5 = 1 ∧ L * U = B * (n * B⁻¹ * n⁻¹) := by
  by_cases hc : L * U ∈ Subgroup.center SL(3, F)
  · have h00 : ((L * U : SL(3, F)) : M3) 0 0 = 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
        hL 0 1 (by decide), hL 0 2 (by decide), hL1, hU1]
      ring
    have h1 : L * U = 1 := by
      apply Subtype.ext
      rw [← Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center hc 0, h00]
      simp
    exact ⟨1, 1, one_pow _, by rw [h1]; group⟩
  · exact sl3_factor_noncentral hF hT _ hc

end CFSG.LeanEval.Ore.TwistedE6G.LeviMat
