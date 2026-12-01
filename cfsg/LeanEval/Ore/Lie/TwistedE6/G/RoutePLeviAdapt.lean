module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Psi
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Adapters for the `SL₃` matrix factorisation (route P, ²E₆ Levi)

Elements of `LowerUT k` / `UpperUT k` are unit triangular matrices; a matrix `B` with
`(B - 1)^3 = 0` in characteristic `5` satisfies `B^5 = 1`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open Matrix
open scoped MatrixGroups

variable {k : Type*} [Field k]

/-- lower unitriangular matrices -/
@[expose] def IsLowerUnit (g : SL(3, k)) : Prop :=
  (∀ i j : Fin 3, i < j → (g : Matrix (Fin 3) (Fin 3) k) i j = 0) ∧
    ∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) k) i i = 1

/-- upper unitriangular matrices -/
@[expose] def IsUpperUnit (g : SL(3, k)) : Prop :=
  (∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) k) i j = 0) ∧
    ∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) k) i i = 1

theorem pow5_eq_one_of_sub_one_cube {K : Type*} [Field K] [CharP K 5] (B : SL(3, K))
    (h : ((B : Matrix (Fin 3) (Fin 3) K) - 1) ^ 3 = 0) : B ^ 5 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one]
  set N := (B : Matrix (Fin 3) (Fin 3) K) - 1 with hN
  have hB : (B : Matrix (Fin 3) (Fin 3) K) = 1 + N := by rw [hN]; abel
  have h5 : N ^ 5 = 0 := by
    calc N ^ 5 = N ^ 3 * N ^ 2 := by rw [← pow_add]
      _ = 0 := by rw [h, zero_mul]
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [hB, add_pow_char_of_commute 5 (Commute.one_left N), one_pow, h5, add_zero]

theorem isLowerUnit_mul {g h : SL(3, k)} (hg : IsLowerUnit g) (hh : IsLowerUnit h) :
    IsLowerUnit (g * h) := by
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨hh1, hh2⟩ := hh
  have a01 := hg1 0 1 (by decide); have a02 := hg1 0 2 (by decide); have a12 := hg1 1 2 (by decide)
  have b01 := hh1 0 1 (by decide); have b02 := hh1 0 2 (by decide); have b12 := hh1 1 2 (by decide)
  have a00 := hg2 0; have a11 := hg2 1; have a22 := hg2 2
  have b00 := hh2 0; have b11 := hh2 1; have b22 := hh2 2
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | skip <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, a01, a02, a12, b01, b02, b12, a00, a11, a22,
        b00, b11, b22]
  · rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, a01, a02, a12, b01, b02, b12, a00, a11, a22,
        b00, b11, b22]

theorem isLowerUnit_inv {g : SL(3, k)} (hg : IsLowerUnit g) : IsLowerUnit g⁻¹ := by
  obtain ⟨hg1, hg2⟩ := hg
  have a01 := hg1 0 1 (by decide); have a02 := hg1 0 2 (by decide); have a12 := hg1 1 2 (by decide)
  have a00 := hg2 0; have a11 := hg2 1; have a22 := hg2 2
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | skip <;>
      simp [a01, a02, a12, a00, a11, a22]
  · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_three]
    fin_cases i <;> simp [a01, a02, a12, a00, a11, a22]

theorem isUpperUnit_mul {g h : SL(3, k)} (hg : IsUpperUnit g) (hh : IsUpperUnit h) :
    IsUpperUnit (g * h) := by
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨hh1, hh2⟩ := hh
  have a10 := hg1 1 0 (by decide); have a20 := hg1 2 0 (by decide); have a21 := hg1 2 1 (by decide)
  have b10 := hh1 1 0 (by decide); have b20 := hh1 2 0 (by decide); have b21 := hh1 2 1 (by decide)
  have a00 := hg2 0; have a11 := hg2 1; have a22 := hg2 2
  have b00 := hh2 0; have b11 := hh2 1; have b22 := hh2 2
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | skip <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a20, a21, b10, b20, b21, a00, a11, a22,
        b00, b11, b22]
  · rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, a10, a20, a21, b10, b20, b21, a00, a11, a22,
        b00, b11, b22]

theorem isUpperUnit_inv {g : SL(3, k)} (hg : IsUpperUnit g) : IsUpperUnit g⁻¹ := by
  obtain ⟨hg1, hg2⟩ := hg
  have a10 := hg1 1 0 (by decide); have a20 := hg1 2 0 (by decide); have a21 := hg1 2 1 (by decide)
  have a00 := hg2 0; have a11 := hg2 1; have a22 := hg2 2
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | skip <;>
      simp [a10, a20, a21, a00, a11, a22]
  · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_three]
    fin_cases i <;> simp [a10, a20, a21, a00, a11, a22]


theorem lowerUT_isLowerUnit {L : SL(3, k)} (h : L ∈ LowerUT k) : IsLowerUnit L := by
  let S : Subgroup SL(3, k) :=
    { carrier := {g | IsLowerUnit g}
      mul_mem' := fun ha hb => isLowerUnit_mul ha hb
      one_mem' := ⟨fun i j hij => by simp [Matrix.one_apply]; omega, fun i => by simp⟩
      inv_mem' := fun ha => isLowerUnit_inv ha }
  have hS : LowerUT k ≤ S := by
    refine (Subgroup.closure_le _).2 ?_
    rintro g ⟨c, rfl | rfl | rfl⟩ <;> refine ⟨fun i j hij => ?_, fun i => ?_⟩
    all_goals first
      | (fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | skip <;>
          simp [coe_tv, Matrix.single_apply])
      | (fin_cases i <;> simp [coe_tv, Matrix.single_apply])
  exact hS h

theorem upperUT_isUpperUnit {L : SL(3, k)} (h : L ∈ UpperUT k) : IsUpperUnit L := by
  let S : Subgroup SL(3, k) :=
    { carrier := {g | IsUpperUnit g}
      mul_mem' := fun ha hb => isUpperUnit_mul ha hb
      one_mem' := ⟨fun i j hij => by simp [Matrix.one_apply]; omega, fun i => by simp⟩
      inv_mem' := fun ha => isUpperUnit_inv ha }
  have hS : UpperUT k ≤ S := by
    refine (Subgroup.closure_le _).2 ?_
    rintro g ⟨c, rfl | rfl | rfl⟩ <;> refine ⟨fun i j hij => ?_, fun i => ?_⟩
    all_goals first
      | (fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | skip <;>
          simp [coe_tv, Matrix.single_apply])
      | (fin_cases i <;> simp [coe_tv, Matrix.single_apply])
  exact hS h

end CFSG.LeanEval.Ore.TwistedE6Core
