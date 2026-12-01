module

public import LeanEval.Ore.Sporadic.M3B.Rho

/-!
# Order-11 element and its normaliser element in `ρ(H0)`, as words in the generators

`x₀ = w₀(gen1, gen2, gen3)` has order 11 and `n = w₁(gen1, gen2, gen3)` satisfies `n x₀ n⁻¹ = x₀ ^ 2`
(found with GAP), checked by kernel computation on `12 × 12` matrices over `𝔽₃`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.HRatW

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

/-- The six letters: `gen1, gen2, gen3` and their inverses, as matrices. -/
def letterM : Fin 6 → Matrix (Fin 12) (Fin 12) (ZMod 3) :=
  ![tbYMat, tbXMat * tbXMat, tbXMat * tbYMat * rowsMat 3 12 tbXiRows, rowsMat 3 12 tbYiRows,
    rowsMat 3 12 tbXiRows * rowsMat 3 12 tbXiRows,
    tbXMat * rowsMat 3 12 tbYiRows * rowsMat 3 12 tbXiRows]

noncomputable def letterU : Fin 6 → GL (Fin 12) (ZMod 3) :=
  ![gen1, gen2, gen3, gen1⁻¹, gen2⁻¹, gen3⁻¹]

def wordM (w : List (Fin 6)) : Matrix (Fin 12) (Fin 12) (ZMod 3) := (w.map letterM).prod

noncomputable def wordU (w : List (Fin 6)) : GL (Fin 12) (ZMod 3) := (w.map letterU).prod

def x0w : List (Fin 6) := [1, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 0]

def nw : List (Fin 6) :=
  [4, 0, 2, 0, 1, 1, 1, 5, 5, 5, 4, 0, 4, 0, 1, 5, 1, 1, 3, 1, 0, 5, 1, 5, 0, 4, 4, 0, 1, 3, 2, 4,
    2, 3, 4, 0, 4, 4, 2, 4, 3, 1, 3, 1, 2, 2, 2, 4, 4, 4, 3, 5, 4, 0, 4, 0, 4, 0, 4, 0, 1, 0, 5, 1,
    5, 0, 4, 4, 0, 4, 0, 4, 0, 4, 0, 4, 4, 3, 5, 3, 5, 3, 4, 4, 3]

theorem x0_pow_eleven : wordM x0w ^ 11 = 1 := by decide +kernel

theorem x0_ne_one : wordM x0w ≠ 1 := by decide +kernel

theorem n_conj : wordM nw * wordM x0w = wordM x0w * wordM x0w * wordM nw := by
  decide +kernel

theorem coe_letterU (i : Fin 6) : ((letterU i : GL (Fin 12) (ZMod 3)) :
    Matrix (Fin 12) (Fin 12) (ZMod 3)) = letterM i := by
  fin_cases i
  · rfl
  · show ((tbXU ^ 2 : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = _
    rw [Units.val_pow_eq_pow_val, pow_two]; rfl
  · rfl
  · rfl
  · show (((tbXU ^ 2)⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = _
    rw [← inv_pow, Units.val_pow_eq_pow_val, pow_two]; rfl
  · show (((tbXU * tbYU * tbXU⁻¹)⁻¹ : GL (Fin 12) (ZMod 3)) :
      Matrix (Fin 12) (Fin 12) (ZMod 3)) = _
    rw [mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    change ((tbXU : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
      (((tbYU⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) *
        ((tbXU⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))) =
      (tbXMat * rowsMat 3 12 tbYiRows) * rowsMat 3 12 tbXiRows
    exact (Matrix.mul_assoc _ _ _).symm

theorem coe_wordU (w : List (Fin 6)) : ((wordU w : GL (Fin 12) (ZMod 3)) :
    Matrix (Fin 12) (Fin 12) (ZMod 3)) = wordM w := by
  induction w with
  | nil => simp [wordU, wordM]
  | cons a w ih =>
    simp only [wordU, wordM, List.map_cons, List.prod_cons, Units.val_mul]
    rw [coe_letterU]
    exact congrArg _ ih

theorem letterU_mem (i : Fin 6) : letterU i ∈ rhoH0.range := by
  fin_cases i
  · exact gen_mem_range _ (Or.inl rfl)
  · exact gen_mem_range _ (Or.inr (Or.inl rfl))
  · exact gen_mem_range _ (Or.inr (Or.inr rfl))
  · exact Subgroup.inv_mem _ (gen_mem_range _ (by simp [letterU]))
  · exact Subgroup.inv_mem _ (gen_mem_range _ (by simp [letterU]))
  · exact Subgroup.inv_mem _ (gen_mem_range _ (by simp [letterU]))

theorem wordU_mem (w : List (Fin 6)) : wordU w ∈ rhoH0.range := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons a w ih =>
    simp only [wordU, List.map_cons, List.prod_cons]
    exact Subgroup.mul_mem _ (letterU_mem a) ih

theorem orderOf_x0U : orderOf (wordU x0w) = 11 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  apply orderOf_eq_prime
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, coe_wordU]; exact x0_pow_eleven
  · intro h
    apply x0_ne_one
    rw [← coe_wordU, h]; rfl

theorem nU_conj : wordU nw * wordU x0w * (wordU nw)⁻¹ = wordU x0w ^ (2 : ℤ) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [zpow_ofNat, Units.val_mul, Units.val_mul, pow_two, Units.val_mul, coe_wordU, coe_wordU]
  exact n_conj

end CFSG.LeanEval.Ore.M3B.HRatW
