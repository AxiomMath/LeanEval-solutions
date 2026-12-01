module

public import LeanEval.Ore.Lie.GLFactor.Q3Neg
public import LeanEval.Ore.Lie.GLFactor.Q3Conj
public import LeanEval.Ore.Lie.GLFactor.Q5Core

/-!
# `q = 3`, `n` odd: all `P ∈ SL_n(F₃)` with `rank (P + 1) = 1` factor with weakly regular `s`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type} [Field K] [Finite K]

theorem z3_zero : (3 : ZMod 3) = 0 := by decide

theorem three_facts (hK : Nat.card K = 3) : (3 : K) = 0 := by
  classical
  haveI := Fintype.ofFinite K
  have hc : Fintype.card K = Fintype.card (ZMod 3) := by
    rw [← Nat.card_eq_fintype_card, hK]; simp
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let φ : K ≃+* ZMod 3 := FiniteField.ringEquivOfCardEq hc
  exact φ.injective (by simpa [map_ofNat] using z3_zero)

theorem weak_factor_q3_neg (hK : Nat.card K = 3) (m : ℕ) (P : GL (Fin (2*m+3)) K)
    (hdet : (P : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K).det = 1)
    (hrk : ((P : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) + 1).rank = 1) :
    ∃ h s g₀ : GL (Fin (2*m+3)) K, WeakReg (s : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin (2*m+3)) K) : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) ∧
      IsSquare ((s : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K).det) ∧
      IsSquare ((g₀ : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  classical
  have h3 := three_facts hK
  have h2 : (2 : K) ≠ 0 := by
    intro h; have : (1 : K) = 0 := by linear_combination h3 - h
    exact one_ne_zero this
  obtain ⟨a, c, ha, hc, hM⟩ := GLCore.exists_vecMulVec_of_rank_eq_one _ hrk
  have hP : (P : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) = vecMulVec a c - 1 := by
    rw [← hM]; abel
  have hca : c ⬝ᵥ a = 2 := by
    have h1 : (P : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) =
        (-1 : K) • (1 + Matrix.replicateCol Unit (-a) * Matrix.replicateRow Unit c) := by
      rw [hP, ← Matrix.vecMulVec_eq]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.vecMulVec_apply, Matrix.one_apply, hij] <;> ring
    rw [h1, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin,
      neg_one_pow_N m] at hdet
    simp only [dotProduct_neg] at hdet
    linear_combination hdet
  set L : Fin (2*m+3) := ⟨2*m+2, by omega⟩ with hL
  have hne1 : (Pi.single L (1 : K) : Fin (2*m+3) → K) ≠ 0 := by
    intro h
    have := congrFun h L
    simp at this
  obtain ⟨H, Hi, hHHi, hHiH, hHa, hcH⟩ := exists_conj_refl a c (Pi.single L 2) (Pi.single L 1) hc hne1
    (by rw [hca]; exact h2) (by rw [hca]; simp)
  set hG : GL (Fin (2*m+3)) K := ⟨H, Hi, hHHi, hHiH⟩ with hhG
  have hGv : (hG : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) = H := rfl
  have hGi : ((hG⁻¹ : GL (Fin (2*m+3)) K) : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) = Hi := rfl
  have hcHi : c ᵥ* Hi = Pi.single L 1 := by
    rw [← hcH, Matrix.vecMul_vecMul, hHHi, Matrix.vecMul_one]
  have hconj : ((hG * P * hG⁻¹ : GL (Fin (2*m+3)) K) : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K) =
      Matrix.diagonal (pN K m) := by
    rw [Units.val_mul, Units.val_mul, hGv, hGi, hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hHa, hcHi, hHHi]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hiL : i = L
      · subst hiL
        simp [pN, hL, Matrix.vecMulVec_apply]
        ring
      · have : (i : ℕ) ≠ 2*m+2 := fun e => hiL (Fin.ext e)
        simp [pN, this, Matrix.vecMulVec_apply, hiL]
    · simp [Matrix.vecMulVec_apply, hij, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      by_cases hiL : i = L
      · right; rw [Pi.single_apply, if_neg (fun e => hij (hiL.trans e.symm))]
      · left; rw [Pi.single_apply, if_neg hiL]
  obtain ⟨s, g₀, w1, w2, w3, w4, w5⟩ := q3_neg_core h3 m
  refine ⟨hG, s, g₀, w1, w2, w3, w4, ?_⟩
  apply Units.ext
  rw [hconj, w5]

end CFSG.LeanEval.Ore
