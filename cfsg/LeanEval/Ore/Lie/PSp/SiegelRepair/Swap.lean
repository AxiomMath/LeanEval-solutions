module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move

/-!
# Siegel repair: the swap `J`

`J · Lev(A)up(B) · J⁻¹ = low(-A B Aᵀ) · Lev(A⁻ᵀ) · up(0)`, so the case `C = 0, B ≠ 0` reduces to `C ≠ 0`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma isSp_Jm : IsSp (Jm n K) := by
  unfold IsSp
  have h : (Jm n K)ᵀ = -Jm n K := by
    simp [Jm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  rw [h, Matrix.neg_mul, Jm_mul_Jm]; simp

/-- the swap as an element of `Sp` -/
@[expose] def jSp : StatedSp n K := spGL (Jm n K) isSp_Jm

lemma jSp_coe : ((jSp : StatedSp n K) : GL (Fin n ⊕ Fin n) K).val = Jm n K := rfl

lemma jSp_inv_coe : ((((jSp : StatedSp n K)) : GL (Fin n ⊕ Fin n) K)⁻¹).val = -Jm n K := by
  have h1 : ((((jSp : StatedSp n K)) : GL (Fin n ⊕ Fin n) K)⁻¹).val * Jm n K = 1 := by
    rw [← jSp_coe]; exact Units.inv_mul _
  have h2 : Jm n K * -Jm n K = (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) := by
    rw [Matrix.mul_neg, Jm_mul_Jm, neg_neg]
  calc _ = ((((jSp : StatedSp n K)) : GL (Fin n ⊕ Fin n) K)⁻¹).val * (Jm n K * -Jm n K) := by rw [h2, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, one_mul]

/-- `A ↦ A⁻ᵀ` -/
@[expose] def transInv (A : GL (Fin n) K) : GL (Fin n) K :=
  ⟨((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ, (A : Matrix (Fin n) (Fin n) K)ᵀ,
    by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩

lemma transInv_val (A : GL (Fin n) K) :
    (transInv A : Matrix (Fin n) (Fin n) K) = ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ := rfl

lemma transInv_inv_val (A : GL (Fin n) K) :
    ((transInv A)⁻¹ : GL (Fin n) K).val = (A : Matrix (Fin n) (Fin n) K)ᵀ := rfl

lemma swap_block (A : GL (Fin n) K) (B : Matrix (Fin n) (Fin n) K) :
    Jm n K * (spLev A * spUp B) * -Jm n K =
      spLow (-((A : Matrix (Fin n) (Fin n) K) * B * (A : Matrix (Fin n) (Fin n) K)ᵀ)) *
        spLev (transInv A) * spUp 0 := by
  have hA : (A : Matrix (Fin n) (Fin n) K) * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 :=
    Units.mul_inv A
  have hA' : (A : Matrix (Fin n) (Fin n) K)ᵀ * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Units.inv_mul]; simp
  simp only [spLev, spUp, spLow, Jm, transInv_val, transInv_inv_val, Matrix.transpose_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, neg_neg, neg_zero]
  congr 1
  rw [Matrix.mul_assoc, hA', Matrix.mul_one]

lemma transpose_sub_one_aux (X Aa : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) (hXA : X * Aa = 1)
    (huv : vecMulVec u v = Aa - 1) : Xᵀ - 1 = vecMulVec (-v) (X *ᵥ u) := by
  have e : X * vecMulVec u v = 1 - X := by
    rw [huv, Matrix.mul_sub, hXA, Matrix.mul_one]
  ext i j
  have hh := congrFun (congrFun e j) i
  have h2 : (X * vecMulVec u v) j i = (X *ᵥ u) j * v i := by
    simp [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [h2] at hh
  by_cases hij : i = j
  · subst hij
    simp [vecMulVec_apply] at hh ⊢
    linear_combination hh
  · have hji : j ≠ i := Ne.symm hij
    simp [Matrix.one_apply, hij, hji, vecMulVec_apply] at hh ⊢
    linear_combination hh

lemma transpose_add_one_aux (X Aa : Matrix (Fin n) (Fin n) K) (u v : Fin n → K) (hXA : X * Aa = 1)
    (huv : vecMulVec u v = Aa + 1) : Xᵀ + 1 = vecMulVec v (X *ᵥ u) := by
  have e : X * vecMulVec u v = 1 + X := by
    rw [huv, Matrix.mul_add, hXA, Matrix.mul_one]
  ext i j
  have hh := congrFun (congrFun e j) i
  have h2 : (X * vecMulVec u v) j i = (X *ᵥ u) j * v i := by
    simp [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [h2] at hh
  by_cases hij : i = j
  · subst hij
    simp [vecMulVec_apply] at hh ⊢
    linear_combination -hh
  · have hji : j ≠ i := Ne.symm hij
    simp [Matrix.one_apply, hij, hji, vecMulVec_apply] at hh ⊢
    linear_combination -hh

lemma servable_of_transInv (hn : 0 < n) (A : GL (Fin n) K)
    (h : SiegelServable n K ((transInv A : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) :
    SiegelServable n K (A : Matrix (Fin n) (Fin n) K) := by
  have hXA : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K) = 1 :=
    Units.inv_mul A
  have hAX : (A : Matrix (Fin n) (Fin n) K) * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 :=
    Units.mul_inv A
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [hc] at hAX
      have := congrFun (congrFun hAX ⟨0, hn⟩) ⟨0, hn⟩
      simp at this
    apply h.1 c⁻¹
    have h1 : (A : Matrix (Fin n) (Fin n) K) * (c⁻¹ • 1) = 1 := by
      rw [hc, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    have : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = c⁻¹ • 1 := by
      calc _ = ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((A : Matrix (Fin n) (Fin n) K) * (c⁻¹ • 1)) := by
              rw [h1, Matrix.mul_one]
        _ = c⁻¹ • 1 := by rw [← Matrix.mul_assoc, hXA, Matrix.one_mul]
    rw [transInv_val, this, Matrix.transpose_smul, Matrix.transpose_one]
  · intro hs ⟨u, v, huv⟩
    exact h.2.1 hs ⟨-v, _, (transpose_sub_one_aux _ _ u v hXA huv).symm⟩
  · intro h3 ⟨u, v, huv⟩
    exact h.2.2 h3 ⟨v, _, (transpose_add_one_aux _ _ u v hXA huv).symm⟩

/-- `SiegelCell` descends along conjugation by an element of `Sp`. -/
lemma cell_of_conj [Finite K] (g : GL (Fin n ⊕ Fin n) K) (s : StatedSp n K)
    (h : SiegelCell n K ((s : GL (Fin n ⊕ Fin n) K) * g * (s : GL (Fin n ⊕ Fin n) K)⁻¹)) :
    SiegelCell n K g := by
  obtain ⟨k, hk, ε, hε, C, B, A, hC, hB, hdet, hS, heq⟩ := h
  refine ⟨k * (s : GL (Fin n ⊕ Fin n) K), mul_mem hk s.2, ε, hε, C, B, A, hC, hB, hdet, hS, ?_⟩
  rw [← heq]
  simp [mul_assoc]

lemma conj_vecMulVec (S T G N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (u v : Fin n ⊕ Fin n → K)
    (hTS : T * S = 1) (hN : T * N * S = N)
    (h : vecMulVec u v = S * G * T + N) : vecMulVec (T *ᵥ u) (v ᵥ* S) = G + N := by
  have e : T * vecMulVec u v * S = vecMulVec (T *ᵥ u) (v ᵥ* S) := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, Matrix.vecMul, dotProduct]
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have e2 : T * (S * G * T) * S = G := by
    have : T * (S * G * T) * S = (T * S) * G * (T * S) := by simp only [Matrix.mul_assoc]
    rw [this, hTS]; simp
  rw [← e, h, Matrix.mul_add, Matrix.add_mul, hN, e2]

end CFSG.LeanEval.Ore
