module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.R1Pre
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move

/-!
# The excluded case `μ B = -u uᵀ`: then `M + 1` has rank one
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma vmv_smul_right (a b : Fin n → K) (c : K) : vecMulVec a (c • b) = c • vecMulVec a b := by
  ext i j; simp [vecMulVec_apply]; ring

lemma vmv_smul_left (a b : Fin n → K) (c : K) : vecMulVec (c • a) b = c • vecMulVec a b := by
  ext i j; simp [vecMulVec_apply]; ring

lemma vmv_sum (a b c d : Fin n → K) :
    vecMulVec (Sum.elim a b) (Sum.elim c d) =
      fromBlocks (vecMulVec a c) (vecMulVec a d) (vecMulVec b c) (vecMulVec b d) := by
  ext (i | i) (j | j) <;> simp [vecMulVec_apply]

lemma lev_inv_val (A : GL (Fin n) K) (u v : Fin n → K) (hAu : (A : Matrix (Fin n) (Fin n) K) = vecMulVec u v - 1)
    (hvu : v ⬝ᵥ u = -1) (h3 : (3 : K) = 0) :
    ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (A : Matrix (Fin n) (Fin n) K) := by
  have hsq : (A : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [hAu]; exact A_sq u v hvu h3
  have h1 : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K) = 1 :=
    Units.inv_mul A
  calc ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((A : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K)) := by
        rw [hsq, Matrix.mul_one]
    _ = (A : Matrix (Fin n) (Fin n) K) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem plus_one_rank1 (A : GL (Fin n) K) (u v : Fin n → K) (μ : K) (B : Matrix (Fin n) (Fin n) K)
    (hAu : (A : Matrix (Fin n) (Fin n) K) = vecMulVec u v - 1) (hvu : v ⬝ᵥ u = -1) (h3 : (3 : K) = 0)
    (hμ : μ * μ = 1) (hB : μ • B = -vecMulVec u u) :
    ∃ X Y : Fin n ⊕ Fin n → K,
      vecMulVec X Y = spLow (μ • vecMulVec v v) * spLev A * spUp B + 1 := by
  refine ⟨Sum.elim u (μ • v), Sum.elim v ((-μ) • u), ?_⟩
  have hB' : B = (-μ) • vecMulVec u u := by
    have : B = (μ * μ) • B := by rw [hμ, one_smul]
    rw [this, mul_smul, hB]; simp [smul_neg]
  have hDm := lev_inv_val A u v hAu hvu h3
  set Am : Matrix (Fin n) (Fin n) K := (A : Matrix (Fin n) (Fin n) K) with hAm
  have hAt : Amᵀ = vecMulVec v u - 1 := by
    rw [hAu, Matrix.transpose_sub, Matrix.transpose_one]
    congr 1
    ext i j; simp [vecMulVec_apply, mul_comm]
  have hAuu : Am *ᵥ u = u := by
    rw [hAu, Matrix.sub_mulVec, vmv_mulVec, hvu, Matrix.one_mulVec]
    have : (-1 : K) • u - u = (-2 : K) • u := by module
    rw [this]
    have h2 : (-2 : K) = 1 := by linear_combination (-1 : K) * h3
    rw [h2, one_smul]
  have hvA : v ᵥ* Am = v := by
    rw [hAu, Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, hvu, Matrix.vecMul_one]
    have : (-1 : K) • v - v = (-2 : K) • v := by module
    rw [this]
    have h2 : (-2 : K) = 1 := by linear_combination (-1 : K) * h3
    rw [h2, one_smul]
  have e1 : Am * B = vecMulVec u ((-μ) • u) := by
    rw [hB', Matrix.mul_smul, Matrix.mul_vecMulVec, hAuu, vmv_smul_right]
  have hC : (μ • vecMulVec v v) * Am = vecMulVec (μ • v) v := by
    rw [Matrix.smul_mul, vecMulVec_mul, hvA, vmv_smul_left]
  have e4 : (μ • vecMulVec v v) * Am * B = vecMulVec v u := by
    rw [hC, hB', Matrix.mul_smul, vmv_mul_vmv, hvu, vmv_smul_left, smul_smul, smul_smul]
    have : (-μ) * (-1) * μ = 1 := by linear_combination hμ
    rw [this, one_smul]
  have hM : spLow (μ • vecMulVec v v) * spLev A * spUp B =
      fromBlocks Am (Am * B) ((μ • vecMulVec v v) * Am)
        ((μ • vecMulVec v v) * Am * B + ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) := by
    simp only [spLow, spLev, spUp, Matrix.fromBlocks_multiply, hAm]
    simp [Matrix.mul_assoc]
  rw [hM, vmv_sum, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add, hDm, hAt]
  congr 1
  · rw [hAu]; abel
  · rw [e1]; simp
  · rw [hC]; simp
  · rw [e4, vmv_smul_left, vmv_smul_right, smul_smul]
    have h1 : μ * -μ = -1 := by linear_combination -hμ
    have h2 : (2 : K) = -1 := by linear_combination h3
    have h4 : vecMulVec v u + (vecMulVec v u - 1) + 1 = (2 : K) • vecMulVec v u := by module
    rw [h1, h4, h2]

end CFSG.LeanEval.Ore
