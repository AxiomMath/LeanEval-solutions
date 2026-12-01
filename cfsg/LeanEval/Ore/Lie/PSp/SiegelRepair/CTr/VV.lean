module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Up
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Serv
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CScalar
public import LeanEval.Ore.Lie.PSp.SiegelRepair.NF

/-!
# `CTrans`, case `C = γ v vᵀ`: an `up(B₀)` move turns the transvection `A = 1 + u vᵀ` into `1`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma ctrans_vv_B0 {u v z : Fin n → K} {γ : K} (hvu : v ⬝ᵥ u = 0) (hz : γ * (z ⬝ᵥ v) = 1) :
    (1 + (-(vecMulVec u z + vecMulVec z u)) * (γ • vecMulVec v v)) *
      (1 + vecMulVec u v) = 1 := by
  have e1 : (-(vecMulVec u z + vecMulVec z u)) * (γ • vecMulVec v v) = -vecMulVec u v := by
    rw [Matrix.mul_smul, Matrix.neg_mul, Matrix.add_mul, vecMulVec_mul_vecMulVec',
      vecMulVec_mul_vecMulVec']
    rw [dotProduct_comm u v, hvu, zero_smul, add_zero, smul_neg, smul_smul, hz, one_smul]
  have hXX : vecMulVec u v * vecMulVec u v = (0 : Matrix (Fin n) (Fin n) K) := by
    rw [vecMulVec_mul_vecMulVec', hvu, zero_smul]
  rw [e1]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one, hXX]
  abel

theorem ctrans_vv (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData0 g C B A) (hC : C ≠ 0)
    (hs : Nat.card K = 2 ∨ Nat.card K = 3)
    (u v : Fin n → K) (hr : vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1)
    (γ : K) (hCv : C = γ • vecMulVec v v) : SiegelCell n K g := by
  have hdet : (A : Matrix (Fin n) (Fin n) K).det = 1 := hD.2.2.1
  have hA : (A : Matrix (Fin n) (Fin n) K) = 1 + vecMulVec u v := by rw [hr]; abel
  have hvu : v ⬝ᵥ u = 0 := by
    have := det_one_add_vecMulVec' u v
    rw [← hA, hdet] at this
    linear_combination -this
  have hγ : γ ≠ 0 := by rintro rfl; apply hC; rw [hCv, zero_smul]
  have hv : v ≠ 0 := by rintro rfl; apply hC; rw [hCv]; simp
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  simp only [Pi.zero_apply] at hi
  set z : Fin n → K := (γ⁻¹ * (v i)⁻¹) • Pi.single i 1 with hzdef
  have hz : γ * (z ⬝ᵥ v) = 1 := by
    simp only [hzdef, smul_dotProduct, single_dotProduct, smul_eq_mul]
    field_simp
  have hB0 : (-(vecMulVec u z + vecMulVec z u))ᵀ = -(vecMulVec u z + vecMulVec z u) := by
    rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_vecMulVec,
      Matrix.transpose_vecMulVec, add_comm]
  have h1 : (1 + (-(vecMulVec u z + vecMulVec z u)) * C) * (A : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [hCv, hA]; exact ctrans_vv_B0 hvu hz
  obtain ⟨C', B', hC', hD'⟩ := data0_up hg hD hC hB0 h1
  exact repair_CS_one hn g hg hgZ h2 h3 C' B' 1 hD' hC' hs (by simp)

end CFSG.LeanEval.Ore
