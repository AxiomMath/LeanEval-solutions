module

public import LeanEval.Ore.Lie.GLNielsen.Lemma7D
public import LeanEval.Ore.Lie.GLNielsen.ConjLU

/-!
# Lemma 7 (assembly): `[[P₁, C], [0, P₂]] = B * E` with `B`, `E` cyclic of prescribed charpolys
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K]

theorem det_conj_eq {n : Type*} [Fintype n] [DecidableEq n] (T Ti P : Matrix n n K)
    (h : T * Ti = 1) : (T * P * Ti).det = P.det := by
  have h1 : T.det * Ti.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul]
  linear_combination P.det * h1

theorem lemma7 {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (P₁ : Matrix (Fin m) (Fin m) K)
    (P₂ : Matrix (Fin k) (Fin k) K) (h1 : IsUnit P₁.det) (h2 : IsUnit P₂.det) {f g : K[X]}
    (hf : f.Monic) (hg : g.Monic) (hfd : f.natDegree = m + k) (hgd : g.natDegree = m + k)
    (hdet : P₁.det * P₂.det = f.coeff 0 * g.coeff 0) :
    ∃ (C : Matrix (Fin m) (Fin k) K) (B E : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K),
      fromBlocks P₁ C 0 P₂ = B * E ∧ IsCyc B f ∧ IsCyc E g := by
  obtain ⟨T₁, Ti₁, L₁, U₁, hT1, hT1', hLU1, hL1, hU1, hL1d, hU1d⟩ := exists_conj_LU P₁ h1
  obtain ⟨T₂, Ti₂, L₂, U₂, hT2, hT2', hLU2, hL2, hU2, hL2d, hU2d⟩ := exists_conj_LU P₂ h2
  have hd1 : (L₁ * U₁).det = P₁.det := by rw [← hLU1]; exact det_conj_eq _ _ _ hT1
  have hd2 : (L₂ * U₂).det = P₂.det := by rw [← hLU2]; exact det_conj_eq _ _ _ hT2
  obtain ⟨C₀, B₀, E₀, hBE, hB, hE⟩ := lemma7_core hm hk L₁ U₁ L₂ U₂ hL1 hU1 hL1d hU1d hL2 hU2
    hL2d hU2d (by rw [hd1]; exact h1.ne_zero) (by rw [hd2]; exact h2.ne_zero) hf hg hfd hgd
    (by rw [hd1, hd2]; exact hdet)
  obtain ⟨Tb, hTb⟩ : ∃ Tb : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K, Tb = fromBlocks T₁ 0 0 T₂ :=
    ⟨_, rfl⟩
  obtain ⟨Tbi, hTbi⟩ : ∃ Tb : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) K,
      Tb = fromBlocks Ti₁ 0 0 Ti₂ := ⟨_, rfl⟩
  have e1 : Tb * Tbi = 1 := by
    rw [hTb, hTbi, fromBlocks_multiply]; simp [hT1, hT2]
  have e2 : Tbi * Tb = 1 := by
    rw [hTb, hTbi, fromBlocks_multiply]; simp [hT1', hT2']
  refine ⟨Ti₁ * C₀ * T₂, Tbi * B₀ * Tb, Tbi * E₀ * Tb, ?_, isCyc_conjM Tbi Tb e2 e1 hB,
    isCyc_conjM Tbi Tb e2 e1 hE⟩
  have a1 : ∀ X, Ti₁ * (T₁ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT1', Matrix.one_mul]
  have a2 : ∀ X, Ti₂ * (T₂ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT2', Matrix.one_mul]
  have hmid : fromBlocks P₁ (Ti₁ * C₀ * T₂) 0 P₂ = Tbi * (B₀ * E₀) * Tb := by
    rw [← hBE, ← hLU1, ← hLU2, hTb, hTbi, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1 <;> simp [Matrix.mul_assoc, hT1', hT2', a1, a2]
  rw [hmid]
  have : Tbi * B₀ * Tb * (Tbi * E₀ * Tb) = Tbi * B₀ * (Tb * Tbi) * E₀ * Tb := by
    simp only [Matrix.mul_assoc]
  rw [this, e1, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

end CFSG.LeanEval.Ore.GLNielsen
