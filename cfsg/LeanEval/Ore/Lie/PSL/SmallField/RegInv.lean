module

public import LeanEval.Ore.Lie.PSL.SmallField.RegConj

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

theorem inv_sub_one_pow (E Ei : Matrix (Fin n) (Fin n) K) (h1 : E * Ei = 1) (h2 : Ei * E = 1)
    (k : ℕ) : (Ei - 1) ^ k = (-1 : K) ^ k • (Ei ^ k * (E - 1) ^ k) := by
  have hc : Commute Ei (E - 1) := by
    unfold Commute SemiconjBy
    rw [mul_sub, sub_mul, h2, h1, mul_one, one_mul]
  have e : Ei - 1 = (-1 : K) • (Ei * (E - 1)) := by
    rw [mul_sub, h2, mul_one, neg_smul, one_smul]; abel
  rw [e, smul_pow, hc.mul_pow]

theorem isRegUnip_inv {E Ei : Matrix (Fin n) (Fin n) K} (h1 : E * Ei = 1) (h2 : Ei * E = 1)
    (hE : CFSG.LeanEval.Ore.IsRegUnip E) : CFSG.LeanEval.Ore.IsRegUnip Ei := by
  obtain ⟨a, b⟩ := hE
  have hcomm : Commute E Ei := by unfold Commute SemiconjBy; rw [h1, h2]
  refine ⟨?_, ?_⟩
  · rw [inv_sub_one_pow E Ei h1 h2]
    intro h
    apply a
    have h3 : Ei ^ (n - 1) * (E - 1) ^ (n - 1) = 0 := by
      have : ((-1 : K) ^ (n - 1)) • (Ei ^ (n - 1) * (E - 1) ^ (n - 1)) = 0 := h
      rcases smul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      · exact h0
    have h4 : E ^ (n - 1) * Ei ^ (n - 1) = 1 := by rw [← hcomm.mul_pow, h1, one_pow]
    calc (E - 1) ^ (n - 1) = (E ^ (n - 1) * Ei ^ (n - 1)) * (E - 1) ^ (n - 1) := by rw [h4, one_mul]
      _ = E ^ (n - 1) * (Ei ^ (n - 1) * (E - 1) ^ (n - 1)) := by rw [mul_assoc]
      _ = 0 := by rw [h3, mul_zero]
  · rw [inv_sub_one_pow E Ei h1 h2, b]; simp

end CFSG.LeanEval.Ore.F2
