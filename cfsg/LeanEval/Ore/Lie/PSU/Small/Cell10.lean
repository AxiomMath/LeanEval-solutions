module

public import LeanEval.Ore.Lie.PSU.Small.Cell9

/-!
# Odd cell lemma: main algebra at `ι`-level (S-P1, odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem odd_main (hσ : ∀ x, σ (σ x) = x) (c : K) (hc0 : c ≠ 0) (hc : σ c = -c)
    (a : K) (ha : a + σ a = -1) (J : Matrix ι ι K) (hJ : adjM σ J = J) (hJJ : J * J = 1)
    (B D : Matrix ι ι K) (e : Matrix (Fin 1) ι K)
    (hiso : adjM σ e * e + adjM σ B * (J * D) + adjM σ D * (adjM σ J * B) = 0)
    (hinj : ∀ x : ι → K, B.mulVec x = 0 → e.mulVec x = 0 → D.mulVec x = 0 → x = 0) :
    ∃ (v : Matrix (Fin 1) ι K) (Z : Matrix ι ι K),
      J * Z + adjM σ Z * J + adjM σ v * v = 0 ∧
      IsUnit (D + (Z * B + (-(J * adjM σ v)) * e)) := by
  obtain ⟨v, hv⟩ := exists_v B e (ker_le J B D e hiso)
  have hker : ∀ x, B.mulVec x = 0 → e.mulVec x = 0 := ker_le J B D e hiso
  set D2 : Matrix ι ι K := J * D + (1 + a) • (adjM σ v * v * B) with hD2
  have hskew : adjM σ B * D2 + adjM σ D2 * B = 0 := by
    have h1 : adjM σ e * e = adjM σ B * (adjM σ v * v * B) := by
      rw [hv, adjM_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, adjM_mul]
      simp only [Matrix.mul_assoc]
    have h2 : (1 + a) + σ (1 + a) = 1 := by rw [map_add, map_one]; linear_combination ha
    rw [hD2, adjM_add, adjM_smul, adjM_mul, adjM_mul, adjM_mul, adjM_adjM hσ, hJ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    have hh := hiso
    rw [h1, hJ] at hh
    have key : adjM σ B * (J * D) + (1 + a) • (adjM σ B * (adjM σ v * (v * B))) +
        (adjM σ D * (J * B) + σ (1 + a) • (adjM σ B * (adjM σ v * (v * B)))) =
        (adjM σ B * (adjM σ v * v * B) + adjM σ B * (J * D) + adjM σ D * (J * B)) +
        ((1 + a) + σ (1 + a) - 1) • (adjM σ B * (adjM σ v * (v * B))) := by
      simp only [Matrix.mul_assoc]; module
    rw [key, hh, h2]; simp
  have hfull : ∀ x : ι → K, B.mulVec x = 0 → D2.mulVec x = 0 → x = 0 := by
    intro x h1 h2
    have h3 : D.mulVec x = 0 := by
      have : (J * D).mulVec x = 0 := by
        have e1 : (adjM σ v * v * B).mulVec x = 0 := by
          rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
        rw [hD2, Matrix.add_mulVec, Matrix.smul_mulVec, e1, smul_zero, add_zero] at h2
        exact h2
      have := congrArg J.mulVec this
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hJJ, Matrix.one_mul, Matrix.mulVec_zero] at this
    exact hinj x h1 (hker x h1) h3
  obtain ⟨S, hS, hSu⟩ := core hσ c hc0 hc B D2 hskew hfull
  refine ⟨v, J * (a • (adjM σ v * v) + S), ?_, ?_⟩
  · rw [adjM_mul, hJ]
    simp only [adjM_add, adjM_smul, adjM_mul, adjM_adjM hσ, hS, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc J J, hJJ,
      Matrix.one_mul]
    have h : a + σ a + 1 = 0 := by linear_combination ha
    have key : a • (adjM σ v * v) + S + (σ a • (adjM σ v * (v * (1 : Matrix ι ι K))) + -S * (1 : Matrix ι ι K)) + adjM σ v * v =
        (a + σ a + 1) • (adjM σ v * v) := by
      simp only [Matrix.mul_one, Matrix.neg_mul]; module
    rw [key, h, zero_smul]
  · have : D + (J * (a • (adjM σ v * v) + S) * B + (-(J * adjM σ v)) * e) = J * (D2 + S * B) := by
      rw [hD2, hv]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc J J, hJJ, Matrix.one_mul, neg_neg]
      module
    rw [this]
    exact (unitOf J J hJJ hJJ).mul hSu

end CFSG.LeanEval.Ore.SUn.Cell
