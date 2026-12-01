module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Ldu
public import Mathlib.Tactic.Module

/-!
# The factor `Φ = 1 + Y·X(c⁻¹)` for the rank-one Heisenberg moves (odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the rank-one Heisenberg parameters -/
@[expose] def uPar (p : Matrix (Fin m) (Fin 1) K) (lam : K) : Matrix (Fin m) (Fin 1) K :=
  Jm K m * (lam • p)

@[expose] def X1Par (σ : K →+* K) (p : Matrix (Fin m) (Fin 1) K) (lam c1 : K) :
    Matrix (Fin m) (Fin m) K :=
  Jm K m * ((c1 - lam * σ lam) • (p * adjM σ p))

@[expose] def X2Par (σ : K →+* K) (p : Matrix (Fin m) (Fin 1) K) (lam : K) :
    Matrix (Fin 1) (Fin m) K :=
  -(adjM σ (uPar p lam) * Jm K m)

theorem X2Par_eq (p : Matrix (Fin m) (Fin 1) K) (lam : K) :
    X2Par σ p lam = -(σ lam • adjM σ p) := by
  rw [X2Par, uPar, adjM_mul, adjM_smul, adjM_Jm]
  simp only [Matrix.smul_mul, Matrix.mul_assoc, Jm_mul_Jm, Matrix.mul_one]

theorem uPar_adj (p : Matrix (Fin m) (Fin 1) K) (lam : K) :
    adjM σ (uPar p lam) = σ lam • (adjM σ p * Jm K m) := by
  rw [uPar, adjM_mul, adjM_smul, adjM_Jm, Matrix.smul_mul]

/-- the conjugation factor -/
theorem phi_alg (Y1 : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K)
    (p : Matrix (Fin m) (Fin 1) K) (lam c1 : K) :
    Y1 * (-X1Par σ p lam c1 + uPar p lam * X2Par σ p lam) + Y2 * (-X2Par σ p lam) =
      (-(c1 • (Y1 * Jm K m * p)) + σ lam • Y2) * adjM σ p := by
  rw [X2Par_eq]
  simp only [X1Par, uPar, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, smul_neg, neg_neg, Matrix.mul_sub,
    Matrix.sub_mul, smul_smul, sub_smul, smul_sub]
  module

/-- the Heisenberg relation for the rank-one parameters -/
theorem hX1_par (hσ : ∀ x, σ (σ x) = x) (p : Matrix (Fin m) (Fin 1) K) (lam c1 : K)
    (hc1 : c1 + σ c1 = lam * σ lam) :
    Jm K m * X1Par σ p lam c1 + adjM σ (Jm K m * X1Par σ p lam c1) +
      (Jm K m * uPar p lam) * adjM σ (Jm K m * uPar p lam) = 0 := by
  have hpp : adjM σ (p * adjM σ p) = p * adjM σ p := by
    rw [adjM_mul, adjM_adjM hσ]
  have e1 : Jm K m * X1Par σ p lam c1 = (c1 - lam * σ lam) • (p * adjM σ p) := by
    rw [X1Par, ← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul]
  have e2 : Jm K m * uPar p lam = lam • p := by
    rw [uPar, ← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul]
  rw [e1, e2, adjM_smul, hpp, adjM_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_sub]
  have hN : σ (lam * σ lam) = lam * σ lam := by rw [map_mul, hσ, mul_comm]
  rw [hN, ← add_smul, ← add_smul]
  have : (c1 - lam * σ lam + (σ c1 - lam * σ lam) + σ lam * lam) = 0 := by
    linear_combination hc1
  rw [this, zero_smul]

end CFSG.LeanEval.Ore.SUn.Cell
