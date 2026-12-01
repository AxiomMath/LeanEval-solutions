module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegBig
public import Mathlib.Tactic.Module

/-!
# Algebra for `neg3_Rk1b`: the lower-left block after `low(s z zᵀ)`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `ρ`, `τ` of the decomposition `L = v ρᵀ + z τᵀ`. -/
@[expose] def rhoV (v z p u : Fin n → K) (μ s : K) : Fin n → K :=
  μ • v - (μ * s * (v ⬝ᵥ p) + s * (z ⬝ᵥ u)) • z

@[expose] def tauV (v z p u : Fin n → K) (s : K) : Fin n → K :=
  (s * (z ⬝ᵥ u)) • v - (-(z ⬝ᵥ p) + (z ⬝ᵥ u) * (v ⬝ᵥ p)) • z

theorem L_apply (A Dm B : Matrix (Fin n) (Fin n) K) (u v z : Fin n → K) (μ s : K)
    (hA : A = vecMulVec u v - 1) (hDm : Dm = Aᵀ) (hvu : v ⬝ᵥ u = -1) (h3 : (3 : K) = 0)
    (hs : s * s = 1) (x : Fin n → K) :
    ((μ • vecMulVec v v + s • vecMulVec z z) * (A * (1 - B * (s • vecMulVec z z))) -
        Dm * (s • vecMulVec z z)) *ᵥ x =
      (rhoV v z (B *ᵥ z) u μ s ⬝ᵥ x) • v + (tauV v z (B *ᵥ z) u s ⬝ᵥ x) • z := by
  have hvA : v ᵥ* A = v := by
    rw [hA, Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, hvu, Matrix.vecMul_one]
    have : (-1 : K) • v - v = (-2 : K) • v := by module
    rw [this]
    have h2 : (-2 : K) = 1 := by linear_combination (-1 : K) * h3
    rw [h2, one_smul]
  have hzA : z ᵥ* A = (z ⬝ᵥ u) • v - z := by
    rw [hA, Matrix.vecMul_sub, Matrix.vecMul_vecMulVec, Matrix.vecMul_one]
  have eT : (1 - B * (s • vecMulVec z z)) *ᵥ x = x - (s * (z ⬝ᵥ x)) • (B *ᵥ z) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_smul, Matrix.mul_vecMulVec,
      Matrix.smul_mulVec, vmv_mulVec, smul_smul]
  have eE : (A * (1 - B * (s • vecMulVec z z))) *ᵥ x =
      A *ᵥ x - (s * (z ⬝ᵥ x)) • (A *ᵥ (B *ᵥ z)) := by
    rw [← Matrix.mulVec_mulVec, eT, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have dv : ∀ y, v ⬝ᵥ (A *ᵥ y) = v ⬝ᵥ y := fun y => by
    rw [Matrix.dotProduct_mulVec, hvA]
  have dz : ∀ y, z ⬝ᵥ (A *ᵥ y) = (z ⬝ᵥ u) * (v ⬝ᵥ y) - z ⬝ᵥ y := fun y => by
    rw [Matrix.dotProduct_mulVec, hzA, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have eD : Dm *ᵥ ((s • vecMulVec z z) *ᵥ x) = (s * (z ⬝ᵥ x)) • ((z ⬝ᵥ u) • v - z) := by
    rw [hDm, Matrix.smul_mulVec, vmv_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_transpose, hzA, smul_smul]
  have eC : ∀ y : Fin n → K, (μ • vecMulVec v v + s • vecMulVec z z) *ᵥ y =
      (μ * (v ⬝ᵥ y)) • v + (s * (z ⬝ᵥ y)) • z := fun y => by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, vmv_mulVec, vmv_mulVec,
      smul_smul, smul_smul]
  have h1 : ((μ • vecMulVec v v + s • vecMulVec z z) * (A * (1 - B * (s • vecMulVec z z)))) *ᵥ x =
      (μ • vecMulVec v v + s • vecMulVec z z) *ᵥ ((A * (1 - B * (s • vecMulVec z z))) *ᵥ x) :=
    (Matrix.mulVec_mulVec _ _ _).symm
  have h2 : (Dm * (s • vecMulVec z z)) *ᵥ x = Dm *ᵥ ((s • vecMulVec z z) *ᵥ x) :=
    (Matrix.mulVec_mulVec _ _ _).symm
  rw [Matrix.sub_mulVec, h1, h2, eE, eD, eC]
  simp only [dotProduct_sub, dotProduct_smul, dv, dz, smul_eq_mul, rhoV, tauV, sub_dotProduct,
    smul_dotProduct, hvu]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (-((z ⬝ᵥ x) * ((z ⬝ᵥ u) * (v ⬝ᵥ B *ᵥ z) - z ⬝ᵥ B *ᵥ z)) * z i) * hs

end CFSG.LeanEval.Ore
