module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelOK

/-!
# `GoodFlip` for singular `S`

For `S v = 0` the Hermitian matrices `T_x = x v* + v x*` give `T_x S = v ζᵀ` (rank one) with
`ζ = x* S`, and `det (1 + T_x S) = 1`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] (σ : K →+* K)

/-- `x v* + v x*` -/
@[expose] def Tfam (σ : K →+* K) (x v : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => x i * σ (v j) + v i * σ (x j)

theorem Tfam_herm (hσσ : ∀ x, σ (σ x) = x) (x v : Fin 3 → K) : HermM σ (Tfam σ x v) := by
  unfold HermM
  ext i j
  rw [adjN_apply]
  simp [Tfam, hσσ, add_comm, mul_comm]

/-- the row vector `x* S` -/
@[expose] def zeta (σ : K →+* K) (S : Matrix (Fin 3) (Fin 3) K) (x : Fin 3 → K) : Fin 3 → K :=
  fun j => ∑ l, σ (x l) * S l j

theorem Tfam_mul (hσσ : ∀ x, σ (σ x) = x) {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S)
    {v : Fin 3 → K} (hv : S.mulVec v = 0) (x : Fin 3 → K) :
    Tfam σ x v * S = Matrix.vecMulVec v (zeta σ S x) := by
  have hsym : ∀ r c, σ (S c r) = S r c := fun r c => by
    have := congrFun (congrFun hS r) c
    rwa [adjN_apply] at this
  have hvS : ∀ j, ∑ l, σ (v l) * S l j = 0 := by
    intro j
    have h1 := congrFun hv j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    have : σ (∑ l, S j l * v l) = 0 := by rw [h1, map_zero]
    rw [map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hsym l j, mul_comm]
  ext i j
  simp only [Matrix.mul_apply, Tfam, Matrix.of_apply, Matrix.vecMulVec_apply, zeta]
  have : ∑ l, (x i * σ (v l) + v i * σ (x l)) * S l j =
      x i * (∑ l, σ (v l) * S l j) + v i * ∑ l, σ (x l) * S l j := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_ <;> ring
  rw [this, hvS j]; ring

theorem zeta_dot (hσσ : ∀ x, σ (σ x) = x) {S : Matrix (Fin 3) (Fin 3) K} (hS : HermM σ S)
    {v : Fin 3 → K} (hv : S.mulVec v = 0) (x : Fin 3 → K) :
    ∑ j, zeta σ S x j * v j = 0 := by
  unfold zeta
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ l, ∑ j, σ (x l) * S l j * v j = σ (x l) * ∑ j, S l j * v j := fun l => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  simp only [this]
  have h0 : ∀ l, ∑ j, S l j * v j = 0 := fun l => by
    have := congrFun hv l
    simpa [Matrix.mulVec, dotProduct] using this
  simp [h0]

end CFSG.LeanEval.Ore.SUn
