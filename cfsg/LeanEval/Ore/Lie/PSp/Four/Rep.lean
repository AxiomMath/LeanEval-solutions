module

public import CFSG.ClassicalInvolution.Models.SymplecticPairs.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The representation `g ↦ g ⊗ g` of `PSp_4(K)` on `K^16`

Scalars of `Sp_4` are `±1`, so `g ↦ g ⊗ g` factors through `PSp_4(K)`. It feeds the
counting certificate `ore_of_matcert` (`Sporadic/MatCert.lean`).
-/

public section

namespace CFSG.LeanEval.Ore.PSp4

open Matrix CFSG.Open CFSG.ClassicalInvolution.Models.SymplecticPairs
open CFSG.LieType.Universal.Symplectic.SpExtras (mat)
open scoped Kronecker

variable {K : Type} [Field K]

/-- Reindex a `(Fin 2 ⊕ Fin 2)`-matrix to `Fin 4`. -/
@[expose] def m4 (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) : Matrix (Fin 4) (Fin 4) K :=
  reindex finSumFinEquiv finSumFinEquiv M

/-- `M ⊗ M`, reindexed to `Fin 16`. -/
@[expose] def kron16 (M : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 16) (Fin 16) K :=
  reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ M)

theorem m4_mul (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) : m4 (A * B) = m4 A * m4 B := by
  simp [m4, Matrix.submatrix_mul_equiv]

theorem kron16_mul (A B : Matrix (Fin 4) (Fin 4) K) : kron16 (A * B) = kron16 A * kron16 B := by
  simp [kron16, Matrix.mul_kronecker_mul, Matrix.submatrix_mul_equiv]

theorem kron16_one : kron16 (1 : Matrix (Fin 4) (Fin 4) K) = 1 := by
  simp [kron16, Matrix.one_kronecker_one]

/-- `g ↦ g ⊗ g` on `Sp_4(K)`. -/
@[expose] noncomputable def ρ₀ (K : Type) [Field K] : StatedSp 2 K →* Matrix (Fin 16) (Fin 16) K where
  toFun x := kron16 (m4 (mat 2 K x))
  map_one' := by
    show kron16 (m4 (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K)) = 1
    simp [m4, kron16_one]
  map_mul' x y := by
    show kron16 (m4 ((mat 2 K x) * (mat 2 K y))) = _
    rw [m4_mul, kron16_mul]

theorem scalar_sq {x : StatedSp 2 K}
    (hx : x ∈ (StatedScalars (Fin 2 ⊕ Fin 2) K).subgroupOf (StatedSp 2 K)) :
    ∃ c : K, c * c = 1 ∧ mat 2 K x = c • 1 := by
  rw [Subgroup.mem_subgroupOf] at hx
  obtain ⟨c, hc⟩ := hx
  have hm : mat 2 K x = (c : K) • 1 := by
    rw [show mat 2 K x = ((x : GL (Fin 2 ⊕ Fin 2) K) : Matrix _ _ K) from rfl, ← hc]
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.smul_one_eq_diagonal]
  refine ⟨c, ?_, hm⟩
  have h := mat_transpose_mul_gram_mul x
  rw [hm] at h
  have h2 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  have hg : CFSG.ClassicalInvolution.Models.SymplecticPairs.gram K 2 (Sum.inl 0) (Sum.inr 0) = 1 := by
    simp [CFSG.ClassicalInvolution.Models.SymplecticPairs.gram]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, hg] at h2
  simpa [mul_assoc] using h2

theorem ρ₀_scalar (x : StatedSp 2 K)
    (hx : x ∈ (StatedScalars (Fin 2 ⊕ Fin 2) K).subgroupOf (StatedSp 2 K)) : ρ₀ K x = 1 := by
  obtain ⟨c, hc, hm⟩ := scalar_sq hx
  show kron16 (m4 (mat 2 K x)) = 1
  rw [hm]
  have : m4 (c • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K)) = c • 1 := by
    simp [m4, Matrix.submatrix_smul]
  rw [this, kron16, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
    smul_smul, hc, one_smul]
  simp

/-- `g ↦ g ⊗ g` on `PSp_4(K)`. -/
@[expose] noncomputable def ρ (K : Type) [Field K] :
    StatedProj (StatedSp 2 K) →* Matrix (Fin 16) (Fin 16) K :=
  QuotientGroup.lift _ (ρ₀ K) ρ₀_scalar

theorem ρ_mk (x : StatedSp 2 K) :
    ρ K (QuotientGroup.mk x) = kron16 (m4 (mat 2 K x)) := rfl

end CFSG.LeanEval.Ore.PSp4
