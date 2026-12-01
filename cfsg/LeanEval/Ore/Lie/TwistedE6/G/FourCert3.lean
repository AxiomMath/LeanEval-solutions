module

public import LeanEval.Ore.Lie.TwistedE6.G.FourCert2
public import LeanEval.Ore.Lie.TwistedE6.G.FourCertF
public import LeanEval.Ore.Lie.TwistedE6.G.SU6Mem

/-!
# ²E₆(4), node 0: the matrix `N6'` of `φ₆` from `g` and `g⁻¹`, compatible with ring maps
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcResidue
  CFSG.LieType.Steinberg.TwistedE6 Matrix
open scoped MatrixGroups

/-- the block matrix of `g` from the matrices `G = g` and `Gi = g⁻¹` -/
@[expose] def blockM' {K : Type*} [Field K] (G Gi : Matrix (Fin 6) (Fin 6) K) :
    Matrix (Fin 6 ⊕ (Fin 15 ⊕ Fin 6)) (Fin 6 ⊕ (Fin 15 ⊕ Fin 6)) K :=
  Matrix.fromBlocks (Dm K * Giᵀ * Dm K) 0 0
    (Matrix.fromBlocks (wedgeM G) 0 0 (Dm K * Giᵀ * Dm K))

/-- the matrix of `φ₆(g)` on `V₂₇` -/
@[expose] noncomputable def N6' {K : Type*} [Field K] (G Gi : Matrix (Fin 6) (Fin 6) K) :
    Matrix (Fin e6Data.d) (Fin e6Data.d) K := (blockM' G Gi).submatrix su6E su6E

theorem N6_eq {K : Type*} [Field K] (g : SL(6, K)) :
    N6 K g = N6' (g : Matrix (Fin 6) (Fin 6) K) ((g⁻¹ : SL(6, K)) : Matrix (Fin 6) (Fin 6) K) := rfl

theorem Dm_map {K L : Type*} [Field K] [Field L] (e : K →+* L) : (Dm K).map e = Dm L := by
  ext i j
  simp only [Dm, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem wedgeM_map {K L : Type*} [Field K] [Field L] (e : K →+* L) (G : Matrix (Fin 6) (Fin 6) K) :
    (wedgeM G).map e = wedgeM (G.map e) := by
  ext a b
  simp [wedgeM]

theorem blockM'_map {K L : Type*} [Field K] [Field L] (e : K →+* L) (G Gi : Matrix (Fin 6) (Fin 6) K) :
    (blockM' G Gi).map e = blockM' (G.map e) (Gi.map e) := by
  unfold blockM'
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map]
  simp only [Matrix.map_mul, Matrix.transpose_map, Dm_map, wedgeM_map, Matrix.map_zero _ (map_zero e)]

theorem N6'_map {K L : Type*} [Field K] [Field L] (e : K →+* L) (G Gi : Matrix (Fin 6) (Fin 6) K) :
    (N6' G Gi).map e = N6' (G.map e) (Gi.map e) := by
  unfold N6'
  rw [← Matrix.submatrix_map, blockM'_map]

end CFSG.LeanEval.Ore.TwistedE6Core
