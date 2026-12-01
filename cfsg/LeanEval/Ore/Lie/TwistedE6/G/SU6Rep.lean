module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Data
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The representation `SL₆(k) →* End(V₂₇)` : `6* ⊕ Λ²(6) ⊕ 6*` (the `SU₆` embedding)

`dualM g = D (g⁻¹)ᵀ D` with `D = diag((-1)^r)` (so that the simple root elements act without signs),
`wedgeM g` the minors.  The hom property is formal from the block structure.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley Matrix
open scoped MatrixGroups

variable (k : Type*) [Field k]

/-- the sign diagonal -/
@[expose] def Dm : Matrix (Fin 6) (Fin 6) k := Matrix.diagonal fun r => (-1 : k) ^ (r : ℕ)

theorem Dm_mul_self : Dm k * Dm k = 1 := by
  rw [Dm, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [← pow_add, ← two_mul, pow_mul]
  · simp [Matrix.diagonal_apply, h]

/-- the matrix of `g` on the dual standard module, in the signed dual basis -/
@[expose] def dualM : SL(6, k) →* Matrix (Fin 6) (Fin 6) k where
  toFun g := Dm k * ((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k)ᵀ * Dm k
  map_one' := by
    simp only [inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one, mul_one]
    exact Dm_mul_self k
  map_mul' g h := by
    have hS := Dm_mul_self k
    simp only [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
    generalize ((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k)ᵀ = G
    generalize ((h⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k)ᵀ = H
    generalize Dm k = S at hS ⊢
    calc S * (G * H) * S = S * G * (S * S) * H * S := by rw [hS]; simp only [mul_assoc, mul_one]
      _ = _ := by simp only [mul_assoc]

/-- the block matrix of `g` on `6* ⊕ Λ² ⊕ 6*` -/
@[expose] def blockM (g : SL(6, k)) : Matrix (Fin 6 ⊕ (Fin 15 ⊕ Fin 6)) (Fin 6 ⊕ (Fin 15 ⊕ Fin 6)) k :=
  Matrix.fromBlocks (dualM k g) 0 0
    (Matrix.fromBlocks (wedgeM (g : Matrix (Fin 6) (Fin 6) k)) 0 0 (dualM k g))

theorem blockM_mul (g h : SL(6, k)) : blockM k (g * h) = blockM k g * blockM k h := by
  simp only [blockM, Matrix.fromBlocks_multiply, map_mul, Matrix.SpecialLinearGroup.coe_mul,
    wedgeM_mul]
  simp

theorem blockM_one : blockM k 1 = 1 := by
  simp only [blockM, map_one, Matrix.SpecialLinearGroup.coe_one, wedgeM_one]
  rw [← Matrix.fromBlocks_one, ← Matrix.fromBlocks_one]

/-- the matrix of `g` in the weight basis of `V₂₇` -/
@[expose] noncomputable def N6 (g : SL(6, k)) : Matrix (Fin e6Data.d) (Fin e6Data.d) k :=
  (blockM k g).submatrix su6E su6E

theorem N6_mul (g h : SL(6, k)) : N6 k (g * h) = N6 k g * N6 k h := by
  unfold N6
  rw [blockM_mul, Matrix.submatrix_mul_equiv (blockM k g) (blockM k h) su6E su6E su6E]

theorem N6_one : N6 k 1 = 1 := by
  unfold N6
  rw [blockM_one]
  exact Matrix.submatrix_one_equiv su6E

/-- `φ₆ : SL₆(k) →* End V₂₇` -/
@[expose] noncomputable def phi6 : SL(6, k) →* Module.End k (Fin e6Data.d →₀ k) where
  toFun g := (Matrix.toLinAlgEquiv (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _))
    (N6 k g)
  map_one' := by rw [N6_one]; exact map_one _
  map_mul' g h := by rw [N6_mul]; exact map_mul _ _ _

end CFSG.LeanEval.Ore.TwistedE6Core
