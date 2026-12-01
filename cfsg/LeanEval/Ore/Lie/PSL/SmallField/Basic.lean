module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.LeanEval.Ore

variable {n : ℕ} {K : Type} [Field K]

/-- Thompson's criterion: if `g * D = S * D * S⁻¹` with `S D ∈ SL`, then `g = [S, D]`. -/
theorem commutator_of_conj_eq {G : Type*} [Group G] (g D S : G) (h : g * D = S * D * S⁻¹) :
    g = S * D * S⁻¹ * D⁻¹ := by
  rw [← h]; group

/-- Conjugating an element of `SL_n(K)` by a `GL_n(K)` element preserves membership of the form
`(x*y*x⁻¹*y⁻¹) * z` with `z` central: i.e. the "commutator up to the center" property is
conjugation invariant under `GL`. -/
theorem sl_conj_mem (P : Matrix.GeneralLinearGroup (Fin n) K) (x : Matrix.SpecialLinearGroup (Fin n) K) :
    ∃ x' : Matrix.SpecialLinearGroup (Fin n) K,
      (x' : Matrix (Fin n) (Fin n) K) = (P : Matrix (Fin n) (Fin n) K) * x * ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
  refine ⟨⟨(P : Matrix (Fin n) (Fin n) K) * x * ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K), ?_⟩, rfl⟩
  rw [Matrix.det_mul, Matrix.det_mul, x.2, mul_one, ← Matrix.det_mul]
  have : (P : Matrix (Fin n) (Fin n) K) * ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
    rw [← Units.val_mul]; simp
  rw [this]; simp

end CFSG.LeanEval.Ore
