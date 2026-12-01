module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.LeanEval.Ore

variable {n : ℕ} {K : Type} [Field K]

open Matrix

/-- SL-conjugacy criterion (item 1).  If `P D P⁻¹ = A D` for some `P ∈ GL_n(K)` and the
centraliser of `D` in `GL_n(K)` has surjective determinant, then `A = [S, D]` for some
`S ∈ SL_n(K)`. -/
theorem exists_sl_conj_of_gl_conj
    (A D : SpecialLinearGroup (Fin n) K) (P : GeneralLinearGroup (Fin n) K)
    (hP : (P : Matrix (Fin n) (Fin n) K) * D = ((A * D : SpecialLinearGroup (Fin n) K) :
      Matrix (Fin n) (Fin n) K) * P)
    (hdet : ∀ c : Kˣ, ∃ Z : GeneralLinearGroup (Fin n) K,
      (Z : Matrix (Fin n) (Fin n) K) * D = D * (Z : Matrix (Fin n) (Fin n) K) ∧
        Matrix.GeneralLinearGroup.det Z = c) :
    ∃ S : SpecialLinearGroup (Fin n) K, A = S * D * S⁻¹ * D⁻¹ := by
  obtain ⟨Z, hZ, hZd⟩ := hdet (Matrix.GeneralLinearGroup.det P)⁻¹
  set Q : Matrix (Fin n) (Fin n) K := (P : Matrix (Fin n) (Fin n) K) * Z with hQ
  have hQdet : Q.det = 1 := by
    have h1 := congrArg Units.val (show Matrix.GeneralLinearGroup.det (P * Z) = 1 by
      rw [map_mul, hZd]; simp)
    simpa [hQ, Matrix.GeneralLinearGroup.val_det_apply] using h1
  let S : SpecialLinearGroup (Fin n) K := ⟨Q, hQdet⟩
  have hZi : (Z : Matrix (Fin n) (Fin n) K) * (Z⁻¹ : GeneralLinearGroup (Fin n) K) = 1 := by
    rw [← Units.val_mul]; simp
  refine ⟨S, ?_⟩
  have key : (A * D : SpecialLinearGroup (Fin n) K) * S = S * D := by
    apply Subtype.ext
    show ((A * D : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * Q = Q * (D : Matrix (Fin n) (Fin n) K)
    rw [hQ, ← Matrix.mul_assoc, ← hP, Matrix.mul_assoc, Matrix.mul_assoc, ← hZ]
  have : A * D = S * D * S⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]; exact key
  rw [← this]; group

end CFSG.LeanEval.Ore
