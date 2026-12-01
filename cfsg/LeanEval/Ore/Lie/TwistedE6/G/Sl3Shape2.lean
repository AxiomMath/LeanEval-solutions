module

public import LeanEval.Ore.Lie.TwistedE6.G.Sl3Shape

/-!
# Normal forms for non-scalar matrices of `SL₃(F)`: the theorem `sl3_shape`
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open Matrix
open scoped MatrixGroups

variable {F : Type*} [Field F]

theorem det_shape_mat (x y z u s t : F) :
    (!![0, x, u; 1, y, s; 0, z, t] : Matrix (Fin 3) (Fin 3) F).det = -(x * t) + u * z := by
  simp [Matrix.det_fin_three]

theorem sl3_shape (A : SL(3, F)) (hA : ∀ a : F, (A : Matrix (Fin 3) (Fin 3) F) ≠ a • 1) :
    ∃ P : SL(3, F),
      (∃ z s t : F, z ≠ 0 ∧ (A : Matrix (Fin 3) (Fin 3) F) * P = P * !![0, 0, z⁻¹; 1, 0, s; 0, z, t]) ∨
      (∃ x y u s t : F, x * t = -1 ∧
        (A : Matrix (Fin 3) (Fin 3) F) * P = P * !![0, x, u; 1, y, s; 0, 0, t]) := by
  set Am : Matrix (Fin 3) (Fin 3) F := (A : Matrix (Fin 3) (Fin 3) F) with hAm
  obtain ⟨v, i, hd⟩ := exists_cyclic_pair Am hA
  set w : Fin 3 → F := (colsM v (Am.mulVec v) (Pi.single i 1)).det⁻¹ • Pi.single i 1 with hw
  have hdw : (colsM v (Am.mulVec v) w).det = 1 := by
    rw [hw, det_colsM_smul]; exact inv_mul_cancel₀ hd
  obtain ⟨x, y, z, u, s, t, hx, hu, hM⟩ := shape_gen Am v w hdw
  have hdA : Am.det = 1 := A.2
  have hdM : (!![0, x, u; 1, y, s; 0, z, t] : Matrix (Fin 3) (Fin 3) F).det = 1 := by
    have := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_mul, hdA, hdw] at this
    simpa using this.symm
  rw [det_shape_mat] at hdM
  by_cases hz : z = 0
  · refine ⟨⟨colsM v (Am.mulVec v) w, hdw⟩, Or.inr ⟨x, y, u, s, t, ?_, ?_⟩⟩
    · subst hz; linear_combination (-1 : F) * hdM
    · subst hz; exact hM
  · -- cyclic vector `v`
    set c2 : Fin 3 → F := z⁻¹ • Am.mulVec (Am.mulVec v) with hc2
    have hdc : (colsM v (Am.mulVec v) c2).det = 1 := by
      rw [hc2, det_colsM_smul, hx, det_colsM_comb, hdw]; field_simp
    obtain ⟨x', y', z', u', s', t', hx', hu', hM'⟩ := shape_gen Am v c2 hdc
    have hxz : x' = 0 ∧ y' = 0 ∧ z' = z := by
      refine colsM_coords_unique v (Am.mulVec v) c2 hdc x' y' z' 0 0 z ?_
      rw [← hx']; simp [hc2]; rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    obtain ⟨rfl, rfl, rfl⟩ := hxz
    have hdM' := congrArg Matrix.det hM'
    rw [Matrix.det_mul, Matrix.det_mul, hdA, hdc, det_shape_mat] at hdM'
    have hu1 : u' = z'⁻¹ := by
      have : u' * z' = 1 := by linear_combination -hdM'
      exact eq_inv_of_mul_eq_one_left this
    refine ⟨⟨colsM v (Am.mulVec v) c2, hdc⟩, Or.inl ⟨z', s', t', hz, ?_⟩⟩
    rw [← hu1]; exact hM'

end CFSG.LeanEval.Ore.TwistedE6Core
