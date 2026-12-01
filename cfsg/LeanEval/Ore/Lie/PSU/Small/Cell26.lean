module

public import LeanEval.Ore.Lie.PSU.Small.Cell25

/-!
# Odd `n`: the lower radical `radVO`; both radicals lie in `SUn`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] (σ : K →+* K) (m : ℕ)

/-- block form of a lower Heisenberg element -/
@[expose] def lowB (v : Matrix (Fin 1) (Fin m) K) (Y1 : Matrix (Fin m) (Fin m) K)
    (Y2 : Matrix (Fin m) (Fin 1) K) :
    Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K :=
  fromBlocks (fromBlocks 1 0 v 1) 0 (fromCols Y1 Y2) 1

theorem lowB_mul (v v' : Matrix (Fin 1) (Fin m) K) (Y1 Y1' : Matrix (Fin m) (Fin m) K)
    (Y2 Y2' : Matrix (Fin m) (Fin 1) K) :
    lowB m v Y1 Y2 * lowB m v' Y1' Y2' = lowB m (v + v') (Y1 + Y2 * v' + Y1') (Y2 + Y2') := by
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [lowB, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, fromBlocks,
      Matrix.fromCols, Fin.eq_zero, add_comm]

theorem lowB_one : lowB m (0 : Matrix (Fin 1) (Fin m) K) 0 0 = 1 := by
  ext ((i | i) | i) ((j | j) | j) <;> simp [lowB, Matrix.one_apply, fromBlocks, Matrix.fromCols]

/-- the lower unipotent radical, `n = m + 1 + m` -/
@[expose] def radVO : Subgroup (GL (Fin (m + 1 + m)) K) where
  carrier := {g | g ∈ Un σ (m + 1 + m) ∧ ∃ (v : Matrix (Fin 1) (Fin m) K)
    (Y1 : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K),
    rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = lowB m v Y1 Y2}
  one_mem' := ⟨(Un σ _).one_mem, 0, 0, 0, by simp [lowB_one]⟩
  mul_mem' := by
    rintro g h ⟨hg, v, Y1, Y2, hgX⟩ ⟨hh, v', Y1', Y2', hhX⟩
    exact ⟨(Un σ _).mul_mem hg hh, _, _, _, by rw [Units.val_mul, map_mul, hgX, hhX, lowB_mul]⟩
  inv_mem' := by
    rintro g ⟨hg, v, Y1, Y2, hgX⟩
    refine ⟨(Un σ _).inv_mem hg, -v, -(Y1 + Y2 * (-v)), -Y2, ?_⟩
    have h : rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) *
        rrO K m ((g⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h' : lowB m (-v) (-(Y1 + Y2 * (-v))) (-Y2) *
        rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = 1 := by
      rw [hgX, lowB_mul, ← lowB_one]
      congr 1
      · simp
      · simp
      · simp
    calc rrO K m ((g⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)
        = (lowB m (-v) (-(Y1 + Y2 * (-v))) (-Y2) *
          rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) *
          rrO K m ((g⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) := by
          rw [h', Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

variable {σ m}

theorem det_rrO (g : GL (Fin (m + 1 + m)) K) :
    (rrO K m g.val).det = g.val.det :=
  Matrix.det_reindex_self _ _

theorem radUO_le_SUn : radUO σ m ≤ SUn σ (m + 1 + m) := by
  rintro g ⟨hg, u, X, hgX⟩
  refine ⟨hg, ?_⟩
  rw [← det_rrO g, hgX]; simp [det_fromBlocks_zero₂₁]

theorem radVO_le_SUn : radVO σ m ≤ SUn σ (m + 1 + m) := by
  rintro g ⟨hg, u, X, Y2, hgX⟩
  refine ⟨hg, ?_⟩
  rw [← det_rrO g, hgX, lowB, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]; simp

end CFSG.LeanEval.Ore.SUn.Cell
