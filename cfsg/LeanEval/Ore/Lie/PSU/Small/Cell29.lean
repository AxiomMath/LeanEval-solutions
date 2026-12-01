module

public import LeanEval.Ore.Lie.PSU.Small.Cell28

/-!
# Block LDU in `SU_{m+1+m}(σ)` as group elements (odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- group element with prescribed block matrix and inverse (odd `n`) -/
@[expose] def glOfBlkO (m : ℕ) (M Mi : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K)
    (h1 : M * Mi = 1) (h2 : Mi * M = 1) : GL (Fin (m + 1 + m)) K :=
  ⟨(rrO K m).symm M, (rrO K m).symm Mi, by rw [← map_mul, h1, map_one],
    by rw [← map_mul, h2, map_one]⟩

theorem rrO_glOfBlkO (M Mi : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K)
    (h1 : M * Mi = 1) (h2 : Mi * M = 1) :
    rrO K m ((glOfBlkO m M Mi h1 h2 : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = M := by
  simp [glOfBlkO]

theorem rrO_inv (g : GL (Fin (m + 1 + m)) K)
    (M : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K)
    (h : rrO K m g.val = M) (Mi : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K)
    (h1 : M * Mi = 1) : rrO K m (g⁻¹).val = Mi := by
  have h0 : rrO K m g.val * rrO K m (g⁻¹).val = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [h] at h0
  have h2 : Mi * M = 1 := mul_eq_one_comm.1 h1
  calc _ = (Mi * M) * rrO K m (g⁻¹).val := by rw [h2, Matrix.one_mul]
    _ = Mi := by rw [Matrix.mul_assoc, h0, Matrix.mul_one]

end CFSG.LeanEval.Ore.SUn.Cell
