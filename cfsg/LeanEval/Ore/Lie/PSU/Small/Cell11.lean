module

public import LeanEval.Ore.Lie.PSU.Small.Cell10

/-!
# Odd cell lemma: reindexing `Fin (m+1+m)` (S-P1, odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}

/-- `Fin (m+1+m) ≃ (Fin m ⊕ Fin 1) ⊕ Fin m` -/
@[expose] def eqvO (m : ℕ) : Fin (m + 1 + m) ≃ (Fin m ⊕ Fin 1) ⊕ Fin m :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

/-- reindexing of matrices -/
@[expose] def rrO (K : Type) [Field K] (m : ℕ) :
    Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K ≃ₐ[K]
      Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K :=
  Matrix.reindexAlgEquiv K K (eqvO m)

theorem rrO_adj (m : ℕ) (M : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) :
    rrO K m (adjN σ M) = adjM σ (rrO K m M) := (adjM_reindex (eqvO m) M).symm

theorem rrO_Jn (m : ℕ) :
    rrO K m (Jn (m + 1 + m)) = Jo σ (Qo K (Fin m)) (Xo (Jm K m)) := by
  rw [Jo]
  have hX : adjM σ (Xo (Jm K m)) = fromCols (Jm K m) 0 := by
    rw [Xo, adjM_fromRows, adjM_Jm, adjM_zero]
  rw [hX]
  ext ((i | i) | i) ((j | j) | j)
  all_goals
    have hi := Fin.isLt i
    have hj := Fin.isLt j
    simp [rrO, eqvO, Jo, Jn, Qo, Jm, Xo, Matrix.one_apply, Fin.ext_iff]
  all_goals first | omega | (split_ifs <;> first | rfl | omega)

end CFSG.LeanEval.Ore.SUn.Cell
