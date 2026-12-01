module

public import LeanEval.Ore.Lie.PSU.Small.Cell3
public import LeanEval.Ore.Lie.PSU.RankGauss.Defs

/-!
# Cell lemma, even rank (S-P1)

Statement for `SU_{m+m}(σ)` with the antidiagonal form `Jn`, `W = ⟨e_0..e_{m-1}⟩`,
`W' = ⟨e_m..e_{2m-1}⟩`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}

/-- reindexing `Fin (m+m) ≃ Fin m ⊕ Fin m` -/
@[expose] def eqv (m : ℕ) : Fin (m + m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm

/-- reindexing of matrices -/
@[expose] def rr (K : Type) [Field K] (m : ℕ) :
    Matrix (Fin (m + m)) (Fin (m + m)) K ≃ₐ[K] Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  Matrix.reindexAlgEquiv K K (eqv m)

/-- the `m × m` antidiagonal -/
@[expose] def Jm (K : Type) [Field K] (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => if i.val + j.val + 1 = m then 1 else 0

theorem adjM_Jm (m : ℕ) : adjM σ (Jm K m) = Jm K m := by
  ext i j; simp [adjM, Jm, add_comm i.val]

theorem Jm_mul_Jm (m : ℕ) : Jm K m * Jm K m = 1 := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · have h1 : i.val + (Fin.rev i).val + 1 = m := by simp [Fin.val_rev]; omega
    have h2 : (Fin.rev i).val + j.val + 1 = m ↔ i = j := by
      rw [Fin.ext_iff]; simp [Fin.val_rev]; omega
    simp only [Jm, Matrix.of_apply, h1, h2, if_true, one_mul, Matrix.one_apply]
  · intro k _ hk
    have : ¬ (i.val + k.val + 1 = m) := by
      intro h; apply hk; ext; simp [Fin.val_rev]; omega
    simp [Jm, this]
  · simp

theorem rr_Jn (m : ℕ) : rr K m (Jn (m + m)) = Jb K (Jm K m) := by
  ext (i | i) (j | j)
  · simp [rr, eqv, Jb, Jn]; intro h; omega
  · have := i.isLt; have := j.isLt
    simp [rr, eqv, Jb, Jn, Jm, add_comm i.val, add_assoc]
    congr 1; apply propext; omega
  · have := i.isLt; have := j.isLt
    simp [rr, eqv, Jb, Jn, Jm, add_comm i.val, add_assoc, add_left_comm m]
    congr 1; apply propext; omega
  · simp [rr, eqv, Jb, Jn]; intro h; omega

theorem rr_adj (m : ℕ) (M : Matrix (Fin (m + m)) (Fin (m + m)) K) :
    rr K m (adjN σ M) = adjM σ (rr K m M) := (adjM_reindex (eqv m) M).symm

end CFSG.LeanEval.Ore.SUn.Cell
