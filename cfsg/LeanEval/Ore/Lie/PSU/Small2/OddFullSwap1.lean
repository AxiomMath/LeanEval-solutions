module

public import LeanEval.Ore.Lie.PSU.Small2.FullSwap3
public import LeanEval.Ore.Lie.PSU.Small.Odd3

/-!
# Full swap (odd `n`), part 1: the odd block swap `Wo`

`Wo = Jo (Qo) (Xo 1)` swaps the first and third blocks of `(Fin m ⊕ Fin 1) ⊕ Fin m` and fixes the middle
coordinate; it is unitary for the odd form and conjugates `levEltO l 1` to `levEltO (J (l⁻¹)† J) 1`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- abstract block identity: `W F W = F` for `W = [[Q, E],[Eᵗ, 0]]`, `F = [[Q, E J],[J Eᵗ, 0]]` -/
theorem wob_form {P ι : Type} [Fintype P] [Fintype ι] [DecidableEq P] [DecidableEq ι]
    (Q : Matrix P P K) (E : Matrix P ι K) (Et : Matrix ι P K) (J : Matrix ι ι K)
    (h1 : Q * E = 0) (h2 : Et * Q = 0) (h3 : Et * E = 1) (h4 : Q * Q = Q) :
    (fromBlocks Q E Et 0 : Matrix (P ⊕ ι) (P ⊕ ι) K) * fromBlocks Q (E * J) (J * Et) 0 *
      fromBlocks Q E Et 0 = fromBlocks Q (E * J) (J * Et) 0 := by
  have a1 : Q * (E * J) = 0 := by rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have a2 : Et * (E * J) = J := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  have a3 : (Q + E * (J * Et)) * Q = Q := by
    have : E * (J * Et) * Q = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_zero, Matrix.mul_zero]
    rw [Matrix.add_mul, h4, this, add_zero]
  have a4 : (Q + E * (J * Et)) * E = E * J := by
    rw [Matrix.add_mul, h1, zero_add, Matrix.mul_assoc E (J * Et), Matrix.mul_assoc J Et E, h3,
      Matrix.mul_one]
  simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, h4, a1, h2, a2]
  simp only [fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, a3, a4]

/-- the odd block swap, in `rrO`-coordinates -/
@[expose] def Wob (K : Type) [Field K] (m : ℕ) :
    Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K :=
  fromBlocks (Qo K (Fin m)) (Xo (1 : Matrix (Fin m) (Fin m) K)) (fromCols 1 0) 0

theorem Wob_eq_Jo (σ : K →+* K) :
    Wob K m = Jo σ (Qo K (Fin m)) (Xo (1 : Matrix (Fin m) (Fin m) K)) := by
  rw [Wob, Jo, Xo, adjM_fromRows, adjM_one, adjM_zero]

theorem Wob_sq : Wob K m * Wob K m = 1 := by
  have h := Jo_sq (σ := RingHom.id K) (ι := Fin m) (1 : Matrix (Fin m) (Fin m) K)
    (by simp [adjM_one]) (by simp)
  rwa [← Wob_eq_Jo (RingHom.id K)] at h

theorem adjM_Wob (hσ : ∀ x, σ (σ x) = x) : adjM σ (Wob K m) = Wob K m := by
  have h : adjM σ (Wob K m) = adjM σ (Jo σ (Qo K (Fin m)) (Xo (1 : Matrix (Fin m) (Fin m) K))) := by
    rw [Wob_eq_Jo σ]
  rw [h, Jo, adjM_fromBlocks, adjM_adjM hσ, adjM_zero, Wob_eq_Jo σ, Jo]
  have : adjM σ (Qo K (Fin m)) = Qo K (Fin m) := by
    simp [Qo, adjM_fromBlocks, adjM_zero, adjM_one]
  rw [this]

theorem Wob_Q_E : Qo K (Fin m) * Xo (1 : Matrix (Fin m) (Fin m) K) = 0 := by
  ext (i | i) j <;> simp [Qo, Xo, Matrix.mul_apply, Fintype.sum_sum_type]

theorem Wob_Et_Q : (fromCols 1 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) * Qo K (Fin m) = 0 := by
  ext i (j | j) <;> simp [Qo, Matrix.mul_apply, Fintype.sum_sum_type]

theorem Wob_Et_E : (fromCols 1 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) * Xo (1 : Matrix (Fin m) (Fin m) K)
    = 1 := by
  rw [Xo, fromCols_mul_fromRows']; simp

theorem Wob_Q_Q : Qo K (Fin m) * Qo K (Fin m) = Qo K (Fin m) := by
  simp [Qo, fromBlocks_multiply]

theorem Wob_conj_Jo (hσ : ∀ x, σ (σ x) = x) :
    Wob K m * Jo σ (Qo K (Fin m)) (Xo (Jm K m)) * Wob K m = Jo σ (Qo K (Fin m)) (Xo (Jm K m)) := by
  have hX : Xo (Jm K m) = Xo (1 : Matrix (Fin m) (Fin m) K) * Jm K m := by
    rw [Xo_mul, Matrix.one_mul]; rfl
  have hXa : adjM σ (Xo (Jm K m)) =
      Jm K m * (fromCols 1 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) := by
    rw [Xo, adjM_fromRows, adjM_Jm, adjM_zero]
    rw [mul_fromCols']; simp
  rw [Jo, hXa, hX]
  have := wob_form (Qo K (Fin m)) (Xo (1 : Matrix (Fin m) (Fin m) K)) (fromCols 1 0) (Jm K m)
    Wob_Q_E Wob_Et_Q Wob_Et_E Wob_Q_Q
  exact this

end CFSG.LeanEval.Ore.SUn.Cell
