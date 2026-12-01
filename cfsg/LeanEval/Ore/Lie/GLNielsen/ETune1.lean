module

public import LeanEval.Ore.Lie.GLNielsen.EShape

/-!
# Tuning the free block: definitions and regularity

For `U` upper triangular and a split point `m`, the free parameters are `ζ` (the column `m` of the block, rows
`1,…,m-1`) and `y` (the row `0` of the block).  `Epar U m ζ y` is `S * U(ζ,y)` written as
`(N0 + ζ̃ e_m^T) + e_{n} (r_fix + ỹ)^T`.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {s : ℕ} [NeZero s]

/-- the indicator row vector of index `m` -/
@[expose] def evm (K : Type*) [Field K] (s m : ℕ) : Fin s → K := fun j => if j.val = m then 1 else 0

/-- `U` shifted up, with the `ζ`-positions (column `m`, rows `1..m-1` of `U`) zeroed -/
@[expose] def N0f (U : Matrix (Fin s) (Fin s) K) (m : ℕ) : Matrix (Fin s) (Fin s) K :=
  Matrix.of fun i j => if h : i.val + 1 < s then
    (if j.val = m ∧ i.val + 1 < m then 0 else U ⟨i.val + 1, h⟩ j) else 0

/-- the fixed part of the first row of `U` (columns `< m`) -/
@[expose] def rfixf (U : Matrix (Fin s) (Fin s) K) (m : ℕ) : Fin s → K :=
  fun j => if j.val < m then U ⟨0, NeZero.pos s⟩ j else 0

/-- `ζ` as a vector supported on `{0,…,m-2}` -/
@[expose] def zt (m : ℕ) (ζ : Fin s → K) : Fin s → K := fun i => if i.val + 1 < m then ζ i else 0

/-- `y` as a vector supported on `{m,…}` -/
@[expose] def yt (m : ℕ) (y : Fin s → K) : Fin s → K := fun j => if m ≤ j.val then y j else 0

/-- the perturbed nilpotent -/
@[expose] def Npert (U : Matrix (Fin s) (Fin s) K) (m : ℕ) (ζ : Fin s → K) : Matrix (Fin s) (Fin s) K :=
  N0f U m + vecMulVec (zt m ζ) (evm K s m)

variable {U : Matrix (Fin s) (Fin s) K} {m : ℕ}

theorem regUp_N0f (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0) :
    RegUp (N0f U m) := by
  refine ⟨fun i j hji => ?_, fun i j hij => ?_⟩
  · unfold N0f
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · rfl
    · exact hU _ _ (by simp only [Fin.lt_def]; have := Fin.le_def.1 hji; omega)
    · rfl
  · unfold N0f
    have hi : i.val + 1 < s := by have := j.2; omega
    simp only [Matrix.of_apply, dif_pos hi]
    have hj : j = ⟨i.val + 1, hi⟩ := Fin.ext (by simp only; omega)
    rw [if_neg (by rintro ⟨h1, h2⟩; omega)]
    subst hj
    exact hd _

theorem regUp_Npert (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0) (ζ : Fin s → K) :
    RegUp (Npert U m ζ) := by
  have h0 := regUp_N0f (m := m) hU hd
  have key : ∀ i j : Fin s, i.val + 1 = j.val ∨ j ≤ i →
      vecMulVec (zt m ζ) (evm K s m) i j = 0 := by
    intro i j hij
    simp only [Matrix.vecMulVec_apply, zt, evm]
    split_ifs with h1 h2
    · exfalso; rcases hij with h | h
      · omega
      · have := Fin.le_def.1 h; omega
    · simp
    · simp
    · simp
  refine ⟨fun i j hji => ?_, fun i j hij => ?_⟩
  · unfold Npert; rw [Matrix.add_apply, h0.1 i j hji, key i j (Or.inr hji), add_zero]
  · unfold Npert; rw [Matrix.add_apply, key i j (Or.inl hij), add_zero]; exact h0.2 i j hij

end CFSG.LeanEval.Ore.GLNielsen
