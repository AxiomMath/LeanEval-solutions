module

public import LeanEval.Ore.Lie.GLNielsen.ETune8

/-!
# The matrix family `U(ζ, y)` and the identity `S * U(ζ,y) = Npert + e (rfix + ỹ)`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- `U` with column `m` (rows `1..m-1`) replaced by `ζ` and row `0` (columns `≥ m`) replaced by `y` -/
@[expose] def Ufam (U : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (m : ℕ) (ζ y : Fin (n + 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    if h : j.val = m ∧ 1 ≤ i.val ∧ i.val < m then ζ ⟨i.val - 1, by omega⟩
    else if i.val = 0 ∧ m ≤ j.val then y j else U i j

variable {U : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {m : ℕ} {ζ y : Fin (n + 1) → K}

theorem Ufam_agree (hm : 0 < m) {i j : Fin (n + 1)} (h : ¬ (i.val < m ∧ m ≤ j.val)) :
    Ufam U m ζ y i j = U i j := by
  unfold Ufam
  simp only [Matrix.of_apply]
  rw [dif_neg (by rintro ⟨h1, h2, h3⟩; exact h ⟨h3, by omega⟩),
    if_neg (by rintro ⟨h1, h2⟩; exact h ⟨by omega, h2⟩)]

theorem Ufam_lower (hU : ∀ i j : Fin (n + 1), j < i → U i j = 0) (hm : 0 < m) (i j : Fin (n + 1))
    (hji : j < i) : Ufam U m ζ y i j = 0 := by
  rw [Ufam_agree hm (by intro ⟨h1, h2⟩; have := Fin.lt_def.1 hji; omega)]
  exact hU i j hji

theorem Ufam_diag (hm : 0 < m) (i : Fin (n + 1)) : Ufam U m ζ y i i = U i i :=
  Ufam_agree hm (by intro ⟨h1, h2⟩; omega)

theorem Ufam_row0 (j : Fin (n + 1)) :
    Ufam U m ζ y ⟨0, by omega⟩ j = rfixf U m j + yt m y j := by
  unfold Ufam rfixf yt
  simp only [Matrix.of_apply]
  rw [dif_neg (by rintro ⟨h1, h2, h3⟩; omega)]
  by_cases hj : m ≤ j.val
  · simp [hj, show ¬ (j.val < m) by omega]
  · simp [hj, show j.val < m by omega]

theorem Nof_Ufam (hms : m < n + 1) :
    Nof (Ufam U m ζ y) = Npert U m ζ := by
  ext i j
  unfold Nof Npert N0f zt evm
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.vecMulVec_apply]
  by_cases hi : i.val < n
  · have hi' : i.val + 1 < n + 1 := by omega
    rw [dif_pos hi, dif_pos hi']
    by_cases hc : j.val = m ∧ i.val + 1 < m
    · rw [if_pos hc, zero_add, if_pos hc.2, if_pos hc.1, mul_one]
      unfold Ufam
      simp only [Matrix.of_apply]
      rw [dif_pos ⟨hc.1, by omega, hc.2⟩]
      rfl
    · rw [if_neg hc]
      have : (if i.val + 1 < m then ζ i else 0) * (if j.val = m then (1 : K) else 0) = 0 := by
        by_cases h1 : j.val = m
        · have : ¬ (i.val + 1 < m) := fun h => hc ⟨h1, h⟩
          simp [this]
        · simp [h1]
      rw [this, add_zero]
      unfold Ufam
      simp only [Matrix.of_apply]
      rw [dif_neg (by rintro ⟨h1, h2, h3⟩; exact hc ⟨h1, h3⟩),
        if_neg (by rintro ⟨h1, h2⟩; omega)]
  · rw [dif_neg hi, dif_neg (by omega)]
    have : ¬ (i.val + 1 < m) := by omega
    simp [this]

end CFSG.LeanEval.Ore.GLNielsen
