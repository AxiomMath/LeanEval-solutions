module

public import LeanEval.Ore.Lie.GLNielsen.KrylovCyc3

/-!
# Regular strictly upper triangular matrices

`RegUp N`: `N` is strictly upper triangular with nonzero superdiagonal.  With `e = e_{n-1}` the vectors
`κ_t = N^t e` have support in `{0,…,n-1-t}` and a nonzero entry at position `n-1-t`; they are linearly
independent and `κ_n = 0`.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- strictly upper triangular with nonzero superdiagonal -/
@[expose] def RegUp (N : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j : Fin n, j ≤ i → N i j = 0) ∧ (∀ i j : Fin n, i.val + 1 = j.val → N i j ≠ 0)

/-- `v` is supported on indices `≤ j` -/
@[expose] def Supp (j : ℕ) (v : Fin n → K) : Prop := ∀ i : Fin n, j < i.val → v i = 0

variable {N : Matrix (Fin n) (Fin n) K}

theorem RegUp.supp_succ (hN : RegUp N) {j : ℕ} {v : Fin n → K} (hv : Supp (j + 1) v) :
    Supp j (N *ᵥ v) := by
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l ≤ i
  · rw [hN.1 i l hl, zero_mul]
  · rw [hv l (by have : i.val < l.val := not_le.1 hl; omega), mul_zero]

theorem RegUp.mulVec_eq_zero (hN : RegUp N) {v : Fin n → K} (hv : Supp 0 v) : N *ᵥ v = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l.val = 0
  · rw [hN.1 i l (by simp [Fin.le_def, hl]), zero_mul]
  · rw [hv l (by omega), mul_zero]

theorem RegUp.lead (hN : RegUp N) {j : ℕ} (hj : j + 1 < n) {v : Fin n → K} (hv : Supp (j + 1) v) :
    (N *ᵥ v) ⟨j, by omega⟩ = N ⟨j, by omega⟩ ⟨j + 1, hj⟩ * v ⟨j + 1, hj⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (⟨j + 1, hj⟩ : Fin n)]
  · intro l _ hl
    by_cases hlj : l.val ≤ j
    · rw [hN.1 _ l (by simp [Fin.le_def, hlj]), zero_mul]
    · have : j + 1 < l.val := by
        have := Fin.val_ne_of_ne hl
        simp at this; omega
      rw [hv l this, mul_zero]
  · simp

end CFSG.LeanEval.Ore.GLNielsen
