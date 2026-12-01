module

public import LeanEval.Ore.Lie.PSL.CyclicFactor

/-!
# `q = 3`, `P = -I_{n-1} ⊕ 1`: the sparse companion matrix of `X^N + X^{N-1} - 1`, `N = 2m+3`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {K : Type} [Field K]

/-- companion matrix of `X^N + X^{N-1} - 1`: `e_j ↦ e_{j+1}`, `e_{N-1} ↦ e_0 - e_{N-1}` -/
@[expose] def cN (K : Type) [Field K] (m : ℕ) : Matrix (Fin (2*m+3)) (Fin (2*m+3)) K :=
  Matrix.of fun i j => if (j : ℕ) = 2*m+2 then (if (i : ℕ) = 0 then 1 else if (i : ℕ) = 2*m+2 then -1 else 0)
    else if (i : ℕ) = j + 1 then 1 else 0

theorem sg {N : ℕ} (a : ℕ) (h : a < N) (i : Fin N) :
    (Pi.single (⟨a, h⟩ : Fin N) (1 : K) : Fin N → K) i = if (i : ℕ) = a then 1 else 0 := by
  by_cases hi : (i : ℕ) = a
  · have : i = ⟨a, h⟩ := Fin.ext hi
    subst this; simp
  · rw [Pi.single_apply, if_neg (by intro e; apply hi; rw [e]), if_neg hi]

theorem cN_mulVec_single (m : ℕ) (j : Fin (2*m+3)) (hj : (j : ℕ) < 2*m+2) :
    cN K m *ᵥ Pi.single j 1 = Pi.single (⟨j + 1, by omega⟩ : Fin (2*m+3)) 1 := by
  ext i
  rw [Matrix.mulVec_single_one]
  show cN K m i j = _
  rw [sg]
  have : (j : ℕ) ≠ 2*m+2 := by omega
  simp only [cN, Matrix.of_apply, this, if_false]

theorem cN_mulVec_last (m : ℕ) :
    cN K m *ᵥ Pi.single (⟨2*m+2, by omega⟩ : Fin (2*m+3)) 1 =
      Pi.single (⟨0, by omega⟩ : Fin (2*m+3)) 1 - Pi.single (⟨2*m+2, by omega⟩ : Fin (2*m+3)) 1 := by
  ext i
  rw [Matrix.mulVec_single_one]
  show cN K m i ⟨2*m+2, by omega⟩ = _
  rw [Pi.sub_apply, sg, sg]
  simp only [cN, Matrix.of_apply, if_true]
  by_cases h0 : (i : ℕ) = 0
  · have : (i : ℕ) ≠ 2*m+2 := by omega
    simp [h0, this]
  · by_cases h1 : (i : ℕ) = 2*m+2
    · simp [h1]
    · simp [h0, h1]

theorem cN_pow_single (m : ℕ) : ∀ k : ℕ, (hk : k ≤ 2*m+2) →
    (cN K m ^ k) *ᵥ Pi.single (⟨0, by omega⟩ : Fin (2*m+3)) 1 = Pi.single (⟨k, by omega⟩ : Fin (2*m+3)) 1 := by
  intro k
  induction k with
  | zero => intro _; rw [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    intro hk
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
    exact cN_mulVec_single m ⟨k, by omega⟩ (by simp; omega)

theorem cN_pow_top (m : ℕ) :
    (cN K m ^ (2*m+3)) *ᵥ Pi.single (⟨0, by omega⟩ : Fin (2*m+3)) 1 =
      Pi.single (⟨0, by omega⟩ : Fin (2*m+3)) 1 - Pi.single (⟨2*m+2, by omega⟩ : Fin (2*m+3)) 1 := by
  rw [pow_succ', ← Matrix.mulVec_mulVec, cN_pow_single m (2*m+2) le_rfl]
  exact cN_mulVec_last m

theorem cN_charpoly (m : ℕ) :
    (cN K m).charpoly = X ^ (2*m+3) + X ^ (2*m+2) - 1 := by
  have hrel := charpoly_relation (cN K m) (Pi.single (⟨0, by omega⟩ : Fin (2*m+3)) 1)
  rw [cN_pow_top] at hrel
  have hc : ∀ k : Fin (2*m+3), -((cN K m).charpoly.coeff k) =
      (if (k : ℕ) = 0 then 1 else 0) - (if (k : ℕ) = 2*m+2 then 1 else 0) := by
    intro k
    have h := congrFun hrel k
    rw [Pi.sub_apply, sg, sg] at h
    rw [h, Finset.sum_apply, Finset.sum_eq_single k]
    · rw [Pi.smul_apply, cN_pow_single m k (by omega)]
      simp [sg]
    · intro j _ hjk
      rw [Pi.smul_apply, cN_pow_single m j (by omega), sg]
      have : (k : ℕ) ≠ j := fun e => hjk (Fin.ext e).symm
      simp [this]
    · simp
  have hmon := (cN K m).charpoly_monic
  have hdeg : (cN K m).charpoly.natDegree = 2*m+3 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hf : ∀ k : ℕ, ((X : K[X]) ^ (2*m+3) + X ^ (2*m+2) - 1).coeff k =
      ((if k = 2*m+3 then 1 else 0) + (if k = 2*m+2 then 1 else 0)) - (if k = 0 then 1 else 0) := by
    intro k
    rw [coeff_sub, coeff_add, coeff_X_pow, coeff_X_pow, coeff_one]
  ext k
  rw [hf]
  rcases lt_trichotomy k (2*m+3) with hk | hk | hk
  · have := hc ⟨k, hk⟩
    simp only at this
    have e3 : k ≠ 2*m+3 := by omega
    simp only [e3, if_false, zero_add]
    by_cases h0 : k = 0
    · subst h0
      have h1 : (0 : ℕ) ≠ 2*m+2 := by omega
      simp [h1] at this ⊢
      linear_combination -this
    · by_cases h1 : k = 2*m+2
      · subst h1
        simp [h0] at this ⊢
        exact this
      · simp [h0, h1] at this ⊢
        exact this
  · subst hk
    have := hmon.coeff_natDegree
    rw [hdeg] at this
    simp [this]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    have e1 : k ≠ 2*m+3 := by omega
    have e2 : k ≠ 2*m+2 := by omega
    have e3 : k ≠ 0 := by omega
    simp only [e1, e2, e3, if_false]
    simp

end CFSG.LeanEval.Ore
