module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Help

/-!
# A vector `p` with `p†Tp ≠ 0` or `p†r ≠ 0`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- column matrix of a vector -/
@[expose] def pvec (f : Fin m → K) : Matrix (Fin m) (Fin 1) K := Matrix.of fun k _ => f k

theorem quad_pvec (T : Matrix (Fin m) (Fin m) K) (f : Fin m → K) :
    (adjM σ (pvec f) * T * pvec f) 0 0 = ∑ k, ∑ l, σ (f k) * (T k l * f l) := by
  simp [Matrix.mul_apply, pvec, adjM, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem lin_pvec (r : Matrix (Fin m) (Fin 1) K) (f : Fin m → K) :
    (adjM σ (pvec f) * r) 0 0 = ∑ k, σ (f k) * r k 0 := by
  simp [Matrix.mul_apply, pvec, adjM]

theorem exists_p (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x) (T : Matrix (Fin m) (Fin m) K)
    (r : Matrix (Fin m) (Fin 1) K) (hT : T + adjM σ T = -(r * adjM σ r)) (h : T ≠ 0 ∨ r ≠ 0) :
    ∃ p : Matrix (Fin m) (Fin 1) K, (adjM σ p * T * p) 0 0 ≠ 0 ∨ (adjM σ p * r) 0 0 ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hr : r = 0 := by
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    have := (hcon (pvec (Pi.single i 1))).2
    rw [lin_pvec] at this
    simpa [Pi.single_apply] using this
  subst hr
  have hskew : ∀ i j, T j i = -σ (T i j) := by
    intro i j
    have := congrFun (congrFun hT j) i
    simp [adjM] at this
    linear_combination this
  have hT0 : T = 0 := by
    have hdiag : ∀ i, T i i = 0 := by
      intro i
      have := (hcon (pvec (Pi.single i 1))).1
      rw [quad_pvec] at this
      simpa [Pi.single_apply] using this
    ext i j
    by_cases hij : i = j
    · subst hij; simpa using hdiag i
    · by_contra hne0
      obtain ⟨x, hx⟩ := hne
      have hlam : ∀ lam : K, lam * T i j + σ lam * T j i = 0 := by
        intro lam
        have := (hcon (pvec (Pi.single i 1 + lam • Pi.single j 1))).1
        rw [quad_pvec] at this
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, map_add, map_mul,
          mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
          one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_one, map_zero] at this
        simp only [apply_ite σ, map_one, map_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true] at this
        rw [hdiag i, hdiag j] at this
        linear_combination this
      apply hne0
      by_contra hT0
      apply hx
      have h1 := hlam (x / T i j)
      rw [hskew i j] at h1
      have h2 : σ (x / T i j) * σ (T i j) = σ x := by
        rw [← map_mul, div_mul_cancel₀ _ hT0]
      have h3 : x / T i j * T i j = x := div_mul_cancel₀ _ hT0
      linear_combination -h2 + h3 - h1
  rcases h with h | h
  · exact h hT0
  · exact h rfl

end CFSG.LeanEval.Ore.SUn.Cell
