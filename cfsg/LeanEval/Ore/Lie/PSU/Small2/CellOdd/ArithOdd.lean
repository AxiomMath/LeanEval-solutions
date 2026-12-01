module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.MoveOdd

/-!
# Choosing the rank-one move (odd `n`, leaf (II), `q ≥ 3`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- an explicit nonzero column orthogonal to `Y2` -/
theorem exists_perp (hσ : ∀ x, σ (σ x) = x) (hm : 2 ≤ m) {Y2 : Matrix (Fin m) (Fin 1) K}
    (hY2 : Y2 ≠ 0) : ∃ p : Matrix (Fin m) (Fin 1) K, p ≠ 0 ∧ sp σ p Y2 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, Y2 j 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hY2 (by ext r c; have : c = 0 := Subsingleton.elim _ _; subst this; exact hc r)
  obtain ⟨k, hk⟩ : ∃ k : Fin m, k ≠ j := by
    by_cases h0 : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff, h0] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 (by simpa [Fin.ext_iff] using h.symm)⟩
  let p : Matrix (Fin m) (Fin 1) K :=
    Matrix.of fun i _ => if i = j then σ (Y2 k 0) else if i = k then -σ (Y2 j 0) else 0
  refine ⟨p, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h k) 0
    simp [p, hk] at this
    exact hj this
  · unfold sp
    simp only [Matrix.mul_apply, adjM, Matrix.transpose_apply, Matrix.map_apply]
    rw [Finset.sum_eq_add j k hk.symm]
    · simp [p, hk, hσ]
      ring
    · intro i _ hi
      simp [p, hi.1, hi.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

/-- constants -/
@[expose] def OddConsts (σ : K →+* K) : Prop :=
  ∃ c0 t1 t2 tr1 : K, c0 ≠ 0 ∧ σ c0 = -c0 ∧ t1 ≠ 0 ∧ t2 ≠ 0 ∧ t1 ≠ t2 ∧ σ t1 = t1 ∧ σ t2 = t2 ∧
    tr1 + σ tr1 = 1

theorem exists_move (hσ : ∀ x, σ (σ x) = x) (hm : 2 ≤ m) (hC : OddConsts σ)
    (Y1 : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K)
    (hrel : Jm K m * Y1 + adjM σ Y1 * Jm K m + Jm K m * Y2 * adjM σ Y2 * Jm K m = 0)
    (hY : Y1 ≠ 0 ∨ Y2 ≠ 0) :
    ∃ (p : Matrix (Fin m) (Fin 1) K) (lam c1 : K), c1 + σ c1 = lam * σ lam ∧
      eOf σ Y1 Y2 p lam c1 * adjM σ p ≠ 0 ∧ 1 + sp σ p (eOf σ Y1 Y2 p lam c1) ≠ 0 ∧
      σ (1 + sp σ p (eOf σ Y1 Y2 p lam c1)) = 1 + sp σ p (eOf σ Y1 Y2 p lam c1) := by
  obtain ⟨c0, t1, t2, tr1, hc0, hc0s, ht1, ht2, h12, hf1, hf2, htr⟩ := hC
  have hT := T_rel Y1 Y2 hrel
  by_cases hA : ∃ p : Matrix (Fin m) (Fin 1) K, sp σ p Y2 = 0 ∧ Y1 * Jm K m * p ≠ 0
  · obtain ⟨p, hp0, hTp⟩ := hA
    have hpne : p ≠ 0 := by
      rintro rfl
      exact hTp (Matrix.mul_zero _)
    set κ := sp σ p (Y1 * Jm K m * p) with hκ
    have hκs : σ κ = -κ := by
      have := kappa_rel hσ (Y1 * Jm K m) Y2 hT p
      rw [hp0] at this
      simp at this
      linear_combination this
    obtain ⟨c1, hc1ne, hc1s, hc1κ⟩ : ∃ c1 : K, c1 ≠ 0 ∧ σ c1 = -c1 ∧ 1 - c1 * κ ≠ 0 := by
      by_cases h : 1 - t1 * c0 * κ = 0
      · refine ⟨t2 * c0, mul_ne_zero ht2 hc0, by rw [map_mul, hf2, hc0s]; ring, ?_⟩
        intro h2
        have h3 : (t2 - t1) * (c0 * κ) = 0 := by linear_combination h - h2
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact h12 (sub_eq_zero.1 h4).symm
        · rw [mul_assoc, h4, mul_zero] at h; simp at h
      · exact ⟨t1 * c0, mul_ne_zero ht1 hc0, by rw [map_mul, hf1, hc0s]; ring, h⟩
    have he : eOf σ Y1 Y2 p 0 c1 = -(c1 • (Y1 * Jm K m * p)) := by
      simp [eOf]
    refine ⟨p, 0, c1, by rw [hc1s]; simp, ?_, ?_, ?_⟩
    · rw [he]
      exact col_mul_adj_ne_zero (neg_ne_zero.2 (smul_ne_zero hc1ne hTp)) hpne
    · rw [he, sp_neg_right, sp_smul_right, ← hκ]
      intro h; apply hc1κ; linear_combination h
    · rw [he, sp_neg_right, sp_smul_right, ← hκ, map_add, map_neg, map_mul, map_one, hc1s, hκs]
      ring
  · push Not at hA
    have hY2 : Y2 ≠ 0 := by
      rintro rfl
      rcases hY with h | h
      · apply h
        have hT0 : ∀ p : Matrix (Fin m) (Fin 1) K, Y1 * Jm K m * p = 0 :=
          fun p => hA p (by simp [sp])
        have : Y1 * Jm K m = 0 := by
          ext i j
          have := congrFun (congrFun (hT0 (Matrix.of fun r _ => if r = j then 1 else 0)) i) 0
          simpa [Matrix.mul_apply] using this
        calc Y1 = Y1 * Jm K m * Jm K m := by rw [Matrix.mul_assoc, Jm_mul_Jm, Matrix.mul_one]
          _ = 0 := by rw [this, Matrix.zero_mul]
      · exact h rfl
    obtain ⟨p, hpne, hp0⟩ := exists_perp hσ hm hY2
    have hTp := hA p hp0
    have he : eOf σ Y1 Y2 p 1 tr1 = Y2 := by
      simp [eOf, hTp]
    refine ⟨p, 1, tr1, by rw [htr]; simp, ?_, ?_, ?_⟩
    · rw [he]; exact col_mul_adj_ne_zero hY2 hpne
    · rw [he, hp0]; simp
    · rw [he, hp0]; simp

end CFSG.LeanEval.Ore.SUn.Cell
