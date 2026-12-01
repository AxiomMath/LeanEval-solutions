module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelFlip

/-!
# SU₆ Siegel cell: the Levi stage (S4a)

If `A ∈ SU₆`, `A ≠ 1`, `blkB A = blkC A = 0`, then some `lowerG T`-conjugate has `blkC ≠ 0`
(and the same `blkA`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] (σ : K →+* K)

theorem blkC_lower_conj (T : Matrix (Fin 3) (Fin 3) K) (A : GL (Fin 6) K) :
    blkC ((lowerG T * A * (lowerG T)⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) =
      (J3 * T * blkA (A : Matrix (Fin 6) (Fin 6) K) + blkC (A : Matrix (Fin 6) (Fin 6) K)) +
      (J3 * T * blkB (A : Matrix (Fin 6) (Fin 6) K) + blkD (A : Matrix (Fin 6) (Fin 6) K)) * (J3 * T) := by
  rw [lowerG_inv]
  simp only [Units.val_mul, lowerG_coe, blkA_mul, blkB_mul, blkC_mul, blkD_mul, blkA_blocks6,
    blkB_blocks6, blkC_blocks6, blkD_blocks6]
  simp [Matrix.mul_assoc, Matrix.add_mul]

variable {σ}

/-- `a* T a = T` for all Hermitian `T` forces `a` scalar (with `μ σ μ = 1`). -/
theorem scalar_of_conj_herm (hσσ : ∀ x, σ (σ x) = x) {a : Matrix (Fin 3) (Fin 3) K}
    (h : ∀ T : Matrix (Fin 3) (Fin 3) K, HermM σ T → adjN σ a * T * a = T) :
    ∃ μ : K, a = μ • (1 : Matrix (Fin 3) (Fin 3) K) ∧ μ * σ μ = 1 := by
  have hσ0 : ∀ x : K, σ x = 0 → x = 0 := fun x hx => by
    simpa [hσσ] using congrArg σ hx
  -- the diagonal test matrices
  have hE : ∀ i : Fin 3, HermM σ (Matrix.of fun r c : Fin 3 => if r = i ∧ c = i then (1 : K) else 0) := by
    intro i
    unfold HermM
    ext r c
    rw [adjN_apply]
    by_cases h : r = i ∧ c = i
    · simp [h]
    · have h' : ¬ (c = i ∧ r = i) := fun h2 => h ⟨h2.2, h2.1⟩
      simp [h, h']
  have hEq : ∀ i r c : Fin 3, σ (a i r) * a i c = if r = i ∧ c = i then 1 else 0 := by
    intro i r c
    have := congrFun (congrFun (h _ (hE i)) r) c
    fin_cases i <;> simpa [Matrix.mul_apply, adjN_apply, Fin.sum_univ_three] using this
  have hdiag : ∀ i r : Fin 3, r ≠ i → a i r = 0 := by
    intro i r hr
    have := hEq i r r
    simp only [hr, false_and, if_false] at this
    have h0 : a i r * σ (a i r) = 0 := by rw [mul_comm]; exact this
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact h1
    · exact hσ0 _ h1
  have hnorm : ∀ i : Fin 3, σ (a i i) * a i i = 1 := fun i => by simpa using hEq i i i
  -- off-diagonal test matrices
  have hF : ∀ i j : Fin 3, i ≠ j → HermM σ (Matrix.of fun r c : Fin 3 =>
      if (r = i ∧ c = j) ∨ (r = j ∧ c = i) then (1 : K) else 0) := by
    intro i j hij
    unfold HermM
    ext r c
    rw [adjN_apply]
    by_cases h : (r = i ∧ c = j) ∨ (r = j ∧ c = i)
    · have h' : (c = i ∧ r = j) ∨ (c = j ∧ r = i) := by tauto
      simp [h, h']
    · have h' : ¬ ((c = i ∧ r = j) ∨ (c = j ∧ r = i)) := by tauto
      simp [h, h']
  have o01 : a 0 1 = 0 := hdiag 0 1 (by decide)
  have o02 : a 0 2 = 0 := hdiag 0 2 (by decide)
  have o10 : a 1 0 = 0 := hdiag 1 0 (by decide)
  have o12 : a 1 2 = 0 := hdiag 1 2 (by decide)
  have o20 : a 2 0 = 0 := hdiag 2 0 (by decide)
  have o21 : a 2 1 = 0 := hdiag 2 1 (by decide)
  have heq : ∀ i j : Fin 3, i ≠ j → a j j = a i i := by
    intro i j hij
    have := congrFun (congrFun (h _ (hF i j hij)) i) j
    have key : σ (a i i) * a j j = 1 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      all_goals
        simp [Matrix.mul_apply, adjN_apply, Fin.sum_univ_three, o01, o02, o10, o12, o20, o21] at this
        first | exact this | skip
    have hne : σ (a i i) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at key; exact zero_ne_one key
    exact mul_left_cancel₀ hne (key.trans (hnorm i).symm)
  refine ⟨a 0 0, ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = 0
      · subst h0; simp
      · have := heq 0 i (Ne.symm h0)
        simp [this]
    · simp [Matrix.one_apply, hij, hdiag i j (Ne.symm hij)]
  · rw [mul_comm]; exact hnorm 0

theorem mat_eq_of_add_eq_zero {n : ℕ} {X Y : Matrix (Fin n) (Fin n) K} (h : X + Y = 0) : X = Y :=
  eq_of_add_eq_zero_mat h

/-- **Levi stage.**  For `A = diag(a, d) ≠ 1` in `SU₆(16)` some `lowerG T`-conjugate has `blkC ≠ 0`. -/
theorem levi_stage (hσσ : ∀ x, σ (σ x) = x) (hσ4 : ∀ x, σ x = x ^ 4) {A : GL (Fin 6) K}
    (hA : A ∈ SUn σ 6) (hne : A ≠ 1) (hB : blkB (A : Matrix (Fin 6) (Fin 6) K) = 0)
    (hC : blkC (A : Matrix (Fin 6) (Fin 6) K) = 0) :
    ∃ T : Matrix (Fin 3) (Fin 3) K, HermM σ T ∧
      blkC ((lowerG T * A * (lowerG T)⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) ≠ 0 ∧
      blkA ((lowerG T * A * (lowerG T)⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) =
        blkA (A : Matrix (Fin 6) (Fin 6) K) := by
  by_contra hcon
  have hall : ∀ T : Matrix (Fin 3) (Fin 3) K, HermM σ T →
      blkC ((lowerG T * A * (lowerG T)⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) = 0 := by
    intro T hT
    by_contra hne0
    exact hcon ⟨T, hT, hne0, by rw [blkA_lower_conj, hB]; simp⟩
  obtain ⟨-, F2, -⟩ := un_blocks σ (A := (A : Matrix (Fin 6) (Fin 6) K)) hA.1
  rw [hB, hC] at F2
  simp only [adjN_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add] at F2
  set a := blkA (A : Matrix (Fin 6) (Fin 6) K) with ha
  set d := blkD (A : Matrix (Fin 6) (Fin 6) K) with hd
  have hconj : ∀ T : Matrix (Fin 3) (Fin 3) K, HermM σ T → adjN σ a * T * a = T := by
    intro T hT
    have h0 := hall T hT
    rw [blkC_lower_conj, hB, hC] at h0
    simp only [Matrix.mul_zero, add_zero, zero_add, ← ha, ← hd] at h0
    have h1 : J3 * T * a = d * (J3 * T) := mat_eq_of_add_eq_zero h0
    calc adjN σ a * T * a = adjN σ a * J3 * (J3 * T * a) := by
          simp only [Matrix.mul_assoc, J3_mul_J3_mul]
      _ = adjN σ a * J3 * (d * (J3 * T)) := by rw [h1]
      _ = (adjN σ a * J3 * d) * (J3 * T) := by simp only [Matrix.mul_assoc]
      _ = T := by rw [F2]; simp only [Matrix.mul_assoc, J3_mul_J3_mul]
  obtain ⟨μ, hμ, hμσ⟩ := scalar_of_conj_herm hσσ hconj
  -- d = μ • 1
  have hdμ : d = μ • (1 : Matrix (Fin 3) (Fin 3) K) := by
    have hadj : adjN σ a = σ μ • (1 : Matrix (Fin 3) (Fin 3) K) := by
      rw [hμ]; ext i j
      by_cases hij : i = j
      · subst hij; simp [adjN]
      · simp [adjN, Matrix.one_apply, hij, Ne.symm hij]
    rw [hadj] at F2
    have hσμ0 : σ μ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hμσ; exact zero_ne_one hμσ
    have h3 : σ μ • (J3 * d) = J3 := by
      have := F2
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul] at this
      exact this
    have hJd : J3 * d = (σ μ)⁻¹ • J3 := by
      calc J3 * d = (σ μ)⁻¹ • (σ μ • (J3 * d)) := by rw [smul_smul, inv_mul_cancel₀ hσμ0, one_smul]
        _ = (σ μ)⁻¹ • J3 := by rw [h3]
    calc d = J3 * (J3 * d) := (J3_mul_J3_mul d).symm
      _ = (σ μ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K) := by
          rw [hJd, Matrix.mul_smul, J3_mul_self]
      _ = μ • 1 := by
          congr 1
          exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hμσ)
  -- A = μ • 1, so μ = 1
  have hsm : ∀ (c : K) (A B C D : Matrix (Fin 3) (Fin 3) K),
      c • blocks6 A B C D = blocks6 (c • A) (c • B) (c • C) (c • D) := by
    intro c A B C D
    apply blocks6_ext
    · rw [blkA_blocks6]; ext i j
      show c * blocks6 A B C D (Fin.castAdd 3 i) (Fin.castAdd 3 j) = c * A i j
      rw [blocks6_apply_cc]
    · rw [blkB_blocks6]; ext i j
      show c * blocks6 A B C D (Fin.castAdd 3 i) (Fin.natAdd 3 j) = c * B i j
      rw [blocks6_apply_cn]
    · rw [blkC_blocks6]; ext i j
      show c * blocks6 A B C D (Fin.natAdd 3 i) (Fin.castAdd 3 j) = c * C i j
      rw [blocks6_apply_nc]
    · rw [blkD_blocks6]; ext i j
      show c * blocks6 A B C D (Fin.natAdd 3 i) (Fin.natAdd 3 j) = c * D i j
      rw [blocks6_apply_nn]
  have hAeq : (A : Matrix (Fin 6) (Fin 6) K) = μ • (1 : Matrix (Fin 6) (Fin 6) K) := by
    rw [← blocks6_one, hsm, ← blocks6_eta (A : Matrix (Fin 6) (Fin 6) K), hB, hC, ← ha, ← hd, hμ, hdμ]
    simp
  have hdet : μ ^ 6 = 1 := by
    have := hA.2
    rw [hAeq, Matrix.det_smul, Matrix.det_one] at this
    simpa using this
  have h5 : μ ^ 5 = 1 := by
    have := hμσ
    rw [hσ4] at this
    rw [← this]; ring
  have hμ1 : μ = 1 := by
    have : μ ^ 5 * μ = 1 := by rw [← pow_succ]; exact hdet
    rw [h5, one_mul] at this
    exact this
  apply hne
  apply Units.ext
  rw [hAeq, hμ1]; simp

end CFSG.LeanEval.Ore.SUn
