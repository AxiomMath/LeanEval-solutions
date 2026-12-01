module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.F4Block
public import LeanEval.Ore.Lie.PSU.Small2.Cell.ImproveTwo

/-!
# Coordinate Hermitian core for odd `q = 2` (leaf II)

For `T` with `T + T† = y y†` and `T ≠ 0` there is a Hermitian `R` with `det (1 + T R) = 1` and
`T R` not scalar.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

theorem Rblk_col_zero {k j : Fin m} (RB : Matrix (Fin 2) (Fin 2) K) {i : Fin m} (hik : i ≠ k)
    (hij : i ≠ j) (c : Fin m) : Rblk k j RB c i = 0 := by
  simp [Rblk, Acol, Matrix.mul_apply, Fin.sum_univ_two, hik, hij]

theorem Acol_tA {k j : Fin m} (hkj : k ≠ j) : (Acol K k j)ᵀ * Acol K k j = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Acol, Matrix.mul_apply, Finset.sum_ite_eq, Matrix.one_apply, hkj, hkj.symm]

theorem herm_core_odd (hK : Nat.card K = 4) (hσq : ∀ x, σ x = x ^ 2) (hσ : ∀ x, σ (σ x) = x)
    (hm : 2 ≤ m) {T : Matrix (Fin m) (Fin m) K} {y : Fin m → K}
    (hTy : ∀ i j, T i j + σ (T j i) = y i * σ (y j)) (hT0 : T ≠ 0) :
    ∃ R : Matrix (Fin m) (Fin m) K, adjM σ R = R ∧ (1 + T * R).det = 1 ∧
      ∀ b : K, T * R ≠ b • 1 := by
  have h2 : (2 : K) = 0 := (field_two_facts hσq (by rw [hK]; norm_num) rfl).1
  obtain ⟨i, k, hik⟩ : ∃ i k, T i k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hT0 (by ext a b; exact hcon a b)
  obtain ⟨j, hjk⟩ := exists_ne_fin hm k
  obtain ⟨r1, r2, x, hr1, hr2, hdetR, hblk⟩ := block_exists hK hσq (T k k) (T k j) (T j k) (T j j)
    (y k) (y j) (hTy k k) (hTy j j) (hTy k j)
  set RB : Matrix (Fin 2) (Fin 2) K := !![r1, x; σ x, r2] with hRB
  have hRBh : adjM σ RB = RB := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [adjM, hRB, hr1, hr2, hσ]
  have hkj : k ≠ j := hjk.symm
  have hdet : (1 + T * Rblk k j RB).det = 1 := by
    rw [Matrix.det_one_add_mul_comm, det_Rblk]
    simp only [hRB, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.add_apply,
      Matrix.one_apply, Matrix.cons_val_fin_one, Matrix.head_fin_const]
    simp
    linear_combination hblk
  refine ⟨Rblk k j RB, Rblk_herm hσ k j hRBh, hdet, ?_⟩
  intro b hb
  have hb0 : b = 0 := by
    by_cases hex : ∃ i', i' ≠ k ∧ i' ≠ j
    · obtain ⟨i', hi'k, hi'j⟩ := hex
      have := congrFun (congrFun hb i') i'
      have h0 : (T * Rblk k j RB) i' i' = 0 := by
        simp only [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun c _ => by rw [Rblk_col_zero RB hi'k hi'j c, mul_zero]
      rw [h0] at this
      simpa [Matrix.one_apply] using this.symm
    · push Not at hex
      have hle : m ≤ 2 := by
        have hsub : (Finset.univ : Finset (Fin m)) ⊆ {k, j} := by
          intro i' _
          by_cases h : i' = k
          · simp [h]
          · simp [hex i' h]
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact this.trans Finset.card_le_two
      obtain rfl : m = 2 := le_antisymm hle hm
      rw [hb] at hdet
      have e : (1 + b • (1 : Matrix (Fin 2) (Fin 2) K)) = (1 + b) • 1 := by rw [add_smul, one_smul]
      rw [e, Matrix.det_smul, Matrix.det_one] at hdet
      simp only [Fintype.card_fin, mul_one] at hdet
      have : b * b = 0 := by linear_combination hdet - b * h2
      exact mul_self_eq_zero.1 this
  subst hb0
  rw [zero_smul] at hb
  have hRB' : RB * !![r2, x; σ x, r1] = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hRB, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdetR
    · linear_combination x * r1 * h2
    · linear_combination σ x * r2 * h2
    · linear_combination hdetR
  have hTA : T * Acol K k j = 0 := by
    have h1 : (T * Acol K k j) * RB = 0 := by
      calc (T * Acol K k j) * RB = (T * Acol K k j) * RB * ((Acol K k j)ᵀ * Acol K k j) := by
            rw [Acol_tA hkj, Matrix.mul_one]
        _ = (T * Rblk k j RB) * Acol K k j := by
            simp only [Rblk, Matrix.mul_assoc]
        _ = 0 := by rw [hb, Matrix.zero_mul]
    calc T * Acol K k j = (T * Acol K k j) * (RB * !![r2, x; σ x, r1]) := by rw [hRB', Matrix.mul_one]
      _ = ((T * Acol K k j) * RB) * !![r2, x; σ x, r1] := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.zero_mul]
  have := congrFun (congrFun hTA i) 0
  simp [Matrix.mul_apply, Acol] at this
  exact hik this

end CFSG.LeanEval.Ore.SUn.Cell
