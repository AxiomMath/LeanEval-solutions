module

public import LeanEval.Ore.Lie.PSU.Small.Cell21

/-!
# Odd block LDU, step 1: the lower Heisenberg factor (odd `n`)

For `g = [[A, Bp],[C, D]]` unitary for `Jo Q X` (`P = ι ⊕ Fin 1`) with `D` invertible there are
`v, Z` with `C = D · (Z | -J v^†)` and `J Z + Z^† J + v^† v = 0`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rows_of_cols {n : Type} [Fintype n] [DecidableEq n] (N g : Matrix n n K) (hN : N * N = 1)
    (h : adjM σ g * N * g = N) : g * N * adjM σ g = N := by
  have h1 : (N * adjM σ g * N) * g = 1 := by
    calc (N * adjM σ g * N) * g = N * (adjM σ g * N * g) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, hN]
  have h2 : g * (N * adjM σ g * N) = 1 := mul_eq_one_comm.1 h1
  calc g * N * adjM σ g = g * N * adjM σ g * (N * N) := by rw [hN, Matrix.mul_one]
    _ = (g * (N * adjM σ g * N)) * N := by simp only [Matrix.mul_assoc]
    _ = N := by rw [h2, Matrix.one_mul]

theorem Jo_sq (J : Matrix ι ι K) (hJ : adjM σ J = J) (hJJ : J * J = 1) :
    Jo σ (Qo K ι) (Xo J) * Jo σ (Qo K ι) (Xo J) = 1 := by
  have hX : adjM σ (Xo J) = fromCols J 0 := by rw [Xo, adjM_fromRows, hJ, adjM_zero]
  have e1 : Qo K ι * Xo J = 0 := by
    ext (i | i) j <;> simp [Qo, Xo, Matrix.mul_apply, Fintype.sum_sum_type]
  have e2 : fromCols J (0 : Matrix ι (Fin 1) K) * Qo K ι = 0 := by
    ext i (j | j) <;> simp [Qo, Matrix.mul_apply, Fintype.sum_sum_type]
  have e3 : Qo K ι * Qo K ι = Qo K ι := by
    simp [Qo, fromBlocks_multiply]
  have e4 : Xo J * fromCols J (0 : Matrix ι (Fin 1) K) = fromBlocks 1 0 0 0 := by
    rw [Xo, fromRows_mul_fromCols', hJJ]; simp
  have e5 : fromCols J (0 : Matrix ι (Fin 1) K) * Xo J = 1 := by
    rw [Xo, fromCols_mul_fromRows', hJJ]; simp
  rw [Jo, hX]
  simp only [fromBlocks_multiply, e1, e2, e3, e4, e5, Matrix.mul_zero, add_zero, zero_add]
  rw [← fromBlocks_one, Qo, Matrix.zero_mul]
  have : (fromBlocks 0 0 0 1 + fromBlocks 1 0 0 0 : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) K) = 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [this]

theorem odd_row (hσ : ∀ x, σ (σ x) = x) (J : Matrix ι ι K) (hJ : adjM σ J = J) (hJJ : J * J = 1)
    (A : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) K) (Bp : Matrix (ι ⊕ Fin 1) ι K)
    (C : Matrix ι (ι ⊕ Fin 1) K) (D : Matrix ι ι K) (hD : IsUnit D)
    (hg : adjM σ (fromBlocks A Bp C D) * Jo σ (Qo K ι) (Xo J) * fromBlocks A Bp C D =
      Jo σ (Qo K ι) (Xo J)) :
    ∃ (v : Matrix (Fin 1) ι K) (Z : Matrix ι ι K),
      C = D * Yo Z (-(J * adjM σ v)) ∧ J * Z + adjM σ Z * J + adjM σ v * v = 0 := by
  have hrow := rows_of_cols _ _ (Jo_sq (σ := σ) J hJ hJJ) hg
  have h22 := congrArg Matrix.toBlocks₂₂ hrow
  simp only [Jo, adjM_fromBlocks, fromBlocks_multiply, toBlocks_fromBlocks₂₂, Matrix.mul_zero,
    add_zero] at h22
  have hDi := (Matrix.isUnit_iff_isUnit_det D).1 hD
  set Di := D⁻¹ with hDi_def
  have h1 : D * Di = 1 := Matrix.mul_nonsing_inv _ hDi
  have h2 : Di * D = 1 := Matrix.nonsing_inv_mul _ hDi
  set Y : Matrix ι (ι ⊕ Fin 1) K := Di * C with hY
  have hC : C = D * Y := by rw [hY, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  obtain ⟨Z, w, hYZ⟩ : ∃ Z w, Y = Yo Z w := ⟨_, _, (fromCols_toCols Y).symm⟩
  have hD' : IsUnit (adjM σ D) := by
    have : adjM σ D * adjM σ Di = 1 := by rw [← adjM_mul, h2, adjM_one]
    exact unitOf _ _ this (mul_eq_one_comm.1 this)
  have hDt : adjM σ Di * adjM σ D = 1 := by rw [← adjM_mul, h1, adjM_one]
  have hDt2 : adjM σ D * adjM σ Di = 1 := by rw [← adjM_mul, h2, adjM_one]
  have E : Y * Qo K ι * adjM σ Y + adjM σ (Xo J) * adjM σ Y + Y * Xo J = 0 := by
    have : D * (Y * Qo K ι * adjM σ Y + adjM σ (Xo J) * adjM σ Y + Y * Xo J) * adjM σ D = 0 := by
      rw [hC, adjM_mul] at h22
      rw [← h22]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have h3 := congrArg (fun M => Di * M * adjM σ Di) this
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h3
    calc _ = Di * (D * (Y * Qo K ι * adjM σ Y + adjM σ (Xo J) * adjM σ Y + Y * Xo J) * adjM σ D) *
          adjM σ Di := by
          simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
          simp only [Matrix.mul_assoc, hDt2, Matrix.mul_one]
      _ = 0 := by rw [this]; simp
  rw [hYZ] at E
  have YQ : Yo Z w * Qo K ι = fromCols 0 w := by
    ext i (j | j)
    · simp [Yo, Qo, Matrix.mul_apply, Fintype.sum_sum_type]
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      simp [Yo, Qo, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have YX : Yo Z w * Xo J = Z * J := by
    rw [Yo, Xo, fromCols_mul_fromRows']; simp
  have hYa : adjM σ (Yo Z w) = fromRows (adjM σ Z) (adjM σ w) := adjM_fromCols _ _
  have hXY : adjM σ (Xo J) * adjM σ (Yo Z w) = J * adjM σ Z := by
    rw [← adjM_mul, YX, adjM_mul, hJ]
  rw [hXY, YX, YQ, hYa, fromCols_mul_fromRows'] at E
  simp only [Matrix.zero_mul, zero_add] at E
  refine ⟨-(adjM σ w * J), Z, ?_, ?_⟩
  · have : adjM σ (-(adjM σ w * J)) = -(J * w) := by
      rw [adjM_neg, adjM_mul, adjM_adjM hσ, hJ]
    rw [hC, hYZ, this, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  · have hv : adjM σ (-(adjM σ w * J)) = -(J * w) := by
      rw [adjM_neg, adjM_mul, adjM_adjM hσ, hJ]
    have jj : ∀ Z : Matrix ι ι K, J * (J * Z) = Z := fun Z => by
      rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
    have key := congrArg (fun M => J * M * J) E
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc, jj, hJJ, Matrix.mul_one] at key
    rw [hv]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc, jj, hJJ, Matrix.mul_one]
    rw [← key]; abel

end CFSG.LeanEval.Ore.SUn.Cell
