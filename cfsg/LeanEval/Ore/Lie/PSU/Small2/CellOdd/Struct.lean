module

public import LeanEval.Ore.Lie.PSU.Small.OddAssembly

/-!
# Structure of the Heisenberg radicals `radUO`, `radVO` (odd `n`, block form)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- upper radical element in block form -/
@[expose] def upB (u : Matrix (Fin m) (Fin 1) K) (X1 : Matrix (Fin m) (Fin m) K)
    (X2 : Matrix (Fin 1) (Fin m) K) :
    Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K :=
  fromBlocks (fromBlocks 1 u 0 1) (fromRows X1 X2) 0 1

theorem fromRows_add' {a b c : Type} (A A' : Matrix a c K) (B B' : Matrix b c K) :
    fromRows A B + fromRows A' B' = fromRows (A + A') (B + B') := by
  ext (i | i) j <;> simp

theorem fromCols_add' {a b c : Type} (A A' : Matrix c a K) (B B' : Matrix c b K) :
    fromCols A B + fromCols A' B' = fromCols (A + A') (B + B') := by
  ext i (j | j) <;> simp

theorem fromCols_fB' {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    (x : Matrix c a K) (y : Matrix c b K) (p : Matrix a a K) (q : Matrix a b K) (r : Matrix b a K)
    (s : Matrix b b K) :
    fromCols x y * fromBlocks p q r s = fromCols (x * p + y * r) (x * q + y * s) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fromCols_mul_fromRows'' {a b c d : Type} [Fintype a] [Fintype b]
    (A : Matrix c a K) (A' : Matrix c b K) (B : Matrix a d K) (B' : Matrix b d K) :
    fromCols A A' * fromRows B B' = A * B + A' * B' := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem upB_unitary_iff (hσ : ∀ x, σ (σ x) = x) (u : Matrix (Fin m) (Fin 1) K)
    (X1 : Matrix (Fin m) (Fin m) K) (X2 : Matrix (Fin 1) (Fin m) K) :
    adjM σ (upB u X1 X2) * Jo σ (Qo K (Fin m)) (Xo (Jm K m)) * upB u X1 X2 =
      Jo σ (Qo K (Fin m)) (Xo (Jm K m)) ↔
    X2 = -(adjM σ u * Jm K m) ∧
      Jm K m * X1 + adjM σ (Jm K m * X1) + (Jm K m * u) * adjM σ (Jm K m * u) = 0 := by
  have hXo : adjM σ (Xo (Jm K m)) = fromCols (Jm K m) 0 := by
    rw [Xo, adjM_fromRows, adjM_Jm, adjM_zero]
  have hU : adjM σ (fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) =
      fromBlocks 1 0 (adjM σ u) 1 := by
    simp [adjM_fromBlocks, adjM_one, adjM_zero]
  have hX : adjM σ (fromRows X1 X2) = fromCols (adjM σ X1) (adjM σ X2) := adjM_fromRows _ _
  have h11 : (fromBlocks 1 0 (adjM σ u) 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) * Qo K (Fin m) *
      fromBlocks 1 u 0 1 = Qo K (Fin m) := by
    simp [Qo, fromBlocks_multiply]
  have h12 : (fromBlocks 1 0 (adjM σ u) 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) * Qo K (Fin m) *
      fromRows X1 X2 + (fromBlocks 1 0 (adjM σ u) 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
        Xo (Jm K m) =
      fromRows (Jm K m) (X2 + adjM σ u * Jm K m) := by
    rw [Matrix.mul_assoc, Qo_mul, Xo, fB_fromRows', fB_fromRows', fromRows_add']
    simp [add_comm]
  have h21 : ((adjM σ X1).fromCols (adjM σ X2) * Qo K (Fin m) + (Jm K m).fromCols 0) *
      (fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) =
      fromCols (Jm K m) (Jm K m * u + adjM σ X2) := by
    have : (adjM σ X1).fromCols (adjM σ X2) * Qo K (Fin m) = fromCols 0 (adjM σ X2) := by
      ext i (j | j)
      · simp [Qo, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks]
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        simp [Qo, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks]
    rw [this, fromCols_add', fromCols_fB']
    simp [add_comm]
  have h22 : ((adjM σ X1).fromCols (adjM σ X2) * Qo K (Fin m) + (Jm K m).fromCols 0) *
      X1.fromRows X2 + (adjM σ X1).fromCols (adjM σ X2) * Xo (Jm K m) =
      Jm K m * X1 + adjM σ X2 * X2 + adjM σ X1 * Jm K m := by
    have : (adjM σ X1).fromCols (adjM σ X2) * Qo K (Fin m) = fromCols 0 (adjM σ X2) := by
      ext i (j | j)
      · simp [Qo, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks]
      · have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        simp [Qo, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks]
    rw [this, fromCols_add', fromCols_mul_fromRows'', Xo, fromCols_mul_fromRows'']
    simp [add_comm, add_assoc]
  simp only [upB, Jo, adjM_fromBlocks, hU, hX, hXo, adjM_one, adjM_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
    fromBlocks_inj, h11, h12, h21, h22]
  have hJu : adjM σ (Jm K m * u) = adjM σ u * Jm K m := by rw [adjM_mul, adjM_Jm]
  have hX2 : X2 = -(adjM σ u * Jm K m) → adjM σ X2 = -(Jm K m * u) := by
    intro h
    rw [h, adjM_neg, adjM_mul, adjM_Jm, adjM_adjM hσ]
  constructor
  · rintro ⟨-, h2, -, h4⟩
    have e1 : X2 + adjM σ u * Jm K m = 0 := (fromRows_inj h2).2
    have hx : X2 = -(adjM σ u * Jm K m) := eq_neg_of_add_eq_zero_left e1
    refine ⟨hx, ?_⟩
    rw [hX2 hx, hx] at h4
    rw [hJu, adjM_mul, adjM_Jm]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc] at h4 ⊢
    convert h4 using 1
    abel
  · rintro ⟨hx, h4⟩
    refine ⟨trivial, ?_, ?_, ?_⟩
    · rw [Xo, hx]; congr 1; abel
    · rw [hX2 hx]; ext i j; simp
    · rw [hX2 hx, hx]
      rw [hJu, adjM_mul, adjM_Jm] at h4
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc] at h4 ⊢
      convert h4 using 1
      abel
