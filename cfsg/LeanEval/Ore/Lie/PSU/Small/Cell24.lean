module

public import LeanEval.Ore.Lie.PSU.Small.Cell23

/-!
# Odd `n`: `levEltO` is unitary; determinant
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem fB_fromRows {a b c : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Fintype c] (p : Matrix a a K) (q : Matrix b b K) (x : Matrix a c K) (y : Matrix b c K) :
    fromBlocks p 0 0 q * fromRows x y = fromRows (p * x) (q * y) := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem fromRows_mul' {a b c d : Type} [Fintype c] (x : Matrix a c K) (y : Matrix b c K)
    (t : Matrix c d K) : fromRows x y * t = fromRows (x * t) (y * t) := by
  ext (i | i) j <;> simp [Matrix.mul_apply]

theorem fromCols_fB {a b c : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Fintype c] (x : Matrix c a K) (y : Matrix c b K) (p : Matrix a a K) (q : Matrix b b K) :
    fromCols x y * fromBlocks p 0 0 q = fromCols (x * p) (y * q) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem mul_fromCols' {a b c d : Type} [Fintype c] (t : Matrix d c K) (x : Matrix c a K)
    (y : Matrix c b K) : t * fromCols x y = fromCols (t * x) (t * y) := by
  ext i (j | j) <;> simp [Matrix.mul_apply]

theorem adj_sc (d : K) : adjM σ (sc d) = sc (σ d) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj; simp [adjM, sc]

theorem adj_lam (l : Matrix (Fin m) (Fin m) K) (d : K) :
    adjM σ (lamBlk m l d) = lamBlk m (adjM σ l) (σ d) := by
  simp [lamBlk, adjM_fromBlocks, adjM_zero, adj_sc]

theorem memO_Un_iff (g : GL (Fin (m + 1 + m)) K) :
    g ∈ Un σ (m + 1 + m) ↔ adjM σ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) *
      Jo σ (Qo K (Fin m)) (Xo (Jm K m)) *
      rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      Jo σ (Qo K (Fin m)) (Xo (Jm K m)) := by
  show adjN σ _ * Jn (m + 1 + m) * _ = Jn (m + 1 + m) ↔ _
  rw [← (rrO K m).injective.eq_iff, map_mul, map_mul, rrO_adj, rrO_Jn]

theorem levEltO_mem_Un (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K) (d : Kˣ)
    (hd : (d : K) * σ d = 1) : levEltO σ m l d ∈ Un σ (m + 1 + m) := by
  rw [memO_Un_iff, rrO_levEltO]
  have hX : adjM σ (Xo (Jm K m)) = fromCols (Jm K m) 0 := by
    rw [Xo, adjM_fromRows, adjM_Jm, adjM_zero]
  simp only [levBlkO, Jo, hX, adjM_fromBlocks, adjM_zero, adj_lam, adjM_mul, adjM_Jm,
    adjM_adjM hσ, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    fromBlocks_inj]
  have j := Jm_mul_Jm (K := K) m
  have c1 : ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (l : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have c2 : adjM σ (l : Matrix (Fin m) (Fin m) K) *
      adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← adjM_mul, c1, adjM_one]
  have jj : ∀ Z : Matrix (Fin m) (Fin m) K, Jm K m * (Jm K m * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, j, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp only [lamBlk, Qo, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add, sc_mul, fromBlocks_inj]
    refine ⟨trivial, trivial, trivial, ?_⟩
    rw [mul_comm, hd]; exact sc_one
  · rw [Xo, lamBlk, fB_fromRows, fromRows_mul']
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    congr 1
    calc _ = adjM σ (l : Matrix (Fin m) (Fin m) K) * (Jm K m * (Jm K m *
          adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) * Jm K m) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          simp only [Matrix.mul_assoc, jj]
          rw [← Matrix.mul_assoc, c2, Matrix.one_mul]
  · rw [mul_fromCols', lamBlk, fromCols_fB]
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    congr 1
    simp only [Matrix.mul_assoc, jj]
    rw [c1, Matrix.mul_one]

end CFSG.LeanEval.Ore.SUn.Cell
