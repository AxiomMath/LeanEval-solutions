module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.WeylS
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.ConjU

/-!
# `exists_conj_C_ne` via a Weyl swap (odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the Weyl conjugate of a block-upper-triangular element -/
theorem weyl_conj_blocks (ε ε' : K) (A11 : Matrix (Fin m) (Fin m) K) (a12 : Matrix (Fin m) (Fin 1) K)
    (a21 : Matrix (Fin 1) (Fin m) K) (a22 : Matrix (Fin 1) (Fin 1) K)
    (B1 : Matrix (Fin m) (Fin m) K) (B2 : Matrix (Fin 1) (Fin m) K) (D : Matrix (Fin m) (Fin m) K) :
    toBlocks₂₂ (sB m ε * fromBlocks (fromBlocks A11 a12 a21 a22) (fromRows B1 B2) 0 D * sB m ε') =
      Jm K m * A11 * Jm K m ∧
    toBlocks₂₁ (sB m ε * fromBlocks (fromBlocks A11 a12 a21 a22) (fromRows B1 B2) 0 D * sB m ε') =
      fromCols (Jm K m * B1 * Jm K m) (ε' • (Jm K m * a12)) := by
  simp only [sB, fromBlocks_multiply, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have e1 : (fromCols (Jm K m) 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) *
      fromBlocks A11 a12 a21 a22 = fromCols (Jm K m * A11) (Jm K m * a12) := by
    rw [fromCols_fB']; simp
  have e2 : (fromCols (Jm K m * A11) (Jm K m * a12) : Matrix (Fin m) (Fin m ⊕ Fin 1) K) *
      (fromRows (Jm K m) 0 : Matrix (Fin m ⊕ Fin 1) (Fin m) K) = Jm K m * A11 * Jm K m := by
    rw [fromCols_mul_fromRows'']; simp
  have e3 : (fromCols (Jm K m * A11) (Jm K m * a12) : Matrix (Fin m) (Fin m ⊕ Fin 1) K) *
      (fromBlocks 0 0 0 (sc ε') : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) =
      fromCols 0 (ε' • (Jm K m * a12)) := by
    rw [fromCols_fB']
    simp [sc]
  have e4 : (fromCols (Jm K m) 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) *
      (fromRows B1 B2 : Matrix (Fin m ⊕ Fin 1) (Fin m) K) * (fromCols (Jm K m) 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) =
      fromCols (Jm K m * B1 * Jm K m) 0 := by
    rw [fromCols_mul_fromRows'']
    ext i (j | j) <;> simp [Matrix.mul_apply]
  constructor
  · rw [e1, e2]
  · rw [e1, e3, e4, fromCols_add']
    simp

/-- structure of a unitary element with `C = 0` -/
theorem g_struct (hσ : ∀ x, σ (σ x) = x) (A' : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K)
    (Bp : Matrix (Fin m ⊕ Fin 1) (Fin m) K) (D : Matrix (Fin m) (Fin m) K)
    (hh : adjM σ (fromBlocks A' Bp 0 D) * Jo σ (Qo K (Fin m)) (Xo (Jm K m)) * fromBlocks A' Bp 0 D =
      Jo σ (Qo K (Fin m)) (Xo (Jm K m))) :
    ∃ (A11 : Matrix (Fin m) (Fin m) K) (a12 : Matrix (Fin m) (Fin 1) K) (d : K)
      (B1 : Matrix (Fin m) (Fin m) K) (B2 : Matrix (Fin 1) (Fin m) K),
      A' = fromBlocks A11 a12 0 (sc d) ∧ Bp = fromRows B1 B2 ∧ d * σ d = 1 ∧
      adjM σ A11 * Jm K m * D = Jm K m ∧ adjM σ a12 * (Jm K m * D) + σ d • B2 = 0 := by
  obtain ⟨A11, a12, a21, a22, rfl⟩ : ∃ A11 a12 a21 a22, A' = fromBlocks A11 a12 a21 a22 :=
    ⟨_, _, _, _, (fromBlocks_toBlocks A').symm⟩
  have b11 := congrArg Matrix.toBlocks₁₁ hh
  have b12 := congrArg Matrix.toBlocks₁₂ hh
  simp only [Jo, adjM_fromBlocks, adjM_zero, fromBlocks_multiply, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at b11 b12
  simp only [Qo, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add, fromBlocks_inj] at b11
  obtain ⟨c11, -, -, c22⟩ := b11
  have ha21 : a21 = 0 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have := congrFun (congrFun c11 j) j
    simp [Matrix.mul_apply, adjM] at this
    simpa using this
  subst ha21
  have hd : σ (a22 0 0) * a22 0 0 = 1 := by
    have := congrFun (congrFun c22 0) 0
    simpa [Matrix.mul_apply, adjM] using this
  have ha22 : a22 = sc (a22 0 0) := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj; simp [sc]
  obtain ⟨B, e, rfl⟩ : ∃ B e, Bp = fromRows B e := ⟨_, _, (fromRows_toRows Bp).symm⟩
  have hadd : fromRows (0 : Matrix (Fin m) (Fin m) K) e + fromRows (Jm K m * D) (0 : Matrix (Fin 1) (Fin m) K) =
      fromRows (Jm K m * D) e := by
    ext (i | i) j <;> simp
  rw [Matrix.mul_assoc, Qo_mul, Matrix.mul_assoc, Xo_mul, ← Matrix.mul_add, hadd, adjM_zero,
    fB_fromRows'] at b12
  rw [Xo] at b12
  have h1 := (fromRows_inj b12).1
  have h2 := (fromRows_inj b12).2
  refine ⟨A11, a12, a22 0 0, B, e, by rw [← ha22], rfl, by rw [mul_comm]; exact hd, ?_, ?_⟩
  · simpa [Matrix.mul_assoc] using h1
  · rw [ha22, adj_sc] at h2
    have : sc (σ (a22 0 0)) * e = σ (a22 0 0) • e := by
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp [sc, Matrix.mul_apply]
    rwa [this] at h2

theorem fB_upper_conj {P ι : Type} [Fintype P] [Fintype ι] [DecidableEq P] [DecidableEq ι]
    (Ux Aa Ux' : Matrix P P K) (X X' Bb : Matrix P ι K) (D : Matrix ι ι K) :
    fromBlocks Ux X 0 1 * fromBlocks Aa Bb 0 D * fromBlocks Ux' X' 0 1 =
      fromBlocks (Ux * Aa * Ux') (Ux * Aa * X' + (Ux * Bb + X * D)) 0 D := by
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- conjugating a block-upper-triangular element by `upB` -/
theorem conj_upB_blocks (u : Matrix (Fin m) (Fin 1) K) (X1 : Matrix (Fin m) (Fin m) K)
    (X2 : Matrix (Fin 1) (Fin m) K) (A11 : Matrix (Fin m) (Fin m) K) (a12 : Matrix (Fin m) (Fin 1) K)
    (d : K) (B1 : Matrix (Fin m) (Fin m) K) (B2 : Matrix (Fin 1) (Fin m) K) (D : Matrix (Fin m) (Fin m) K) :
    upB u X1 X2 * fromBlocks (fromBlocks A11 a12 0 (sc d)) (fromRows B1 B2) 0 D *
        upB (-u) (-X1 + u * X2) (-X2) =
      fromBlocks (fromBlocks A11 (a12 + d • u - A11 * u) 0 (sc d))
        (fromRows (A11 * (-X1 + u * X2) - (a12 + d • u) * X2 + B1 + u * B2 + X1 * D)
          (-(d • X2) + B2 + X2 * D)) 0 D := by
  have h1 : (fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      fromBlocks A11 a12 0 (sc d) * fromBlocks 1 (-u) 0 1 =
      fromBlocks A11 (a12 + d • u - A11 * u) 0 (sc d) := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg]
    have hu : u * sc d = d • u := by
      ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp [sc, Matrix.mul_apply, mul_comm]
    have hu2 : sc d * (1 : Matrix (Fin 1) (Fin 1) K) = sc d := by simp
    rw [hu]
    congr 1 <;> first | abel | (ext i j; simp [sc]) | skip
  have h2 : (fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      fromBlocks A11 a12 0 (sc d) * fromRows (-X1 + u * X2) (-X2) +
      (fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) * fromRows B1 B2 +
      fromRows X1 X2 * D =
      fromRows (A11 * (-X1 + u * X2) - (a12 + d • u) * X2 + B1 + u * B2 + X1 * D)
          (-(d • X2) + B2 + X2 * D) := by
    have hu : u * sc d = d • u := by
      ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp [sc, Matrix.mul_apply, mul_comm]
    have hA : (fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
        fromBlocks A11 a12 0 (sc d) = fromBlocks A11 (a12 + d • u) 0 (sc d) := by
      simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, Matrix.mul_one, hu]
    have hsc : ∀ M : Matrix (Fin 1) (Fin m) K, sc d * M = d • M := by
      intro M; ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp [sc, Matrix.mul_apply]
    rw [hA, fB_fromRows', fB_fromRows', fromRows_mul', fromRows_add', fromRows_add']
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.zero_mul, Matrix.one_mul, zero_add, hsc,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · abel
    · simp [smul_neg]
  rw [upB, upB, fB_upper_conj, h1]
  congr 1
  rw [← h2]
  simp [add_assoc]

end CFSG.LeanEval.Ore.SUn.Cell
