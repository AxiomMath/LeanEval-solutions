module

public import LeanEval.Ore.Lie.PSU.Small.Cell27

/-!
# Odd `n`: unitary block-upper-triangular matrices (Levi extraction)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fB_fromRows' {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    (p : Matrix a a K) (q : Matrix a b K) (r : Matrix b a K) (s : Matrix b b K)
    (x : Matrix a c K) (y : Matrix b c K) :
    fromBlocks p q r s * fromRows x y = fromRows (p * x + q * y) (r * x + s * y) := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem upper_unitary (hσ : ∀ x, σ (σ x) = x) (J : Matrix ι ι K) (hJ : adjM σ J = J)
    (A' : Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) K) (Bp : Matrix (ι ⊕ Fin 1) ι K) (D : Matrix ι ι K)
    (hh : adjM σ (fromBlocks A' Bp 0 D) * Jo σ (Qo K ι) (Xo J) * fromBlocks A' Bp 0 D =
      Jo σ (Qo K ι) (Xo J)) :
    ∃ (A11 : Matrix ι ι K) (a12 : Matrix ι (Fin 1) K) (d : K),
      A' = fromBlocks A11 a12 0 (sc d) ∧ d * σ d = 1 ∧ adjM σ A11 * J * D = J := by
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
  refine ⟨A11, a12, a22 0 0, by rw [← ha22], by rw [mul_comm]; exact hd, ?_⟩
  obtain ⟨B, e, rfl⟩ : ∃ B e, Bp = fromRows B e := ⟨_, _, (fromRows_toRows Bp).symm⟩
  have hadd : fromRows (0 : Matrix ι ι K) e + fromRows (J * D) (0 : Matrix (Fin 1) ι K) =
      fromRows (J * D) e := by
    ext (i | i) j <;> simp
  rw [Matrix.mul_assoc, Qo_mul, Matrix.mul_assoc, Xo_mul, ← Matrix.mul_add, hadd, adjM_zero,
    fB_fromRows'] at b12
  rw [Xo] at b12
  have := (fromRows_inj b12).1
  simpa [Matrix.mul_assoc] using this

end CFSG.LeanEval.Ore.SUn.Cell
