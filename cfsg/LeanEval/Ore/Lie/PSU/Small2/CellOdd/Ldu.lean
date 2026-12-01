module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.ConjU

/-!
# Block form of `x · lev(l, d) · z` (odd `n`)

`rrO g = [[A, B], [Dm · Y, Dm]]` with `Dm = Jm (l†)⁻¹ Jm`, `Y = (Y1 | Y2)` from `z`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem radVO_Y (hσ : ∀ x, σ (σ x) = x) {z : GL (Fin (m + 1 + m)) K} (hz : z ∈ radVO σ m) :
    ∃ (v : Matrix (Fin 1) (Fin m) K) (Y1 : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K),
      rrO K m (z : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = lowB m v Y1 Y2 ∧
      Jm K m * Y1 + adjM σ Y1 * Jm K m + Jm K m * Y2 * adjM σ Y2 * Jm K m = 0 := by
  obtain ⟨hUn, v, Y1, Y2, hzY⟩ := hz
  have h := (memO_Un_iff z).1 hUn
  rw [hzY] at h
  have h' : adjM σ (fromBlocks (fromBlocks 1 0 v 1) 0 (fromCols Y1 Y2) 1 :
      Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K) *
      Jo σ (Qo K (Fin m)) (Xo (Jm K m)) * fromBlocks (fromBlocks 1 0 v 1) 0 (fromCols Y1 Y2) 1 =
      Jo σ (Qo K (Fin m)) (Xo (Jm K m)) := h
  obtain ⟨v', Z, hC, hZ⟩ := odd_row hσ (Jm K m) (adjM_Jm m) (Jm_mul_Jm m) _ 0 (fromCols Y1 Y2) 1
    isUnit_one h'
  refine ⟨v, Y1, Y2, hzY, ?_⟩
  rw [Matrix.one_mul, Yo] at hC
  have hY1 : Y1 = Z := (fromCols_inj hC).1
  have hY2 : Y2 = -(Jm K m * adjM σ v') := (fromCols_inj hC).2
  have hv' : adjM σ v' = -(Jm K m * Y2) := by
    rw [hY2, Matrix.mul_neg, ← Matrix.mul_assoc, Jm_mul_Jm, Matrix.one_mul, neg_neg]
  have hv'' : v' = -(adjM σ Y2 * Jm K m) := by
    have := congrArg (adjM σ) hv'
    rw [adjM_adjM hσ, adjM_neg, adjM_mul, adjM_Jm] at this
    exact this
  rw [hv', hv''] at hZ
  rw [hY1]
  rw [← hZ]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- block form of `x · lev(l,d) · z` -/
theorem ldu_blocks {x z : GL (Fin (m + 1 + m)) K} (hx : x ∈ radUO σ m) (hz : z ∈ radVO σ m)
    (l : GL (Fin m) K) (d : Kˣ) :
    ∃ (A : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) (B : Matrix (Fin m ⊕ Fin 1) (Fin m) K)
      (Y1 : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K),
      rrO K m ((x * levEltO σ m l d * z : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
        fromBlocks A B ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) *
          fromCols Y1 Y2) (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) ∧
      ∃ v : Matrix (Fin 1) (Fin m) K, rrO K m (z : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
        lowB m v Y1 Y2 := by
  obtain ⟨hxU, u, X, hxX⟩ := hx
  obtain ⟨hzU, v, Y1, Y2, hzY⟩ := hz
  refine ⟨(fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
    lamBlk m (l : Matrix (Fin m) (Fin m) K) d * fromBlocks 1 0 v 1 +
    X * (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) *
      fromCols Y1 Y2, X * (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m),
    Y1, Y2, ?_, v, hzY⟩
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hxX, rrO_levEltO, hzY]
  simp only [levBlkO, lowB, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_one, Matrix.one_mul]

/-- block form of `x · lev(l,d) · z`, with the unitarity relation of `z` -/
theorem ldu_blocks' (hσ : ∀ x, σ (σ x) = x) {x z : GL (Fin (m + 1 + m)) K} (hx : x ∈ radUO σ m)
    (hz : z ∈ radVO σ m) (l : GL (Fin m) K) (d : Kˣ) :
    ∃ (A : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) (B : Matrix (Fin m ⊕ Fin 1) (Fin m) K)
      (Y1 : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K),
      rrO K m ((x * levEltO σ m l d * z : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
        fromBlocks A B ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) *
          fromCols Y1 Y2) (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) ∧
      Jm K m * Y1 + adjM σ Y1 * Jm K m + Jm K m * Y2 * adjM σ Y2 * Jm K m = 0 := by
  obtain ⟨hxU, u, X, hxX⟩ := hx
  obtain ⟨v, Y1, Y2, hzY, hrel⟩ := radVO_Y hσ hz
  refine ⟨(fromBlocks 1 u 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
    lamBlk m (l : Matrix (Fin m) (Fin m) K) d * fromBlocks 1 0 v 1 +
    X * (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) *
      fromCols Y1 Y2, X * (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m),
    Y1, Y2, ?_, hrel⟩
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hxX, rrO_levEltO, hzY]
  simp only [levBlkO, lowB, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_one, Matrix.one_mul]

end CFSG.LeanEval.Ore.SUn.Cell
