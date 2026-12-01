module

public import LeanEval.Ore.Lie.PSU.Small.Cell30

/-!
# Odd `n`: `levEltO` normalises `radUO` and `radVO` (explicit action)

`levEltO l d · [[ [[1,u],[0,1]], X ],[0,1]] · levEltO l d⁻¹ = [[ [[1, l u d⁻¹],[0,1]], Λ X (J l^† J) ],[0,1]]`
with `Λ = diag(l, d)`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem rrO_levEltO_inv (l : GL (Fin m) K) (d : Kˣ) :
    rrO K m ((levEltO σ m l d)⁻¹).val = levBlkOInv σ m l d :=
  rrO_inv _ _ (rrO_levEltO l d) _ (levBlkO_mul l d).1

theorem levEltO_conj_U (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K) (d : Kˣ)
    (hd : (d : K) * σ d = 1) (x : GL (Fin (m + 1 + m)) K) (hx : x ∈ radUO σ m) :
    levEltO σ m l d * x * (levEltO σ m l d)⁻¹ ∈ radUO σ m ∧
    ∀ u X, rrO K m x.val = fromBlocks (fromBlocks 1 u 0 1) X 0 1 →
      rrO K m (levEltO σ m l d * x * (levEltO σ m l d)⁻¹).val =
        fromBlocks (fromBlocks 1 ((l : Matrix (Fin m) (Fin m) K) * u * sc ((d⁻¹ : Kˣ) : K)) 0 1)
          (lamBlk m (l : Matrix (Fin m) (Fin m) K) d * X *
            (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m)) 0 1 := by
  have key : ∀ u X, rrO K m x.val = fromBlocks (fromBlocks 1 u 0 1) X 0 1 →
      rrO K m (levEltO σ m l d * x * (levEltO σ m l d)⁻¹).val =
        fromBlocks (fromBlocks 1 ((l : Matrix (Fin m) (Fin m) K) * u * sc ((d⁻¹ : Kˣ) : K)) 0 1)
          (lamBlk m (l : Matrix (Fin m) (Fin m) K) d * X *
            (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m)) 0 1 := by
    intro u X hX
    have j := Jm_mul_Jm (K := K) m
    have a1 : adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
        adjM σ (l : Matrix (Fin m) (Fin m) K) = 1 := by
      rw [← adjM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, adjM_one]
    have t1 : Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m *
        (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) = 1 := by
      calc _ = Jm K m * (adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
              adjM σ (l : Matrix (Fin m) (Fin m) K)) * Jm K m := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j,
                Matrix.one_mul]
        _ = 1 := by rw [a1, Matrix.mul_one, j]
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, rrO_levEltO, hX, rrO_levEltO_inv,
      levBlkO, levBlkOInv]
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_one, Matrix.one_mul, lamBlk, sc_mul, t1]
    rw [Units.mul_inv l, Units.mul_inv d, sc_one]
  refine ⟨?_, key⟩
  obtain ⟨hxUn, u, X, hxX⟩ := hx
  refine ⟨?_, _, _, key u X hxX⟩
  exact (Un σ _).mul_mem ((Un σ _).mul_mem (levEltO_mem_Un hσ l d hd) hxUn)
    ((Un σ _).inv_mem (levEltO_mem_Un hσ l d hd))

theorem levEltO_conj_V (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K) (d : Kˣ)
    (hd : (d : K) * σ d = 1) (x : GL (Fin (m + 1 + m)) K) (hx : x ∈ radVO σ m) :
    levEltO σ m l d * x * (levEltO σ m l d)⁻¹ ∈ radVO σ m ∧
    ∀ v Y1 Y2, rrO K m x.val = lowB m v Y1 Y2 →
      rrO K m (levEltO σ m l d * x * (levEltO σ m l d)⁻¹).val =
        lowB m (sc (d : K) * v * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
          ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y1 *
            ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
          ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y2 *
            sc ((d⁻¹ : Kˣ) : K)) := by
  have key : ∀ v Y1 Y2, rrO K m x.val = lowB m v Y1 Y2 →
      rrO K m (levEltO σ m l d * x * (levEltO σ m l d)⁻¹).val =
        lowB m (sc (d : K) * v * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
          ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y1 *
            ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K))
          ((Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y2 *
            sc ((d⁻¹ : Kˣ) : K)) := by
    intro v Y1 Y2 hX
    have j := Jm_mul_Jm (K := K) m
    have a1 : adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
        adjM σ (l : Matrix (Fin m) (Fin m) K) = 1 := by
      rw [← adjM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, adjM_one]
    have t1 : Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m *
        (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) = 1 := by
      calc _ = Jm K m * (adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
              adjM σ (l : Matrix (Fin m) (Fin m) K)) * Jm K m := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j,
                Matrix.one_mul]
        _ = 1 := by rw [a1, Matrix.mul_one, j]
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, rrO_levEltO, hX, rrO_levEltO_inv,
      levBlkO, levBlkOInv, lowB, lowB]
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_one, Matrix.one_mul, lamBlk, sc_mul, t1, mul_fromCols', fromCols_fB]
    rw [Units.mul_inv l, Units.mul_inv d, sc_one]
  refine ⟨?_, key⟩
  obtain ⟨hxUn, v, Y1, Y2, hxX⟩ := hx
  refine ⟨?_, _, _, _, key v Y1 Y2 hxX⟩
  exact (Un σ _).mul_mem ((Un σ _).mul_mem (levEltO_mem_Un hσ l d hd) hxUn)
    ((Un σ _).inv_mem (levEltO_mem_Un hσ l d hd))

end CFSG.LeanEval.Ore.SUn.Cell
