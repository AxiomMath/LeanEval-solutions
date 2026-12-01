module

public import LeanEval.Ore.Lie.PSU.Small.Cell22

/-!
# Odd `n`: the Levi element `levEltO σ m l d` (S-P1, odd `n`)

`rrO(levEltO l d) = diag(l, d, J (l^†)⁻¹ J)` with `d σ(d) = 1`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] (σ : K →+* K) (m : ℕ)

/-- the middle `1×1` block -/
@[expose] def sc (d : K) : Matrix (Fin 1) (Fin 1) K := d • 1

/-- the `P`-level Levi block `diag(l, d)` -/
@[expose] def lamBlk (l : Matrix (Fin m) (Fin m) K) (d : K) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K :=
  fromBlocks l 0 0 (sc d)

/-- block of the odd Levi element -/
@[expose] def levBlkO (l : GL (Fin m) K) (d : Kˣ) : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K :=
  fromBlocks (lamBlk m (l : Matrix (Fin m) (Fin m) K) d) 0 0
    (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m)

/-- block of the inverse odd Levi element -/
@[expose] def levBlkOInv (l : GL (Fin m) K) (d : Kˣ) :
    Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K :=
  fromBlocks (lamBlk m ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (d⁻¹ : Kˣ)) 0 0
    (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m)

variable {σ m}

theorem sc_mul (a b : K) : sc a * sc b = sc (a * b) := by
  ext i j; simp [sc, Matrix.mul_apply, Matrix.one_apply]
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj; simp

theorem sc_one : sc (1 : K) = 1 := by ext i j; simp [sc]

theorem lam_mul (l l' : Matrix (Fin m) (Fin m) K) (d d' : K) :
    lamBlk m l d * lamBlk m l' d' = lamBlk m (l * l') (d * d') := by
  simp [lamBlk, fromBlocks_multiply, sc_mul]

theorem lam_one : lamBlk m (1 : Matrix (Fin m) (Fin m) K) 1 = 1 := by
  simp [lamBlk, sc_one, fromBlocks_one]

theorem levBlkO_mul (l : GL (Fin m) K) (d : Kˣ) :
    levBlkO σ m l d * levBlkOInv σ m l d = 1 ∧ levBlkOInv σ m l d * levBlkO σ m l d = 1 := by
  have a1 : adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      adjM σ (l : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← adjM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, adjM_one]
  have a2 : adjM σ (l : Matrix (Fin m) (Fin m) K) *
      adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← adjM_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, adjM_one]
  have j := Jm_mul_Jm (K := K) m
  have t1 : Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m *
      (Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m) = 1 := by
    calc _ = Jm K m * (adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
            adjM σ (l : Matrix (Fin m) (Fin m) K)) * Jm K m := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
      _ = 1 := by rw [a1, Matrix.mul_one, j]
  have t2 : Jm K m * adjM σ (l : Matrix (Fin m) (Fin m) K) * Jm K m *
      (Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) = 1 := by
    calc _ = Jm K m * (adjM σ (l : Matrix (Fin m) (Fin m) K) *
            adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)) * Jm K m := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
      _ = 1 := by rw [a2, Matrix.mul_one, j]
  constructor
  · simp only [levBlkO, levBlkOInv, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, lam_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Units.mul_inv, lam_one, t1]
    exact fromBlocks_one
  · simp only [levBlkO, levBlkOInv, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, lam_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Units.inv_mul, lam_one, t2]
    exact fromBlocks_one

/-- the odd Levi element -/
@[expose] def levEltO (σ : K →+* K) (m : ℕ) (l : GL (Fin m) K) (d : Kˣ) :
    GL (Fin (m + 1 + m)) K :=
  ⟨(rrO K m).symm (levBlkO σ m l d), (rrO K m).symm (levBlkOInv σ m l d),
    by rw [← map_mul, (levBlkO_mul l d).1, map_one],
    by rw [← map_mul, (levBlkO_mul l d).2, map_one]⟩

theorem rrO_levEltO (l : GL (Fin m) K) (d : Kˣ) :
    rrO K m ((levEltO σ m l d : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = levBlkO σ m l d := by
  simp [levEltO]

end CFSG.LeanEval.Ore.SUn.Cell
