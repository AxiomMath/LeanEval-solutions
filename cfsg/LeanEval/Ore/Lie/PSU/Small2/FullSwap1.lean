module

public import LeanEval.Ore.Lie.PSU.Small.Swap5
public import LeanEval.Ore.Lie.PSU.Small.LeviData

/-!
# Full swap (even `n`), part 1: the twist `x ↦ J x† J` and the block swap `W`

`W = rr⁻¹ (fromBlocks 0 1 1 0)` conjugates `levElt x` to `levElt (J (x⁻¹)† J)`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the twist `x ↦ J x† J` -/
@[expose] def tw (σ : K →+* K) (m : ℕ) (x : Matrix (Fin m) (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  Jm K m * adjM σ x * Jm K m

theorem tw_mul (x y : Matrix (Fin m) (Fin m) K) : tw σ m (x * y) = tw σ m y * tw σ m x := by
  have j := Jm_mul_Jm (K := K) m
  simp only [tw, adjM_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]

theorem tw_one : tw σ m (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  simp [tw, adjM_one, Jm_mul_Jm]

theorem tw_tw (hσ : ∀ x, σ (σ x) = x) (x : Matrix (Fin m) (Fin m) K) : tw σ m (tw σ m x) = x := by
  have j := Jm_mul_Jm (K := K) m
  simp only [tw, adjM_mul, adjM_Jm, adjM_adjM hσ, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
  simp

theorem tw_add (x y : Matrix (Fin m) (Fin m) K) : tw σ m (x + y) = tw σ m x + tw σ m y := by
  simp [tw, adjM_add, Matrix.mul_add, Matrix.add_mul]

theorem tw_smul (c : K) (x : Matrix (Fin m) (Fin m) K) : tw σ m (c • x) = σ c • tw σ m x := by
  simp [tw, adjM_smul]

theorem tw_pow (x : Matrix (Fin m) (Fin m) K) (k : ℕ) : tw σ m (x ^ k) = (tw σ m x) ^ k := by
  induction k with
  | zero => simp [tw_one]
  | succ k ih => rw [pow_succ, tw_mul, ih, pow_succ']

theorem det_tw (x : Matrix (Fin m) (Fin m) K) : (tw σ m x).det = σ x.det := by
  have j := congrArg Matrix.det (Jm_mul_Jm (K := K) m)
  rw [det_mul, det_one] at j
  rw [tw, det_mul, det_mul]
  have : (Jm K m).det * (adjM σ x).det * (Jm K m).det =
      (adjM σ x).det * ((Jm K m).det * (Jm K m).det) := by ring
  rw [this, j, mul_one]
  simp only [adjM, Matrix.det_transpose]
  exact (RingHom.map_det σ x).symm

/-- the twist of a unit, as a unit -/
@[expose] def twGL (σ : K →+* K) (x : GL (Fin m) K) : GL (Fin m) K :=
  ⟨tw σ m ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), tw σ m (x : Matrix (Fin m) (Fin m) K),
    by rw [← tw_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, tw_one],
    by rw [← tw_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, tw_one]⟩

theorem twGL_val (x : GL (Fin m) K) :
    ((twGL σ x : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = tw σ m ((x⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := rfl

theorem twGL_inv_val (x : GL (Fin m) K) :
    (((twGL σ x)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = tw σ m (x : Matrix (Fin m) (Fin m) K) := rfl

/-- the block swap -/
@[expose] def Wb (K : Type) [Field K] (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  fromBlocks 0 1 1 0

theorem Wb_sq : Wb K m * Wb K m = 1 := by
  simp [Wb, fromBlocks_multiply, fromBlocks_one]

@[expose] def Wg (K : Type) [Field K] (m : ℕ) : GL (Fin (m + m)) K :=
  ⟨(rr K m).symm (Wb K m), (rr K m).symm (Wb K m),
    by rw [← map_mul, Wb_sq, map_one], by rw [← map_mul, Wb_sq, map_one]⟩

theorem Wg_inv : (Wg K m)⁻¹ = Wg K m := rfl

theorem rr_Wg : rr K m ((Wg K m : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) = Wb K m := by
  simp [Wg]

theorem Wg_conj_levElt (hσ : ∀ x, σ (σ x) = x) (x : GL (Fin m) K) :
    Wg K m * levElt σ m x * (Wg K m)⁻¹ = levElt σ m (twGL σ x) := by
  apply Units.ext
  apply (rr K m).injective
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, Wg_inv, rr_Wg, rr_levElt, rr_levElt]
  have hy : tw σ m (tw σ m (x : Matrix (Fin m) (Fin m) K)) = x := tw_tw hσ _
  simp only [Wb, levBlk, fromBlocks_multiply, twGL_val, twGL_inv_val, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  congr 1
  exact hy.symm

end CFSG.LeanEval.Ore.SUn.Cell
