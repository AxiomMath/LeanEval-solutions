module

public import LeanEval.Ore.Lie.PSU.Small.Cell31
public import LeanEval.Ore.Lie.PSU.Small.Cell30
public import LeanEval.Ore.Lie.PSU.Small.OddAssembly
public import LeanEval.Ore.Lie.PSU.Small.LeviData

/-!
# Odd `n`: the Levi element `levEltO` is a homomorphism in `(l, d)`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem levEltO_mul (l1 l2 : GL (Fin m) K) (d1 d2 : Kˣ) :
    levEltO σ m (l1 * l2) (d1 * d2) = levEltO σ m l1 d1 * levEltO σ m l2 d2 := by
  apply Units.ext
  apply (rrO K m).injective
  rw [Units.val_mul, map_mul, rrO_levEltO, rrO_levEltO, rrO_levEltO]
  have j := Jm_mul_Jm (K := K) m
  simp only [levBlkO, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    lam_mul, Units.val_mul]
  congr 1
  rw [_root_.mul_inv_rev, Units.val_mul, adjM_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]

theorem levEltO_one : levEltO σ m (1 : GL (Fin m) K) 1 = 1 := by
  apply Units.ext
  apply (rrO K m).injective
  rw [rrO_levEltO, Units.val_one, map_one]
  have j := Jm_mul_Jm (K := K) m
  simp only [levBlkO, inv_one, Units.val_one, adjM_one, Matrix.mul_one, j, lamBlk, sc, one_smul]
  simp only [fromBlocks_one]

theorem levEltO_inv_one (l : GL (Fin m) K) :
    (levEltO σ m l 1)⁻¹ = levEltO σ m l⁻¹ 1 := by
  apply inv_eq_of_mul_eq_one_right
  have := (levEltO_mul (σ := σ) l l⁻¹ 1 1).symm
  rw [mul_inv_cancel, mul_one, levEltO_one] at this
  exact this

end CFSG.LeanEval.Ore.SUn.Cell
