module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.TypeU.Leaf
public import CFSG.LieType.Steinberg.CentralExt.PSpMultiplier

/-!
# `δ*`, type C: `SL_2 ⊂ Sp_{2n}` blockwise (node `qs-dstar-typeC-witness`)
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeC

open Matrix CFSG.Assembly.LowTwoRank
open scoped commutatorElement

variable {K : Type} [Field K] (n : ℕ)

/-- `M ∈ M_2(K)` acting on `K^{n} ⊕ K^{n}` by scalar blocks. -/
@[expose] def sblk (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks (M 0 0 • 1) (M 0 1 • 1) (M 1 0 • 1) (M 1 1 • 1)

theorem sblk_mul (M N : Matrix (Fin 2) (Fin 2) K) : sblk n (M * N) = sblk n M * sblk n N := by
  unfold sblk
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, smul_mul_assoc, Matrix.one_mul, smul_add]
  congr 1 <;> ext i j <;> simp [Matrix.add_apply, Matrix.smul_apply] <;> ring_nf

theorem sblk_one : sblk n (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  unfold sblk
  simp [fromBlocks_one]

theorem sblk_neg (M : Matrix (Fin 2) (Fin 2) K) : sblk n (-M) = -sblk n M := by
  unfold sblk
  simp [fromBlocks_neg]

/-- the symplectic Gram matrix. -/
@[expose] def Jmat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := fromBlocks 0 1 (-1) 0

theorem sblk_symp (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det = 1) :
    (sblk n M)ᵀ * Jmat n * sblk n M = Jmat n := by
  unfold sblk Jmat
  have h := det_fin_two M
  have h1 : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := h.symm.trans hM
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul,
    Matrix.mul_neg, smul_neg, neg_smul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul] <;>
    split_ifs <;> first | ring1 | linear_combination h1 | linear_combination (-1 : K) * h1 | simp

end NikolovSegal.Quasisimple.DStar.TypeC
