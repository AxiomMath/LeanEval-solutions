module

-- Copied from the Ore team (`leaneval/ore_conjecture`, Lie/PSL/SourourBlk.lean) with the namespace
-- changed.

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Width.SourourBlk

The `(m+1) × (m+1)` block matrix `blk a r c D` (corner, first row, first column, block) and
its multiplication, lower/upper triangular behaviour; basic bookkeeping for Sourour's argument.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix

variable {K : Type*} [Field K]

/-- The `(m+1) × (m+1)` matrix with corner `a`, first row `r`, first column `c`, block `D`. -/
@[expose] def blk {m : ℕ} (a : K) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin (m+1)) (Fin (m+1)) K :=
  Matrix.of fun i j => Fin.cases (motive := fun _ => K) (Fin.cases (motive := fun _ => K) a r j)
    (fun i' => Fin.cases (motive := fun _ => K) (c i') (fun j' => D i' j') j) i

section
variable {m : ℕ} (a : K) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K)

@[simp] theorem blk_zero_zero : blk a r c D 0 0 = a := rfl
@[simp] theorem blk_zero_succ (j : Fin m) : blk a r c D 0 j.succ = r j := rfl
@[simp] theorem blk_succ_zero (i : Fin m) : blk a r c D i.succ 0 = c i := rfl
@[simp] theorem blk_succ_succ (i j : Fin m) : blk a r c D i.succ j.succ = D i j := rfl

theorem eq_blk (M : Matrix (Fin (m+1)) (Fin (m+1)) K) :
    M = blk (M 0 0) (fun j => M 0 j.succ) (fun i => M i.succ 0) (fun i j => M i.succ j.succ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl

theorem blk_mul (a' : K) (r' c' : Fin m → K) (D' : Matrix (Fin m) (Fin m) K) :
    blk a r c D * blk a' r' c' D' =
      blk (a * a' + r ⬝ᵥ c') (fun j => a * r' j + (r ᵥ* D') j)
        (fun i => c i * a' + (D *ᵥ c') i) (fun i j => c i * r' j + (D * D') i j) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec] <;> rfl

theorem blk_one : blk (1 : K) (0 : Fin m → K) (0 : Fin m → K) (1 : Matrix (Fin m) (Fin m) K) = 1 :=
    by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem blk_isLower (b : K) (l : Fin m → K) (L : Matrix (Fin m) (Fin m) K)
    (hL : L.IsLowerTriangular) : (blk b 0 l L).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := hij
  clear hij
  revert hij'
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h; simp at h
  · intro _; rfl
  · intro h; exact absurd h (by simp)
  · intro h
    exact hL (Fin.succ_lt_succ_iff.1 h)

theorem blk_isUpper (g : K) (u : Fin m → K) (U : Matrix (Fin m) (Fin m) K)
    (hU : U.IsUpperTriangular) : (blk g u 0 U).IsUpperTriangular := by
  intro i j hij
  have hij' : j < i := hij
  clear hij
  revert hij'
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · intro h; simp at h
  · intro h; exact absurd h (by simp)
  · intro _; rfl
  · intro h
    exact hU (Fin.succ_lt_succ_iff.1 h)

end

end NikolovSegal.Quasisimple.Width
