module

public import LeanEval.Ore.Lie.PSL.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Block

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix

variable {K : Type*} [Field K]

/-- The `(m+1) × (m+1)` matrix with corner `a`, first row `r`, first column `c`, block `D`. -/
@[expose] def rblk {m : ℕ} (a : K) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin (m+1)) (Fin (m+1)) K :=
  Matrix.of fun i j => Fin.cases (motive := fun _ => K) (Fin.cases (motive := fun _ => K) a r j)
    (fun i' => Fin.cases (motive := fun _ => K) (c i') (fun j' => D i' j') j) i

section
variable {m : ℕ} (a : K) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K)

@[simp] theorem rblk_zero_zero : rblk a r c D 0 0 = a := rfl
@[simp] theorem rblk_zero_succ (j : Fin m) : rblk a r c D 0 j.succ = r j := rfl
@[simp] theorem rblk_succ_zero (i : Fin m) : rblk a r c D i.succ 0 = c i := rfl
@[simp] theorem rblk_succ_succ (i j : Fin m) : rblk a r c D i.succ j.succ = D i j := rfl

theorem eq_rblk (M : Matrix (Fin (m+1)) (Fin (m+1)) K) :
    M = rblk (M 0 0) (fun j => M 0 j.succ) (fun i => M i.succ 0) (fun i j => M i.succ j.succ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> rfl

theorem rblk_mul (a' : K) (r' c' : Fin m → K) (D' : Matrix (Fin m) (Fin m) K) :
    rblk a r c D * rblk a' r' c' D' =
      rblk (a * a' + r ⬝ᵥ c') (fun j => a * r' j + (r ᵥ* D') j)
        (fun i => c i * a' + (D *ᵥ c') i) (fun i j => c i * r' j + (D * D') i j) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec] <;> rfl

theorem rblk_one : rblk (1 : K) (0 : Fin m → K) (0 : Fin m → K) (1 : Matrix (Fin m) (Fin m) K) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem rblk_sub (a' : K) (r' c' : Fin m → K) (D' : Matrix (Fin m) (Fin m) K) :
    rblk a r c D - rblk a' r' c' D' = rblk (a - a') (r - r') (c - c') (D - D') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem rblk_congr {a a' : K} {r r' c c' : Fin m → K} {D D' : Matrix (Fin m) (Fin m) K}
    (ha : a = a') (hr : r = r') (hc : c = c') (hD : D = D') : rblk a r c D = rblk a' r' c' D' := by
  subst ha hr hc hD; rfl

theorem rblk_pow_lower (N : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    (rblk 0 0 c N) ^ (k + 1) = rblk 0 0 ((N ^ k) *ᵥ c) (N ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, rblk_mul]
    refine rblk_congr (by simp) (by funext j; simp) ?_ (by ext i j; simp [pow_succ'])
    funext i
    simp [mulVec_mulVec, pow_succ']

theorem rblk_pow_upper (N : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    (rblk 0 r 0 N) ^ (k + 1) = rblk 0 (r ᵥ* (N ^ k)) 0 (N ^ (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, rblk_mul]
    refine rblk_congr (by simp) ?_ (by funext i; simp) (by ext i j; simp [pow_succ])
    funext j
    simp [vecMul_vecMul, pow_succ]

end

end CFSG.LeanEval.Ore.F2
