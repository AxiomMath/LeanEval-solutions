module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# M3B: dimension of the fixed space from a rank certificate

If `A * B = 0`, `C * B = 1` (so `B` has `k` independent columns in the kernel) and `F * A * G = 1`
(so `A` has rank ≥ `r`), with `k + r = n`, then `ker A` has dimension exactly `k`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open Matrix Module

theorem finrank_ker_of {K : Type*} [Field K] {n k r : ℕ} (hnr : k + r = n)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin k) K) (C : Matrix (Fin k) (Fin n) K)
    (F : Matrix (Fin r) (Fin n) K) (G : Matrix (Fin n) (Fin r) K)
    (h1 : A * B = 0) (h2 : C * B = 1) (h3 : F * A * G = 1) :
    finrank K (LinearMap.ker (Matrix.toLin' A)) = k := by
  have hr : r ≤ A.rank := by
    have := (Matrix.rank_mul_le_left (F * A) G).trans (Matrix.rank_mul_le_right F A)
    rw [h3, Matrix.rank_one] at this
    simpa using this
  have hk : k ≤ B.rank := by
    have := Matrix.rank_mul_le_right C B
    rw [h2, Matrix.rank_one] at this
    simpa using this
  have hsub : LinearMap.range (Matrix.mulVecLin B) ≤ LinearMap.ker (Matrix.toLin' A) := by
    rintro _ ⟨v, rfl⟩
    show A.mulVec (B.mulVec v) = 0
    rw [Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec]
  have hge : k ≤ finrank K (LinearMap.ker (Matrix.toLin' A)) :=
    hk.trans (Submodule.finrank_mono hsub)
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
  have hA : finrank K (LinearMap.range (Matrix.mulVecLin A)) = A.rank := rfl
  simp only [finrank_fin_fun] at hrn
  have : finrank K (LinearMap.ker (Matrix.toLin' A)) = finrank K (LinearMap.ker (Matrix.mulVecLin A)) := rfl
  omega

end CFSG.LeanEval.Ore.M3B
