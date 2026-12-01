module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.Odd.Model

/-!
# Heisenberg radicals `u(v,S)`, `l(w,T)` of `UO σ ι` (node `lfUO-heis`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `v v*` -/
@[expose] def vvs (σ : F ≃+* F) (v : ι → F) : Matrix ι ι F := Matrix.vecMulVec v (fun j => σ (v j))

/-- the matrix of `u(v,S)` -/
@[expose] def uMat (σ : F ≃+* F) (v : ι → F) (S : Matrix ι ι F) : Matrix (XO ι) (XO ι) F :=
  fromBlocks (fromBlocks 1 S 0 1) (colV (Sum.elim v 0)) (rowV (Sum.elim 0 (fun j => -σ (v j)))) 1

/-- the matrix of `l(w,T)` -/
@[expose] def lMat (σ : F ≃+* F) (w : ι → F) (T : Matrix ι ι F) : Matrix (XO ι) (XO ι) F :=
  fromBlocks (fromBlocks 1 0 T 1) (colV (Sum.elim 0 w)) (rowV (Sum.elim (fun i => -σ (w i)) 0)) 1

theorem uMat_cj_mul (hσ : ∀ x, σ (σ x) = x) (v : ι → F) (S : Matrix ι ι F)
    (h : S + cj σ S + vvs σ v = 0) :
    cj σ (uMat σ v S) * GramO F ι * uMat σ v S = GramO F ι := by
  have hS : ∀ i j, S i j + σ (S j i) + v i * σ (v j) = 0 := fun i j => by
    have := congrFun (congrFun h i) j
    simpa [vvs, Matrix.vecMulVec_apply] using this
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [uMat, GramO, J, Matrix.mul_apply, Fintype.sum_sum_type, colV, rowV, Matrix.one_apply,
      fromBlocks, Matrix.of_apply, hσ] <;>
    first | linear_combination hS i j | skip


theorem lMat_cj_mul (hσ : ∀ x, σ (σ x) = x) (w : ι → F) (T : Matrix ι ι F)
    (h : T + cj σ T + vvs σ w = 0) :
    cj σ (lMat σ w T) * GramO F ι * lMat σ w T = GramO F ι := by
  have hT : ∀ i j, T i j + σ (T j i) + w i * σ (w j) = 0 := fun i j => by
    have := congrFun (congrFun h i) j
    simpa [vvs, Matrix.vecMulVec_apply] using this
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [lMat, GramO, J, Matrix.mul_apply, Fintype.sum_sum_type, colV, rowV, Matrix.one_apply,
      fromBlocks, Matrix.of_apply, hσ] <;>
    first | linear_combination hT i j | skip

theorem det_uMat (v : ι → F) (S : Matrix ι ι F) : (uMat σ v S).det = 1 := by
  haveI : Invertible (1 : Matrix Unit Unit F) := invertibleOne
  rw [uMat, Matrix.det_fromBlocks₂₂, det_one, one_mul]
  have : (fromBlocks 1 S 0 1 : Matrix (ι ⊕ ι) (ι ⊕ ι) F) - colV (Sum.elim v 0) *
      ⅟(1 : Matrix Unit Unit F) *
      rowV (Sum.elim 0 (fun j => -σ (v j))) =
      fromBlocks 1 (S + Matrix.vecMulVec v (fun j => σ (v j))) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [colV, rowV, Matrix.mul_apply, Matrix.one_apply, fromBlocks, Matrix.of_apply,
          Matrix.vecMulVec_apply]
  rw [this, Matrix.det_fromBlocks_zero₂₁]
  simp

theorem det_lMat (w : ι → F) (T : Matrix ι ι F) : (lMat σ w T).det = 1 := by
  haveI : Invertible (1 : Matrix Unit Unit F) := invertibleOne
  rw [lMat, Matrix.det_fromBlocks₂₂, det_one, one_mul]
  have : (fromBlocks 1 0 T 1 : Matrix (ι ⊕ ι) (ι ⊕ ι) F) - colV (Sum.elim 0 w) *
      ⅟(1 : Matrix Unit Unit F) *
      rowV (Sum.elim (fun i => -σ (w i)) 0) =
      fromBlocks 1 0 (T + Matrix.vecMulVec w (fun j => σ (w j))) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [colV, rowV, Matrix.mul_apply, Matrix.one_apply, fromBlocks, Matrix.of_apply,
          Matrix.vecMulVec_apply]
  rw [this, Matrix.det_fromBlocks_zero₁₂]
  simp


/-- `u(v,S)` -/
@[expose] noncomputable def uU (hσ : ∀ x, σ (σ x) = x) (v : ι → F) (S : Matrix ι ι F)
    (h : S + cj σ S + vvs σ v = 0) : UO σ ι :=
  mkUO σ (uMat σ v S) (uMat_cj_mul hσ v S h) (det_uMat v S)

/-- `l(w,T)` -/
@[expose] noncomputable def lU (hσ : ∀ x, σ (σ x) = x) (w : ι → F) (T : Matrix ι ι F)
    (h : T + cj σ T + vvs σ w = 0) : UO σ ι :=
  mkUO σ (lMat σ w T) (lMat_cj_mul hσ w T h) (det_lMat w T)

theorem uU_mat (hσ : ∀ x, σ (σ x) = x) (v : ι → F) (S : Matrix ι ι F) (h) :
    UO.mat (uU hσ v S h) = uMat σ v S := rfl

theorem lU_mat (hσ : ∀ x, σ (σ x) = x) (w : ι → F) (T : Matrix ι ι F) (h) :
    UO.mat (lU hσ w T h) = lMat σ w T := rfl

theorem uMat_mul (v v' : ι → F) (S S' : Matrix ι ι F) :
    uMat σ v S * uMat σ v' S' = uMat σ (v + v') (S + S' - Matrix.vecMulVec v (fun j => σ (v' j))) :=
        by
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [uMat, Matrix.mul_apply, Fintype.sum_sum_type, colV, rowV, Matrix.one_apply,
      fromBlocks, Matrix.of_apply, Matrix.vecMulVec_apply, Finset.sum_add_distrib] <;> ring

theorem lMat_mul (w w' : ι → F) (T T' : Matrix ι ι F) :
    lMat σ w T * lMat σ w' T' = lMat σ (w + w') (T + T' - Matrix.vecMulVec w (fun j => σ (w' j))) :=
        by
  ext i j
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [lMat, Matrix.mul_apply, Fintype.sum_sum_type, colV, rowV, Matrix.one_apply,
      fromBlocks, Matrix.of_apply, Matrix.vecMulVec_apply, Finset.sum_add_distrib] <;> ring

end NikolovSegal.Quasisimple.LargeField.UO
