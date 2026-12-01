module

public import LeanEval.FiveTransitive.LieCGeoDefs

public section

/-!
# Transvections `t_{w,a} : x ↦ x + a B(x,w) w` as elements of `P₁ ≤ Sp(2(k+1),K)`
-/

namespace CFSG.Applications.LeanEval.FiveTransitive.SpGeo

open Matrix MulAction CFSG.Open CFSG.Applications.LeanEval.FiveTransitive.SpClass

set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] (k : ℕ)

/-- Matrix of `x ↦ x + a B(x,w) w`. -/
@[expose] def tvLMat (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (a : K) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K :=
  1 + a • Matrix.vecMulVec w (Jm (k + 1) K *ᵥ w)

theorem tvLMat_mulVec (w x : Fin (k + 1) ⊕ Fin (k + 1) → K) (a : K) :
    tvLMat k w a *ᵥ x = x + (a * B x w) • w := by
  simp [tvLMat, Matrix.add_mulVec, Matrix.smul_mulVec, vmv_mulVec, B, dotProduct_comm, mul_smul]

theorem tvLMat_mul (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (a b : K) :
    tvLMat k w a * tvLMat k w b = tvLMat k w (a + b) := by
  apply matrix_ext_mulVec; intro x
  rw [← Matrix.mulVec_mulVec, tvLMat_mulVec k w x b, tvLMat_mulVec k w _ a, tvLMat_mulVec k w x (a + b),
    B_add_left, B_smul_left, B_self]
  module

theorem tvLMat_zero (w : Fin (k + 1) ⊕ Fin (k + 1) → K) : tvLMat k w 0 = 1 := by
  simp [tvLMat]

/-- `tvLift w a` as an element of `GL`. -/
@[expose] def tvLGL (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (a : K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K where
  val := tvLMat k w a
  inv := tvLMat k w (-a)
  val_inv := by rw [tvLMat_mul, add_neg_cancel, tvLMat_zero]
  inv_val := by rw [tvLMat_mul, neg_add_cancel, tvLMat_zero]

theorem tvLGL_mem (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (a : K) : tvLGL k w a ∈ isoSp (k + 1) K := by
  intro x y
  show B (tvLMat k w a *ᵥ x) (tvLMat k w a *ᵥ y) = B x y
  rw [tvLMat_mulVec, tvLMat_mulVec, B_add_left, B_add_right, B_add_right, B_smul_left, B_smul_right,
    B_smul_right, B_smul_left, B_self, B_skew w y]
  ring

/-- The transvection `x ↦ x + a B(x,w) w` as an element of `Sp`. -/
@[expose] def tvLift (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (a : K) : StatedSp (k + 1) K :=
  ⟨tvLGL k w a, by rw [statedSp_eq]; exact tvLGL_mem k w a⟩

theorem tvLift_mulVec (w x : Fin (k + 1) ⊕ Fin (k + 1) → K) (a : K) :
    (tvLift k w a : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ x = x + (a * B x w) • w :=
  tvLMat_mulVec k w x a

theorem tvLift_mul (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (a b : K) :
    tvLift k w a * tvLift k w b = tvLift k w (a + b) := by
  apply Subtype.ext; apply Units.ext
  exact tvLMat_mul k w a b

theorem tvLift_zero (w : Fin (k + 1) ⊕ Fin (k + 1) → K) : tvLift k w 0 = 1 := by
  apply Subtype.ext; apply Units.ext
  exact tvLMat_zero k w

theorem B_e0_left (w : Fin (k + 1) ⊕ Fin (k + 1) → K) : B (e0 k K) w = w (Sum.inr 0) := by
  rw [B_eq]
  simp [e0, Pi.single_apply]

theorem B_e0_right (w : Fin (k + 1) ⊕ Fin (k + 1) → K) : B w (e0 k K) = - w (Sum.inr 0) := by
  rw [B_skew, B_e0_left]

theorem tvLift_mem_P1g {w : Fin (k + 1) ⊕ Fin (k + 1) → K} (hw : IsW k w) (a : K) :
    tvLift k w a ∈ P1g k K := by
  show vact k _ _ = _
  unfold vact
  rw [tvLift_mulVec, B_e0_left, hw.2]
  simp

theorem conj_tvLift (A : StatedSp (k + 1) K) (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (a : K) :
    A * tvLift k w a * A⁻¹ = tvLift k (vact k A w) a := by
  have hA : (A : GL (Fin (k + 1) ⊕ Fin (k + 1)) K) ∈ isoSp (k + 1) K := by
    rw [← statedSp_eq]; exact A.2
  apply Subtype.ext; apply Units.ext
  apply matrix_ext_mulVec; intro x
  have h := hA ((A⁻¹ : StatedSp (k + 1) K).1.val *ᵥ x) w
  have hAi : (A.1.val * (A⁻¹ : StatedSp (k + 1) K).1.val) = 1 := by
    rw [← Units.val_mul]; simp
  rw [Matrix.mulVec_mulVec, hAi, Matrix.one_mulVec] at h
  show (A.1.val * (tvLift k w a).1.val * (A⁻¹ : StatedSp (k + 1) K).1.val) *ᵥ x = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [tvLift_mulVec k _ x a]
  rw [tvLift_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAi,
    Matrix.one_mulVec, ← h]
  rfl

end CFSG.Applications.LeanEval.FiveTransitive.SpGeo
