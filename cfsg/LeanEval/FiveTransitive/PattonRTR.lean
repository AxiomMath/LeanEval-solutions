module

public import LeanEval.FiveTransitive.PattonV
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Matrix

variable {F : Type} [Field F] {r : ℕ}

/-- Coordinates of `Vz`: forget the (vanishing) `0`-th entry. -/
def vzEquiv (r : ℕ) (F : Type) [Field F] : Vz r F ≃ₗ[F] (Fin (r + 1) → F) where
  toFun φ := fun i => (φ : Fin (r + 2) → F) i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨Fin.cons (α := fun _ => F) 0 v, by simp [mem_Vz]⟩
  left_inv φ := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [mem_Vz.mp φ.2]
    · simp
  right_inv v := by
    funext i
    simp

/-- The block matrix `diag(1, Mᵀ)`. -/
def hMat (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => F) (Fin.cases (motive := fun _ => F) 1 (fun _ => 0) j)
      (fun i' => Fin.cases (motive := fun _ => F) 0 (fun j' => M j' i') j) i

@[simp] theorem hMat_zero_zero (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) : hMat M 0 0 = 1 := rfl
@[simp] theorem hMat_zero_succ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (j : Fin (r + 1)) :
    hMat M 0 j.succ = 0 := rfl
@[simp] theorem hMat_succ_zero (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (i : Fin (r + 1)) :
    hMat M i.succ 0 = 0 := rfl
@[simp] theorem hMat_succ_succ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (i j : Fin (r + 1)) :
    hMat M i.succ j.succ = M j i := rfl

theorem hMat_det (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) : det (hMat M) = det M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [hMat_zero_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have : (hMat M).submatrix Fin.succ Fin.succ = M.transpose := by
    ext i j
    simp
  simp [this]

theorem vecMul_hMat_zero (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (φ : Fin (r + 2) → F) :
    (φ ᵥ* hMat M) 0 = φ 0 := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

theorem vecMul_hMat_succ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (φ : Fin (r + 2) → F)
    (j : Fin (r + 1)) :
    (φ ᵥ* hMat M) j.succ = ∑ i, M j i * φ i.succ := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, mul_comm]

theorem hMat_mulVec_e0 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) :
    hMat M *ᵥ e0 r F = e0 r F := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Matrix.mulVec, dotProduct, e0, Fin.sum_univ_succ]
  · simp [Matrix.mulVec, dotProduct, e0, Fin.sum_univ_succ]

theorem exists_conj_eq_aux (ℓ : Vz r F ≃ₗ[F] Vz r F) (hℓ : LinearEquiv.det ℓ = 1) :
    ∃ g : SL r F, ∀ φ : Vz r F, g * tau φ * g⁻¹ = tau (ℓ φ) := by
  classical
  have hdet : LinearMap.det (ℓ : Vz r F →ₗ[F] Vz r F) = 1 := by
    rw [← LinearEquiv.coe_det, hℓ]; rfl
  set e := vzEquiv r F
  set ℓ' : (Fin (r + 1) → F) →ₗ[F] (Fin (r + 1) → F) :=
    (e : Vz r F →ₗ[F] _).comp ((ℓ : Vz r F →ₗ[F] Vz r F).comp (e.symm : _ →ₗ[F] Vz r F)) with hℓ'
  set M := LinearMap.toMatrix' ℓ' with hM
  have hMdet : det M = 1 := by
    rw [hM, LinearMap.det_toMatrix', hℓ', LinearMap.det_conj, hdet]
  let hSL : SL r F := ⟨hMat M, by rw [hMat_det, hMdet]⟩
  have hvec : ∀ φ : Vz r F, (φ : Fin (r + 2) → F) ᵥ* hMat M = ((ℓ φ : Vz r F) : Fin (r + 2) → F) := by
    intro φ
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [vecMul_hMat_zero, mem_Vz.mp φ.2, mem_Vz.mp (ℓ φ).2]
    · rw [vecMul_hMat_succ]
      have h2 : ℓ' (e φ) = e (ℓ φ) := by simp [hℓ']
      have h1 : (M *ᵥ e φ) j = e (ℓ φ) j := by rw [hM, LinearMap.toMatrix'_mulVec, h2]
      simpa [Matrix.mulVec, dotProduct, e, vzEquiv] using h1
  have key : ∀ φ : Vz r F, tau φ * hSL = hSL * tau (ℓ φ) := by
    intro φ
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [tau_val, tauMat, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one,
      Matrix.vecMulVec_mul, Matrix.mul_vecMulVec]
    have hcoe : (hSL : Matrix (Fin (r + 2)) (Fin (r + 2)) F) = hMat M := rfl
    rw [hcoe, hvec, hMat_mulVec_e0]
  refine ⟨hSL⁻¹, fun φ => ?_⟩
  rw [inv_inv, mul_assoc, key, ← mul_assoc, inv_mul_cancel, one_mul]

end CFSG.Applications.LeanEval.FiveTransitive.Patton
