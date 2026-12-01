module

public import LeanEval.Ore.Sporadic.M3B.UPure2
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# From matrices preserving `A M Aᵀ = M` to the linear-algebra setting of `UPure`

The space is `V = Fin 12 → 𝔽₃` and the form is `B u v = u ⬝ᵥ Mi *ᵥ v`, where `Mi = M⁻¹`. A matrix `A`
acts by `v ↦ A *ᵥ v` (`Matrix.GeneralLinearGroup.toLin`). If `A M Aᵀ = M`, then `Aᵀ Mi A = Mi`, so `A`
preserves `B`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The bilinear form `u ⬝ᵥ Mi *ᵥ v`. -/
noncomputable def matForm (Mi : Matrix n n K) : LinearMap.BilinForm K (n → K) := Matrix.toBilin' Mi

theorem matForm_apply (Mi : Matrix n n K) (u v : n → K) : matForm Mi u v = u ⬝ᵥ (Mi *ᵥ v) :=
  Matrix.toBilin'_apply' Mi u v

theorem matForm_alt {Mi : Matrix n n K} (h : Miᵀ = -Mi) : Alt (matForm Mi) := by
  intro v
  have h1 : matForm Mi v v = -matForm Mi v v := by
    rw [matForm_apply]
    calc v ⬝ᵥ (Mi *ᵥ v) = (v ᵥ* Mi) ⬝ᵥ v := dotProduct_mulVec _ _ _
      _ = (Miᵀ *ᵥ v) ⬝ᵥ v := by rw [mulVec_transpose]
      _ = (-Mi *ᵥ v) ⬝ᵥ v := by rw [h]
      _ = -(v ⬝ᵥ (Mi *ᵥ v)) := by rw [neg_mulVec, neg_dotProduct, dotProduct_comm]
  have h2 : (2 : K) * matForm Mi v v = 0 := by rw [two_mul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
  have h3 : (2 : K) ≠ 0 := by decide
  exact (mul_eq_zero.mp h2).resolve_left h3

theorem matForm_nondeg {M Mi : Matrix n n K} (h : Mi * M = 1) : NondegOn (matForm Mi) ⊤ := by
  intro u _ hu
  have hz : u ᵥ* Mi = 0 := by
    funext j
    have := hu (Pi.single j 1) Submodule.mem_top
    rw [matForm_apply, dotProduct_mulVec, dotProduct_single, mul_one] at this
    exact this
  calc u = u ᵥ* (Mi * M) := by rw [h, vecMul_one]
    _ = 0 := by rw [← vecMul_vecMul, hz, zero_vecMul]

theorem transpose_mul_inv_mul {M Mi A : Matrix n n K} (hM : M * Mi = 1) (hA : IsUnit A)
    (h : A * M * Aᵀ = M) : Aᵀ * Mi * A = Mi := by
  have hMi : Mi * M = 1 := mul_eq_one_comm.mp hM
  have hAt : IsUnit Aᵀ := (isUnit_transpose A).mpr hA
  have h1 : Aᵀ * Mi * A * M * Aᵀ = Aᵀ := by
    rw [mul_assoc (Aᵀ * Mi * A), mul_assoc (Aᵀ * Mi), mul_assoc Aᵀ, ← mul_assoc A, h, hMi, mul_one]
  have h2 : Aᵀ * Mi * A * M = 1 :=
    hAt.mul_right_cancel (by rw [h1, one_mul])
  calc Aᵀ * Mi * A = Aᵀ * Mi * A * (M * Mi) := by rw [hM, mul_one]
    _ = Mi := by rw [← mul_assoc, h2, one_mul]

theorem matForm_pres {M Mi : Matrix n n K} (hM : M * Mi = 1) (A : GL n K)
    (h : (A : Matrix n n K) * M * (A : Matrix n n K)ᵀ = M) :
    Pres (matForm Mi) ((Matrix.GeneralLinearGroup.toLin A : (n → K) →ₗ[K] (n → K))) := by
  intro u v
  have hT := transpose_mul_inv_mul hM (Units.isUnit A) h
  show matForm Mi (Matrix.toLin' (A : Matrix n n K) u) (Matrix.toLin' (A : Matrix n n K) v) = _
  have key : ∀ (B : Matrix n n K) (x w : n → K), (B *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (Bᵀ *ᵥ w) := by
    intro B x w
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [matForm_apply, matForm_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, key,
    mulVec_mulVec, mulVec_mulVec, hT]

end CFSG.LeanEval.Ore.M3B.UPure
