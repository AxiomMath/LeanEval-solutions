module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Matrix

variable {F : Type} [Field F] {r : ℕ}

/-- The first standard basis vector. -/
def e0 (r : ℕ) (F : Type) [Field F] : Fin (r + 2) → F := Pi.single 0 1

/-- Row vectors with vanishing `0`-th entry (an `F`-subspace of dimension `r + 1`). -/
def Vz (r : ℕ) (F : Type) [Field F] : Submodule F (Fin (r + 2) → F) where
  carrier := {φ | φ 0 = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c a ha; simp_all

theorem mem_Vz {φ : Fin (r + 2) → F} : φ ∈ Vz r F ↔ φ 0 = 0 := Iff.rfl

theorem det_one_add_e0 {φ : Fin (r + 2) → F} (hφ : φ ∈ Vz r F) :
    det (1 + vecMulVec (e0 r F) φ : Matrix (Fin (r + 2)) (Fin (r + 2)) F) = 1 := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  simp [e0, mem_Vz.mp hφ, dotProduct_single]

abbrev SL (r : ℕ) (F : Type) [Field F] := Matrix.SpecialLinearGroup (Fin (r + 2)) F

/-- The matrix `1 + e₀ φᵀ`. -/
def tauMat (φ : Fin (r + 2) → F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F :=
  1 + vecMulVec (e0 r F) φ

theorem tauMat_mul {φ ψ : Fin (r + 2) → F} (hφ : φ ∈ Vz r F) :
    tauMat φ * tauMat ψ = tauMat (φ + ψ) := by
  have h0 : φ ⬝ᵥ e0 r F = 0 := by simp [e0, dotProduct_single, mem_Vz.mp hφ]
  simp only [tauMat, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, vecMulVec_mul_vecMulVec, h0,
    zero_smul, vecMulVec_zero, add_zero]
  ext i j
  simp [vecMulVec_apply, mul_add]
  abel

/-- The element `1 + e₀ φᵀ` of `SL`. -/
def tau (φ : Vz r F) : SL r F := ⟨tauMat (φ : Fin (r + 2) → F), det_one_add_e0 φ.2⟩

@[simp] theorem tau_val (φ : Vz r F) : ((tau φ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) =
    tauMat (φ : Fin (r + 2) → F) := rfl

theorem tau_add (φ ψ : Vz r F) : tau (φ + ψ) = tau φ * tau ψ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact (tauMat_mul φ.2).symm

theorem tau_zero : tau (0 : Vz r F) = 1 := by
  apply Subtype.ext
  simp [tau, tauMat]

theorem tau_injective : Function.Injective (tau : Vz r F → SL r F) := by
  intro φ ψ h
  have := congrArg (fun g : SL r F => (g : Matrix (Fin (r + 2)) (Fin (r + 2)) F) 0) h
  ext j
  have := congrFun this j
  simpa [tauMat, vecMulVec_apply, e0] using this

/-- The abelian group `V` of transvections with centre `e₀`. -/
def tauHom (r : ℕ) (F : Type) [Field F] : Multiplicative (Vz r F) →* SL r F where
  toFun φ := tau (Multiplicative.toAdd φ)
  map_one' := tau_zero
  map_mul' a b := tau_add _ _

end CFSG.Applications.LeanEval.FiveTransitive.Patton
