module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Mem

/-!
# The unitary involution `τ` of `SL₆(k)` (the `SU₆` embedding)

`τ g = J θ(g⁻¹)ᵀ J⁻¹` with `J` antidiagonal with alternating signs (`J² = -1`).  It sends the simple
elementary matrices `1 + c E_{i,i±1}` to `1 + θ c E_{4-i,4-i±...}`, i.e. reverses the Dynkin chain.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type*} [Field k]

/-- antidiagonal with alternating signs -/
@[expose] def Jm (k : Type*) [Field k] : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of fun a b => if (a : ℕ) + b = 5 then (-1 : k) ^ (a : ℕ) else 0

theorem Jm_mul_neg : Jm k * -Jm k = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num

theorem neg_Jm_mul : -Jm k * Jm k = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> norm_num

variable (θ : k →+* k)

/-- the matrix of `τ g` -/
@[expose] def tauM (g : SL(6, k)) : Matrix (Fin 6) (Fin 6) k :=
  Jm k * (((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k).map θ)ᵀ * -Jm k

theorem det_tauM (g : SL(6, k)) : (tauM θ g).det = 1 := by
  have h1 : (Jm k).det * (-Jm k).det = 1 := by
    rw [← Matrix.det_mul, Jm_mul_neg, Matrix.det_one]
  rw [tauM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  simpa using h1

theorem tauM_mul (g h : SL(6, k)) : tauM θ (g * h) = tauM θ g * tauM θ h := by
  simp only [tauM, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul,
    Matrix.transpose_mul]
  calc Jm k * ((((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k).map θ)ᵀ *
        (((h⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k).map θ)ᵀ) * -Jm k
      = Jm k * (((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k).map θ)ᵀ * (-Jm k * Jm k) *
        (((h⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k).map θ)ᵀ * -Jm k := by
        rw [neg_Jm_mul]; simp only [mul_assoc, mul_one]
    _ = _ := by simp only [mul_assoc]

theorem tauM_one : tauM θ (1 : SL(6, k)) = 1 := by
  simp only [tauM, inv_one, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.map_one θ (map_zero θ) (map_one θ), Matrix.transpose_one, mul_one, Jm_mul_neg]

/-- `τ : SL₆(k) →* SL₆(k)` -/
@[expose] def tau : SL(6, k) →* SL(6, k) where
  toFun g := ⟨tauM θ g, det_tauM θ g⟩
  map_one' := Subtype.ext (tauM_one θ)
  map_mul' g h := Subtype.ext (tauM_mul θ g h)

theorem tau_val (g : SL(6, k)) : ((tau θ g : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) = tauM θ g := rfl

end CFSG.LeanEval.Ore.TwistedE6Core
