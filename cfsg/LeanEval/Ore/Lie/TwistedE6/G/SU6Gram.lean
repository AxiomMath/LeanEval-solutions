module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Unit
public import CFSG.ClassicalGroups.UnitaryFlag.GramForm
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryTransvectionGeneration

/-!
# `SU6 θ` is the special unitary group of the hyperbolic Gram matrix (char 2)

For `char k = 2`, `|k| = 16`, `θ = x ↦ x^4`: `Jm k = Gc k` (the antidiagonal of ones) and
`g ∈ SU6 θ ↔ θ(g)ᵀ Gc g = Gc`.  This lets us use the corpus generation theorem for
unitary groups by transvections.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LocalAnalysis.ComponentInitial CFSG.ClassicalGroups.UnitaryFlag Matrix
open scoped MatrixGroups

variable {k : Type} [Field k] {θ : k →+* k}

/-- the hyperbolic Gram matrix: antidiagonal ones -/
@[expose] def Gc (k : Type*) [Field k] : Matrix (Fin 6) (Fin 6) k :=
  Matrix.of fun a b => if (a : ℕ) + b = 5 then 1 else 0

theorem neg_M_char2 (h2 : (2 : k) = 0) (M : Matrix (Fin 6) (Fin 6) k) : -M = M := by
  ext x y; simp [neg_eq_self_char2 h2]

theorem Jm_eq_Gc (h2 : (2 : k) = 0) : Jm k = Gc k := by
  ext a b
  simp only [Jm, Gc, Matrix.of_apply]
  split_ifs
  · exact (by rw [neg_one_pow_eq_pow_mod_two]; rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
      simp [h, neg_eq_self_char2 h2])
  · rfl

theorem Gc_mul_self : Gc k * Gc k = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Gc, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem Gc_hermitian (h : UnitaryFieldData 2 2 k) : ((Gc k).map h.bar)ᵀ = Gc k := by
  ext a b
  simp only [Gc, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h1 h2 h2 <;> first | omega | simp

theorem det_Gc (h2 : (2 : k) = 0) : (Gc k).det ≠ 0 := by
  have : (Gc k).det * (Gc k).det = 1 := by rw [← Matrix.det_mul, Gc_mul_self, Matrix.det_one]
  intro h0; rw [h0] at this; simp at this

theorem mem_SU6_iff (h2 : (2 : k) = 0) (g : SL(6, k)) :
    g ∈ SU6 θ ↔ ((g : Matrix (Fin 6) (Fin 6) k).map θ)ᵀ * Gc k * (g : Matrix (Fin 6) (Fin 6) k) =
      Gc k := by
  set M : Matrix (Fin 6) (Fin 6) k := (g : Matrix (Fin 6) (Fin 6) k) with hM
  set A : Matrix (Fin 6) (Fin 6) k := (M.map θ)ᵀ with hA
  set A' : Matrix (Fin 6) (Fin 6) k := (((g⁻¹ : SL(6, k)) : Matrix (Fin 6) (Fin 6) k).map θ)ᵀ with hA'
  have h1 : A * A' = 1 := by
    rw [hA, hA', ← Matrix.transpose_mul, ← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.map_one θ (map_zero θ) (map_one θ),
      Matrix.transpose_one]
  have h1' : A' * A = 1 := by
    rw [hA, hA', ← Matrix.transpose_mul, ← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.map_one θ (map_zero θ) (map_one θ),
      Matrix.transpose_one]
  have hG := Gc_mul_self (k := k)
  have htau : ((tau θ g : SL(6, k)) : Matrix (Fin 6) (Fin 6) k) = Gc k * A' * Gc k := by
    rw [tau_val, tauM, Jm_eq_Gc h2, neg_M_char2 h2]
  have key : tau θ g = g ↔ Gc k * A' * Gc k = M :=
    ⟨fun e => by rw [← htau]; exact congrArg Subtype.val e,
     fun e => Subtype.ext (by rw [htau]; exact e)⟩
  show tau θ g = g ↔ _
  rw [key]
  constructor
  · intro e
    calc A * Gc k * M = A * Gc k * (Gc k * A' * Gc k) := by rw [e]
      _ = (A * (Gc k * Gc k)) * A' * Gc k := by simp only [Matrix.mul_assoc]
      _ = Gc k := by rw [hG, Matrix.mul_one, h1, Matrix.one_mul]
  · intro e
    have e2 : Gc k * M = A' * Gc k := by
      calc Gc k * M = (A' * A) * (Gc k * M) := by rw [h1', Matrix.one_mul]
        _ = A' * (A * Gc k * M) := by simp only [Matrix.mul_assoc]
        _ = A' * Gc k := by rw [e]
    calc Gc k * A' * Gc k = Gc k * (A' * Gc k) := by rw [Matrix.mul_assoc]
      _ = Gc k * (Gc k * M) := by rw [e2]
      _ = M := by rw [← Matrix.mul_assoc, hG, Matrix.one_mul]

end CFSG.LeanEval.Ore.TwistedE6Core
