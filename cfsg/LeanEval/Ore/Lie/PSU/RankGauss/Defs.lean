module

public import Mathlib
public import LeanEval.Ore.Lie.PSU.Three.EG

/-!
# SU_n rank induction: definitions

The adjoint `adjN` for the hermitian form on `K^n`, the unitary group `Un` and `SUn`, and the fact that `Un` normalises `SUn` and the commutator-in predicate `IsCommIn`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K]

/-- conjugate transpose with respect to `σ` -/
@[expose] def adjN {n : ℕ} (σ : K →+* K) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (M.map σ)ᵀ

theorem adjN_mul {n : ℕ} (σ : K →+* K) (A B : Matrix (Fin n) (Fin n) K) :
    adjN σ (A * B) = adjN σ B * adjN σ A := by
  have : (A * B).map σ = A.map σ * B.map σ := by
    ext i j; simp [Matrix.mul_apply, map_sum]
  simp [adjN, this, Matrix.transpose_mul]

theorem adjN_one {n : ℕ} (σ : K →+* K) : adjN σ (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  simp [adjN]

/-- The antidiagonal Hermitian form `J_n`. -/
@[expose] def Jn (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i.val + j.val + 1 = n then 1 else 0

/-- The unitary group `U_n(J_n)` relative to `σ`. -/
@[expose] def Un (σ : K →+* K) (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {A | adjN σ (A : Matrix (Fin n) (Fin n) K) * Jn n * (A : Matrix (Fin n) (Fin n) K) = Jn n}
  one_mem' := by simp [adjN_one]
  mul_mem' := by
    rintro A B hA hB
    simp only [Set.mem_setOf_eq, Units.val_mul, adjN_mul]
    calc adjN σ (B : Matrix (Fin n) (Fin n) K) * adjN σ (A : Matrix (Fin n) (Fin n) K) * Jn n *
        ((A : Matrix (Fin n) (Fin n) K) * (B : Matrix (Fin n) (Fin n) K))
        = adjN σ (B : Matrix (Fin n) (Fin n) K) * (adjN σ (A : Matrix (Fin n) (Fin n) K) * Jn n *
          (A : Matrix (Fin n) (Fin n) K)) * (B : Matrix (Fin n) (Fin n) K) := by
          simp only [Matrix.mul_assoc]
      _ = Jn n := by rw [hA, hB]
  inv_mem' := by
    rintro A hA
    have h1 : (A : Matrix (Fin n) (Fin n) K) * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = 1 := by rw [← Units.val_mul]; simp
    have h2 : adjN σ ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
        adjN σ (A : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← adjN_mul, h1, adjN_one]
    show adjN σ ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Jn n *
      ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Jn n
    calc adjN σ ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Jn n *
        ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = adjN σ ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          (adjN σ (A : Matrix (Fin n) (Fin n) K) * Jn n * (A : Matrix (Fin n) (Fin n) K)) *
          ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
          have hA' : adjN σ (A : Matrix (Fin n) (Fin n) K) * Jn n *
            (A : Matrix (Fin n) (Fin n) K) = Jn n := hA
          rw [hA']
      _ = (adjN σ ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
          adjN σ (A : Matrix (Fin n) (Fin n) K)) * Jn n *
          ((A : Matrix (Fin n) (Fin n) K) * ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) := by
          simp only [Matrix.mul_assoc]
      _ = Jn n := by rw [h2, h1]; simp

/-- The special unitary group `SU_n(J_n)`. -/
@[expose] def SUn (σ : K →+* K) (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {A | A ∈ Un σ n ∧ (A : Matrix (Fin n) (Fin n) K).det = 1}
  one_mem' := ⟨(Un σ n).one_mem, by simp⟩
  mul_mem' := by
    rintro A B ⟨hA, dA⟩ ⟨hB, dB⟩
    exact ⟨(Un σ n).mul_mem hA hB, by simp [dA, dB]⟩
  inv_mem' := by
    rintro A ⟨hA, dA⟩
    refine ⟨(Un σ n).inv_mem hA, ?_⟩
    have : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det *
        (A : Matrix (Fin n) (Fin n) K).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul]; simp
    rwa [dA, mul_one] at this

theorem mem_SUn {σ : K →+* K} {n : ℕ} {A : GL (Fin n) K} :
    A ∈ SUn σ n ↔ adjN σ (A : Matrix (Fin n) (Fin n) K) * Jn n * (A : Matrix (Fin n) (Fin n) K) = Jn n ∧
      (A : Matrix (Fin n) (Fin n) K).det = 1 := Iff.rfl

/-- scalar elements -/
@[expose] def IsScalar {n : ℕ} (g : GL (Fin n) K) : Prop :=
  ∃ s : K, (g : Matrix (Fin n) (Fin n) K) = s • (1 : Matrix (Fin n) (Fin n) K)

/-- conjugation by an element normalising `H` preserves `IsCommIn`. -/
theorem _root_.CFSG.LeanEval.Ore.SU3.IsCommIn.conj_normalizes {G : Type*} [Group G] {H : Subgroup G}
    {g : G} (hg : CFSG.LeanEval.Ore.SU3.IsCommIn H g) {c : G} (hc : ∀ x ∈ H, c * x * c⁻¹ ∈ H)
    (hc' : ∀ x ∈ H, c⁻¹ * x * c ∈ H) : CFSG.LeanEval.Ore.SU3.IsCommIn H (c * g * c⁻¹) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hg
  refine ⟨c * a * c⁻¹, hc a ha, c * b * c⁻¹, hc b hb, by group⟩

theorem Un_normalizes_SUn (σ : K →+* K) (n : ℕ) {c : GL (Fin n) K} (hc : c ∈ Un σ n)
    {x : GL (Fin n) K} (hx : x ∈ SUn σ n) : c * x * c⁻¹ ∈ SUn σ n := by
  refine ⟨(Un σ n).mul_mem ((Un σ n).mul_mem hc hx.1) ((Un σ n).inv_mem hc), ?_⟩
  have h : ((c * x * c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det =
      (x : Matrix (Fin n) (Fin n) K).det := by
    have h1 : (c : Matrix (Fin n) (Fin n) K).det *
        ((c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul]; simp
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
    calc _ = ((c : Matrix (Fin n) (Fin n) K).det *
        ((c⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det) * (x : Matrix (Fin n) (Fin n) K).det := by ring
      _ = _ := by rw [h1, one_mul]
  rw [h]; exact hx.2

end CFSG.LeanEval.Ore.SUn
