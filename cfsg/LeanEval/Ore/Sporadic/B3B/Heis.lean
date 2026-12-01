module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-!
# Heisenberg group over `𝔽₃` (symmetric coordinates)

For an alternating bilinear form `B` on an `𝔽₃`-space `V`: `Heis B = V × 𝔽₃` with
`(v,a)(w,b) = (v+w, a+b+2B(v,w))`.  For `B` nondegenerate (`dim V = 2n`) this is the extraspecial group
`3^{1+2n}_+`: `[(v,a),(w,b)] = (0, B(v,w))` (as `4 = 1` in `𝔽₃`), centre `{(0,a)}`.
-/

public section

namespace CFSG.LeanEval.Ore.B3B

abbrev F3 := ZMod 3

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- an alternating bilinear form on an `𝔽₃`-space -/
structure AltForm (V : Type*) [AddCommGroup V] [Module F3 V] where
  B : V →ₗ[F3] V →ₗ[F3] F3
  alt : ∀ v, B v v = 0

variable {V : Type*} [AddCommGroup V] [Module F3 V]

/-- the underlying set of the Heisenberg group of `A` -/
@[ext] structure Heis (A : AltForm V) where
  v : V
  a : F3

namespace Heis

variable {A : AltForm V}

theorem skew (v w : V) : A.B w v = - A.B v w := by
  have h := A.alt (v + w)
  simp only [map_add, LinearMap.add_apply, A.alt v, A.alt w] at h
  linear_combination h

instance : Mul (Heis A) := ⟨fun x y => ⟨x.v + y.v, x.a + y.a + 2 * A.B x.v y.v⟩⟩
instance : One (Heis A) := ⟨⟨0, 0⟩⟩
instance : Inv (Heis A) := ⟨fun x => ⟨-x.v, -x.a⟩⟩

theorem mul_def (x y : Heis A) : x * y = ⟨x.v + y.v, x.a + y.a + 2 * A.B x.v y.v⟩ := rfl
theorem one_def : (1 : Heis A) = ⟨0, 0⟩ := rfl
theorem inv_def (x : Heis A) : x⁻¹ = ⟨-x.v, -x.a⟩ := rfl

instance : Group (Heis A) where
  mul_assoc x y z := by
    ext
    · simp [mul_def, add_assoc]
    · simp [mul_def, map_add, LinearMap.add_apply]; ring
  one_mul x := by ext <;> simp [mul_def, one_def]
  mul_one x := by ext <;> simp [mul_def, one_def]
  inv_mul_cancel x := by
    ext
    · simp [mul_def, inv_def, one_def]
    · simp [mul_def, inv_def, one_def, A.alt]

/-- the centre generator `z = (0,1)` and the central elements `(0,c)` -/
@[expose] def cen (c : F3) : Heis A := ⟨0, c⟩

theorem cen_mul (c : F3) (x : Heis A) : cen c * x = ⟨x.v, c + x.a⟩ := by
  ext <;> simp [mul_def, cen]

theorem mul_cen (x : Heis A) (c : F3) : x * cen c = ⟨x.v, x.a + c⟩ := by
  ext <;> simp [mul_def, cen]

theorem cen_central (c : F3) (x : Heis A) : cen c * x = x * cen c := by
  rw [cen_mul, mul_cen, add_comm]

/-- commutator formula: `x y = y x · (0, B(x.v, y.v))` -/
theorem mul_comm_cen (x y : Heis A) : x * y = (y * x) * cen (A.B x.v y.v) := by
  rw [mul_cen]
  ext
  · simp [mul_def, add_comm]
  · simp only [mul_def]
    have := skew (A := A) x.v y.v
    rw [this]
    have h3 : (3 : F3) = 0 := by decide
    linear_combination (A.B x.v y.v) * h3

end Heis

end CFSG.LeanEval.Ore.B3B
