module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Tactic.Ring

/-! # A group with a central element of infinite order that is a commutator (node `kt-qss`) -/

public section

namespace NikolovSegal.KeyThm.QSS

universe u

/-- The integer Heisenberg group. -/
@[ext] structure HeisInt where
  a : ℤ
  b : ℤ
  c : ℤ

namespace HeisInt

instance : Mul HeisInt := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One HeisInt := ⟨⟨0, 0, 0⟩⟩
instance : Inv HeisInt := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] lemma mul_a (x y : HeisInt) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : HeisInt) : (x * y).b = x.b + y.b := rfl
@[simp] lemma mul_c (x y : HeisInt) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] lemma one_a : (1 : HeisInt).a = 0 := rfl
@[simp] lemma one_b : (1 : HeisInt).b = 0 := rfl
@[simp] lemma one_c : (1 : HeisInt).c = 0 := rfl
@[simp] lemma inv_a (x : HeisInt) : (x⁻¹).a = -x.a := rfl
@[simp] lemma inv_b (x : HeisInt) : (x⁻¹).b = -x.b := rfl
@[simp] lemma inv_c (x : HeisInt) : (x⁻¹).c = -x.c + x.a * x.b := rfl

instance : Group HeisInt where
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by ext <;> simp <;> ring

lemma pow_eq (n : ℕ) : ((⟨0, 0, 1⟩ : HeisInt) ^ n) = ⟨0, 0, n⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp

end HeisInt

/-- The integer Heisenberg group (any group with the properties below will do):
a group `G₁` with elements `ξ η z`, `z` central of infinite order, `[ξ, η] = z`. -/
theorem exists_heis : ∃ (G₁ : Type u) (_ : Group G₁) (ξ η z : G₁),
    (∀ g : G₁, Commute z g) ∧ (∀ n : ℕ, 0 < n → z ^ n ≠ 1) ∧ ξ⁻¹ * η⁻¹ * ξ * η = z := by
  refine ⟨ULift.{u} HeisInt, inferInstance, ⟨⟨1, 0, 0⟩⟩, ⟨⟨0, 1, 0⟩⟩, ⟨⟨0, 0, 1⟩⟩, ?_, ?_, ?_⟩
  · intro g
    apply ULift.ext
    show (⟨0, 0, 1⟩ : HeisInt) * g.down = g.down * ⟨0, 0, 1⟩
    ext <;> simp [add_comm]
  · intro n hn h
    have h2 : ((⟨0, 0, 1⟩ : HeisInt) ^ n) = 1 := congrArg ULift.down h
    rw [HeisInt.pow_eq] at h2
    have := congrArg HeisInt.c h2
    simp at this
    omega
  · apply ULift.ext
    show (⟨1, 0, 0⟩ : HeisInt)⁻¹ * (⟨0, 1, 0⟩ : HeisInt)⁻¹ * ⟨1, 0, 0⟩ * ⟨0, 1, 0⟩ = ⟨0, 0, 1⟩
    ext <;> simp

end NikolovSegal.KeyThm.QSS
