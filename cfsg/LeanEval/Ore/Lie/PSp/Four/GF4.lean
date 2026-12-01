module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# A computable model of `𝔽₄`

`GF4` is `𝔽₂[ω]/(ω² + ω + 1)`, an element `a + b ω` being the pair `(a, b)`. All operations are
given by explicit formulas, so that the kernel can evaluate matrices over it.
-/

public section

namespace CFSG.LeanEval.Ore.PSp4

/-- The field `𝔽₄`, as pairs of elements of `ZMod 2`. -/
@[ext] structure GF4 where
  a : ZMod 2
  b : ZMod 2

@[expose] instance : DecidableEq GF4 := fun x y =>
  decidable_of_iff (x.a = y.a ∧ x.b = y.b) (by
    cases x; cases y; simp)

namespace GF4

@[expose] instance : Fintype GF4 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.a, x.b), fun _ => rfl, fun _ => rfl⟩

@[expose] def add (x y : GF4) : GF4 := ⟨x.a + y.a, x.b + y.b⟩
@[expose] def mul (x y : GF4) : GF4 := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
@[expose] def inv (x : GF4) : GF4 :=
  if x = ⟨0, 0⟩ then ⟨0, 0⟩ else ⟨x.a + x.b, x.b⟩

@[expose] instance : Zero GF4 := ⟨⟨0, 0⟩⟩
@[expose] instance : One GF4 := ⟨⟨1, 0⟩⟩
@[expose] instance : Add GF4 := ⟨add⟩
@[expose] instance : Mul GF4 := ⟨mul⟩
@[expose] instance : Neg GF4 := ⟨fun x => x⟩
@[expose] instance : Sub GF4 := ⟨add⟩
@[expose] instance : Inv GF4 := ⟨inv⟩

/-- The generator `ω`. -/
@[expose] def ω : GF4 := ⟨0, 1⟩

theorem add_def (x y : GF4) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem mul_def (x y : GF4) : x * y = ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩ := rfl

@[expose] instance : Field GF4 where
  add := (· + ·)
  add_assoc := by decide +kernel
  zero := 0
  zero_add := by decide +kernel
  add_zero := by decide +kernel
  nsmul := nsmulRec
  neg := (- ·)
  zsmul := zsmulRec
  neg_add_cancel := by decide +kernel
  add_comm := by decide +kernel
  mul := (· * ·)
  left_distrib := by decide +kernel
  right_distrib := by decide +kernel
  zero_mul := by decide +kernel
  mul_zero := by decide +kernel
  mul_assoc := by decide +kernel
  one := 1
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  mul_comm := by decide +kernel
  inv := Inv.inv
  div := fun x y => x * y⁻¹
  div_eq_mul_inv := fun _ _ => rfl
  mul_inv_cancel := by decide +kernel
  inv_zero := by decide +kernel
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  exists_pair_ne := ⟨0, 1, by decide +kernel⟩
  nnratCast_def := fun _ => rfl

theorem card : Nat.card GF4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

end GF4

end CFSG.LeanEval.Ore.PSp4
