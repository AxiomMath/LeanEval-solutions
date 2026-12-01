module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Prod

/-!
# `F₉ = F₃[ι]`, `ι² = -1`, as a decidable ring (kernel evaluation of `27 × 27` matrix identities), T3-F
-/

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

/-- `F₉` as pairs `a + b ι` over `ZMod 3` -/
@[ext] structure F9 where
  a : ZMod 3
  b : ZMod 3

namespace F9

instance : DecidableEq F9 := fun x y =>
  decidable_of_iff (x.a = y.a ∧ x.b = y.b)
    ⟨fun h => F9.ext h.1 h.2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

instance : Fintype F9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun x => (x.a, x.b),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance : Zero F9 := ⟨⟨0, 0⟩⟩
instance : One F9 := ⟨⟨1, 0⟩⟩
instance : Add F9 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F9 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul F9 := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

/-- the imaginary unit -/
@[expose] def ι : F9 := ⟨0, 1⟩

instance : CommRing F9 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem cube_cube (x : F9) : x * x * x * (x * x * x) * (x * x * x) = x := by revert x; decide

theorem three_eq (x : F9) : x + x + x = 0 := by revert x; decide

end F9
end CFSG.LeanEval.Ore.ThreeFpf
