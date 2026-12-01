module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Basic

/-!
# `F₄` as a decidable ring (for kernel evaluation of `27 × 27` matrix identities), item T2-F
-/

public section

namespace CFSG.LeanEval.Ore.TwoFpf

/-- `F₄ = {0, 1, ω, ω + 1}` -/
inductive F4 | z | o | w | v
  deriving DecidableEq

namespace F4

@[expose] def add : F4 → F4 → F4
  | z, a => a | a, z => a
  | o, o => z | o, w => v | o, v => w
  | w, o => v | w, w => z | w, v => o
  | v, o => w | v, w => o | v, v => z

@[expose] def mul : F4 → F4 → F4
  | z, _ => z | _, z => z
  | o, a => a | a, o => a
  | w, w => v | w, v => o
  | v, w => o | v, v => w

instance : Fintype F4 where
  elems := ⟨↑[z, o, w, v], by decide⟩
  complete x := by cases x <;> decide

instance : Zero F4 := ⟨z⟩
instance : One F4 := ⟨o⟩
instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Neg F4 := ⟨id⟩

instance : CommRing F4 where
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

end F4
end CFSG.LeanEval.Ore.TwoFpf
