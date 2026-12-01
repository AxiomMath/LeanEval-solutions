module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# A concrete model `F4` of the field with four elements (decidable)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

/-- the field with four elements: `0, 1, ω, ω²` -/
inductive F4 | z | o | w | v
  deriving DecidableEq

instance : Fintype F4 := ⟨{F4.z, F4.o, F4.w, F4.v}, fun x => by cases x <;> simp⟩

namespace F4

@[expose] def add : F4 → F4 → F4
  | z, x => x | x, z => x
  | o, o => z | o, w => v | o, v => w
  | w, o => v | w, w => z | w, v => o
  | v, o => w | v, w => o | v, v => z

@[expose] def mul : F4 → F4 → F4
  | z, _ => z | _, z => z
  | o, x => x | x, o => x
  | w, w => v | w, v => o
  | v, w => o | v, v => w

@[expose] def neg : F4 → F4 := fun x => x

@[expose] def inv : F4 → F4
  | z => z | o => o | w => v | v => w

instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Neg F4 := ⟨neg⟩
instance : Zero F4 := ⟨z⟩
instance : One F4 := ⟨o⟩
instance : Inv F4 := ⟨inv⟩

instance : Field F4 :=
  Field.ofMinimalAxioms (K := F4)
    (add_assoc := by decide) (zero_add := by decide) (neg_add_cancel := by decide)
    (mul_assoc := by decide) (mul_comm := by decide) (one_mul := by decide)
    (left_distrib := by decide) (exists_pair_ne := ⟨z, o, by decide⟩)
    (mul_inv_cancel := by decide) (inv_zero := by decide)

end F4

end CFSG.LeanEval.Ore.SUn.Cell
