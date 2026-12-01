module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The field with four elements, as a computable type (for `decide +kernel` tables)

`F4.z = 0`, `F4.o = 1`, `F4.w = ω`, `F4.w1 = ω + 1 = ω²`, with `ω² = ω + 1`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q2

inductive F4 : Type
  | z | o | w | w1
  deriving DecidableEq

instance : Fintype F4 := ⟨{F4.z, F4.o, F4.w, F4.w1}, fun x => by cases x <;> simp⟩

namespace F4

@[expose] def add : F4 → F4 → F4
  | z, x => x
  | x, z => x
  | o, o => z
  | o, w => w1
  | o, w1 => w
  | w, o => w1
  | w, w => z
  | w, w1 => o
  | w1, o => w
  | w1, w => o
  | w1, w1 => z

@[expose] def mul : F4 → F4 → F4
  | z, _ => z
  | _, z => z
  | o, x => x
  | x, o => x
  | w, w => w1
  | w, w1 => o
  | w1, w => o
  | w1, w1 => w

@[expose] def inv : F4 → F4
  | z => z
  | o => o
  | w => w1
  | w1 => w

instance : Add F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Neg F4 := ⟨id⟩
instance : Inv F4 := ⟨inv⟩
instance : Zero F4 := ⟨z⟩
instance : One F4 := ⟨o⟩

instance : Field F4 :=
  Field.ofMinimalAxioms F4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ⟨0, 1, by decide⟩

theorem card_F4 : Fintype.card F4 = 4 := by decide

end F4

end CFSG.LeanEval.Ore.SUn.Small2.Q2
