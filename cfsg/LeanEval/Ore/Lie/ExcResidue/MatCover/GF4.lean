module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Field.MinimalAxioms

/-!
# A computable field with four elements

`GF4` is an enumeration type `{0, 1, ω, ω²}` with `ω² = ω + 1`, with table-driven operations,
so that `decide +kernel` evaluates it quickly.  `GF4.ringEquiv` transfers statements to any
finite field with four elements.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

/-- The field with four elements: `0, 1, ω, ω² = ω + 1`. -/
inductive GF4 where
  | z | o | w | v
  deriving DecidableEq, Repr

namespace GF4

instance : Fintype GF4 := ⟨{z, o, w, v}, fun x => by cases x <;> decide⟩

@[expose] def add : GF4 → GF4 → GF4
  | z, x => x
  | x, z => x
  | o, o => z
  | o, w => v
  | o, v => w
  | w, o => v
  | w, w => z
  | w, v => o
  | v, o => w
  | v, w => o
  | v, v => z

@[expose] def mul : GF4 → GF4 → GF4
  | z, _ => z
  | _, z => z
  | o, x => x
  | x, o => x
  | w, w => v
  | w, v => o
  | v, w => o
  | v, v => w

@[expose] def inv : GF4 → GF4
  | z => z
  | o => o
  | w => v
  | v => w

instance : Add GF4 := ⟨add⟩
instance : Mul GF4 := ⟨mul⟩
instance : Zero GF4 := ⟨z⟩
instance : One GF4 := ⟨o⟩
instance : Neg GF4 := ⟨id⟩
instance : Inv GF4 := ⟨inv⟩

instance : Field GF4 :=
  Field.ofMinimalAxioms GF4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl (by decide) ⟨z, o, by decide⟩

@[simp] theorem z_eq_zero : z = 0 := rfl
@[simp] theorem o_eq_one : o = 1 := rfl

theorem card_eq : Fintype.card GF4 = 4 := by decide

theorem natCard_eq : Nat.card GF4 = 4 := by
  rw [Nat.card_eq_fintype_card, card_eq]

theorem ringcard (K : Type) [Field K] [Finite K] (hK : Nat.card K = 4) : Nonempty (GF4 ≃+* K) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hK
  exact ⟨FiniteField.ringEquivOfCardEq (by rw [card_eq, hK])⟩

end GF4

end CFSG.LeanEval.Ore.ExcResidue
