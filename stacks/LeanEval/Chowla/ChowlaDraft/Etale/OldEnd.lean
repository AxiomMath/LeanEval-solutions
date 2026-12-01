module

public import Mathlib.CategoryTheory.Preadditive.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Endomorphism rings as morphisms

Mathlib now bundles `CategoryTheory.End X` as a structure. The idempotent calculus on
`π_* Λ` in `ChowlaDraft.Pencil` treats endomorphisms simultaneously as ring elements and as
morphisms, so it uses `ChowlaDraft.OldEnd X`, a reducible synonym for `X ⟶ X` carrying the ring
structure Mathlib used to put on `End X` (multiplication `f * g = g ≫ f`, unit `𝟙 X`).
-/

@[expose] public section

namespace ChowlaDraft

open CategoryTheory CategoryTheory.Limits

universe v u

/-- Endomorphisms of `X`, as morphisms `X ⟶ X`, with multiplication agreeing with
`Function.comp`. -/
@[implicit_reducible]
def OldEnd {C : Type u} [CategoryStruct.{v} C] (X : C) := X ⟶ X

namespace OldEnd

section Struct

variable {C : Type u} [CategoryStruct.{v} C] (X : C)

protected instance one : One (OldEnd X) := ⟨𝟙 X⟩

protected instance mul : Mul (OldEnd X) := ⟨fun x y => y ≫ x⟩

variable {X}

theorem one_def : (1 : OldEnd X) = 𝟙 X := rfl

theorem mul_def (xs ys : OldEnd X) : xs * ys = (ys ≫ xs : X ⟶ X) := rfl

end Struct

instance monoid {C : Type u} [Category.{v} C] {X : C} : Monoid (OldEnd X) where
  mul_one := Category.id_comp
  one_mul := Category.comp_id
  mul_assoc := fun x y z => (Category.assoc z y x).symm

variable {C : Type u} [Category.{v} C] [Preadditive C]

instance addCommGroup {X : C} : AddCommGroup (OldEnd X) :=
  inferInstanceAs (AddCommGroup (X ⟶ X))

instance semiring {X : C} : Semiring (OldEnd X) :=
  { OldEnd.monoid, OldEnd.addCommGroup with
    zero_mul := fun f => HasZeroMorphisms.comp_zero (f : X ⟶ X) _
    mul_zero := fun f => HasZeroMorphisms.zero_comp _ (f : X ⟶ X)
    left_distrib := fun f g h => Preadditive.add_comp X X X g h f
    right_distrib := fun f g h => Preadditive.comp_add X X X h f g }

instance ring {X : C} : Ring (OldEnd X) :=
  { OldEnd.semiring, OldEnd.addCommGroup with
    neg_add_cancel := neg_add_cancel }

end OldEnd

theorem OldEnd.isUnit_iff_isIso {C : Type u} [Category.{v} C] {X : C} (f : OldEnd X) :
    IsUnit f ↔ IsIso (f : X ⟶ X) :=
  ⟨fun h => { out := ⟨h.unit.inv, ⟨h.unit.inv_val, h.unit.val_inv⟩⟩ }, fun h =>
    ⟨⟨f, inv (f : X ⟶ X), by simp [OldEnd.mul_def, OldEnd.one_def],
      by simp [OldEnd.mul_def, OldEnd.one_def]⟩, rfl⟩⟩

end ChowlaDraft
