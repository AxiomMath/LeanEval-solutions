module

public import Mathlib.CategoryTheory.Types.Basic

/-!
# Compatibility lemmas

`FunctorToTypes.map_id_apply` and `FunctorToTypes.map_comp_apply` were removed from Mathlib in
favour of the elementwise `Functor.map_id_apply`/`Functor.map_comp_apply`; they are restated here
with their former signatures.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w) {X Y Z : C}

theorem map_id_apply (a : F.obj X) : (F.map (𝟙 X)) a = a := by
  rw [Functor.map_id]; rfl

theorem map_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (a : F.obj X) :
    (F.map (f ≫ g)) a = (F.map g) ((F.map f) a) := by
  rw [Functor.map_comp]; rfl

end CategoryTheory.FunctorToTypes
