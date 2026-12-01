module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.CubeRelation
public import StacksFrontier.AlgebraicGeometry.Cube.SeesawClosed
public import StacksFrontier.AlgebraicGeometry.Ample.Defs

set_option maxSynthPendingDepth 3

/-!
# C-b setup: line bundles on `A`, translations, `Pic`-classes of pullbacks

Conventions (shared with node C-a, `Poincare/Square.lean`): a line bundle on `A : Ob L` is a sheaf
of modules on `A.left` invertible in the `Stacks.SheafOfModules` sense; `LineBundle.pbClass φ N`
is the class in `Pic(B)` of `φ^*N` for `φ : B ⟶ A` over `Spec L`, and `LineBundle.cls N` the class
of `N`.  `translation x : A ⟶ A` is `t_x = 𝟙 * (toUnit ≫ x)` for a rational point
`x : 𝟙_ ⟶ A`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- An invertible sheaf on (the underlying scheme of) `A`. -/
structure LineBundle (A : Ob L) where
  M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace)
  inv : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf M

/-- The class of the pullback `φ^* N` in `Pic(B)`. -/
def LineBundle.pbClass {A B : Ob L} (φ : B ⟶ A) (N : LineBundle A) :
    Stacks.SheafOfModules.PicardGroup B.left.presheaf B.left.ringCatIsSheaf :=
  Stacks.SheafOfModules.pullbackPicardClass φ.left N.M N.inv

/-- The class of `N` in `Pic(A)`. -/
def LineBundle.cls {A : Ob L} (N : LineBundle A) :
    Stacks.SheafOfModules.PicardGroup A.left.presheaf A.left.ringCatIsSheaf :=
  Stacks.SheafOfModules.picardClass A.left.presheaf A.left.ringCatIsSheaf N.M N.inv

theorem LineBundle.pbClass_id {A : Ob L} (N : LineBundle A) : N.pbClass (𝟙 A) = N.cls :=
  Stacks.SheafOfModules.pullbackPicardClass_id N.M N.inv


/-- The pullback `φ^* N` of a line bundle, as a line bundle. -/
def LineBundle.pullback {A B : Ob L} (φ : B ⟶ A) (N : LineBundle A) : LineBundle B :=
  ⟨Stacks.Groupoids.pullbackOver φ N.M, Stacks.Groupoids.isInvertible_pullbackOver φ N.M N.inv⟩

theorem LineBundle.pbClass_pullback {A B C : Ob L} (ψ : C ⟶ B) (φ : B ⟶ A) (N : LineBundle A) :
    (N.pullback φ).pbClass ψ = N.pbClass (ψ ≫ φ) := by
  unfold LineBundle.pbClass LineBundle.pullback
  rw [Over.comp_left]
  exact (Stacks.SheafOfModules.pullbackPicardClass_comp ψ.left φ.left N.M N.inv
    (Stacks.Groupoids.isInvertible_pullbackOver φ N.M N.inv)).symm


theorem LineBundle.pbClass_congr {A B : Ob L} (φ : B ⟶ A) {N N' : LineBundle A}
    (h : N.cls = N'.cls) : N.pbClass φ = N'.pbClass φ := by
  obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff A.left.presheaf A.left.ringCatIsSheaf
    N.M N'.M N.inv N'.inv).1 h
  exact Stacks.SheafOfModules.pullbackPicardClass_congr φ.left N.M N'.M N.inv N'.inv e

theorem LineBundle.cls_pullback {A B : Ob L} (φ : B ⟶ A) (N : LineBundle A) :
    (N.pullback φ).cls = N.pbClass φ := by
  rw [← LineBundle.pbClass_id, LineBundle.pbClass_pullback, Category.id_comp]

/-- Ampleness of an invertible sheaf (Stacks Tag 01PS). -/
def LineBundle.IsAmple {A : Ob L} (N : LineBundle A) : Prop :=
  haveI := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ N.M N.inv
  AlgebraicGeometry.Scheme.Modules.IsAmple A.left N.M

/-- Translation `t_x : A ⟶ A`, `a ↦ a + x`, by a rational point `x : 𝟙_ ⟶ A`. -/
def translation (A : Ob L) [GrpObj A] (x : 𝟙_ (Ob L) ⟶ A) : A ⟶ A :=
  𝟙 A * (CartesianMonoidalCategory.toUnit A ≫ x)

theorem translation_one (A : Ob L) [GrpObj A] : translation A 1 = 𝟙 A := by
  simp [translation]

theorem translation_comp_hom {A B : Ob L} [GrpObj A] [GrpObj B] [IsCommMonObj A]
    (j : B ⟶ A) [IsMonHom j] (y : 𝟙_ (Ob L) ⟶ B) :
    translation B y ≫ j = j ≫ translation A (y ≫ j) := by
  unfold translation
  rw [MonObj.mul_comp, MonObj.comp_mul]
  simp

end KLOS.AV

end
