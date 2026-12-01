module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Square

set_option maxSynthPendingDepth 3

/-!
# Theorem of the square on rational points, from C-a (`Poincare/Square.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- The pullback class of a line bundle along a constant map (through a rational point) is `0`. -/
theorem LineBundle.pbClass_const {A B : Ob L} [GrpObj A] (N : LineBundle A)
    (x : 𝟙_ (Ob L) ⟶ A) :
    N.pbClass (CartesianMonoidalCategory.toUnit B ≫ x) = 0 := by
  have hη := Stacks.Groupoids.isInvertible_pullbackOver x N.M N.inv
  have hηtriv : Stacks.SheafOfModules.IsTrivial
      (𝟙_ (Over (Spec (.of L)))).left.presheaf (𝟙_ (Over (Spec (.of L)))).left.ringCatIsSheaf
      (Stacks.Groupoids.pullbackOver x N.M) :=
    @Stacks.PicardUFD.isTrivial_of_isInvertible_spec L _ _ _ hη
  unfold LineBundle.pbClass
  rw [Stacks.SheafOfModules.pullbackPicardClass_eq_zero_iff]
  exact ⟨(RingedSpaceModuleAdjunction.modulePullbackComp
      (CartesianMonoidalCategory.toUnit B : B ⟶ 𝟙_ (Over (Spec (.of L)))).left.toLRSHom.toShHom
      x.left.toLRSHom.toShHom).app N.M ≪≫
    (RingedSpaceModuleAdjunction.modulePullback
      (CartesianMonoidalCategory.toUnit B : B ⟶ 𝟙_ (Over (Spec (.of L)))).left.toLRSHom.toShHom).mapIso
      hηtriv.some ≪≫
    RingedSpaceModuleAdjunction.modulePullbackObjUnitIso
      (CartesianMonoidalCategory.toUnit B : B ⟶ 𝟙_ (Over (Spec (.of L)))).left.toLRSHom.toShHom⟩

/-- **Theorem of the square** on rational points, in `Pic(A)`. -/
theorem LineBundle.square (A : Ob L) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety L A]
    (N : LineBundle A) (x y : 𝟙_ (Ob L) ⟶ A) :
    N.pbClass (translation A (x * y)) + N.cls =
      N.pbClass (translation A x) + N.pbClass (translation A y) := by
  have h := KLOS.AV.Poincare.cube_picardClass N.M N.inv (𝟙 A)
    (CartesianMonoidalCategory.toUnit A ≫ x) (CartesianMonoidalCategory.toUnit A ≫ y)
  have e1 : (CartesianMonoidalCategory.toUnit A ≫ x) * (CartesianMonoidalCategory.toUnit A ≫ y)
      = CartesianMonoidalCategory.toUnit A ≫ (x * y) := by
    rw [MonObj.comp_mul]
  have c : ∀ z, N.pbClass (CartesianMonoidalCategory.toUnit A ≫ z) = 0 := fun z =>
    N.pbClass_const z
  have p : ∀ f : A ⟶ A, KLOS.AV.Poincare.pc N.M N.inv f = N.pbClass f := fun f => rfl
  have e2 : 𝟙 A * (CartesianMonoidalCategory.toUnit A ≫ x) *
      (CartesianMonoidalCategory.toUnit A ≫ y) = translation A (x * y) := by
    rw [mul_assoc, e1]; rfl
  simp only [p, e2, e1, c] at h
  have ht : ∀ z : 𝟙_ (Ob L) ⟶ A, 𝟙 A * (CartesianMonoidalCategory.toUnit A ≫ z) =
      translation A z := fun _ => rfl
  simp only [ht, LineBundle.pbClass_id, add_zero] at h
  exact h

end KLOS.AV

end
