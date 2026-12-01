module

public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

set_option maxSynthPendingDepth 3

/-!
# Detecting homomorphisms after applying a monoidal functor
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace KLOS.Descent.Spread

universe v₁ v₂ u₁ u₂

section

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D]

/-- A multiplicative map between group objects preserves the unit. -/
theorem one_hom_of_mul_hom {X Y : C} [GrpObj X] [GrpObj Y] (g : X ⟶ Y)
    (h : μ[X] ≫ g = (g ⊗ₘ g) ≫ μ[Y]) : η[X] ≫ g = η[Y] := by
  have e1 : ((1 : 𝟙_ C ⟶ X) * 1) ≫ g = ((1 : 𝟙_ C ⟶ X) ≫ g) * ((1 : 𝟙_ C ⟶ X) ≫ g) := by
    simp only [Hom.mul_def]
    rw [Category.assoc, h]
    simp
  have e2 : (1 : 𝟙_ C ⟶ X) ≫ g = ((1 : 𝟙_ C ⟶ X) ≫ g) * ((1 : 𝟙_ C ⟶ X) ≫ g) := by
    rw [← e1, mul_one]
  have e3 : (1 : 𝟙_ C ⟶ X) ≫ g = 1 := by
    have := e2
    exact (mul_eq_left.mp e2.symm)
  simpa [Hom.one_def] using e3

variable (F : C ⥤ D) [F.Monoidal]

/-- A homomorphism is multiplicative after applying a monoidal functor. -/
theorem map_mul_comp_of_isMonHom {X Y : C} [MonObj X] [MonObj Y] (w : X ⟶ Y)
    [IsMonHom (F.map w)] : F.map (μ[X] ≫ w) = F.map ((w ⊗ₘ w) ≫ μ[Y]) := by
  have h := IsMonHom.mul_hom (F.map w)
  rw [Functor.obj.μ_def, Functor.obj.μ_def] at h
  rw [← Category.assoc (F.map w ⊗ₘ F.map w), Functor.LaxMonoidal.μ_natural] at h
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  exact (cancel_epi _).1 h

/-- Converse for group objects. -/
theorem isMonHom_map_of_mul {X Y : C} [GrpObj X] [GrpObj Y] (w : X ⟶ Y)
    (h : F.map (μ[X] ≫ w) = F.map ((w ⊗ₘ w) ≫ μ[Y])) : IsMonHom (F.map w) := by
  have h' : F.map μ[X] ≫ F.map w = F.map (w ⊗ₘ w) ≫ F.map μ[Y] := by
    simpa [Functor.map_comp] using h
  have hm : μ[F.obj X] ≫ F.map w = (F.map w ⊗ₘ F.map w) ≫ μ[F.obj Y] := by
    rw [Functor.obj.μ_def, Functor.obj.μ_def, ← Category.assoc (F.map w ⊗ₘ F.map w),
      Functor.LaxMonoidal.μ_natural]
    simp only [Category.assoc]
    rw [h']
  exact ⟨one_hom_of_mul_hom _ hm, hm⟩

end

end KLOS.Descent.Spread

end
