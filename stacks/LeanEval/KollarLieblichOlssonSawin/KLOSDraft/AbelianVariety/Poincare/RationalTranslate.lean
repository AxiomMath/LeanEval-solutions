module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.RationalPts

set_option maxSynthPendingDepth 3

/-!
# Rational points of an abelian variety and translation-invariance of closed subsets

For `A : Ob L` over an algebraically closed field, rational points `x : 𝟙_ ⟶ A` are the same as
sections of `A.left ⟶ Spec L`, and are determined by the point of `A.left` they hit.  If a closed
`T ⊆ A` has its rational points closed under the group law then `T` is stable under the
translations `t_g` by rational points `g ∈ T`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Poincare

variable {L : Type u} [Field L]

section Basic

variable (A : Ob L)

theorem rat_left_comp_hom (x : 𝟙_ (Ob L) ⟶ A) : x.left ≫ A.hom = 𝟙 _ := Over.w x

/-- The point of `A.left` hit by a rational point. -/
def ratPt (x : 𝟙_ (Ob L) ⟶ A) : A.left := x.left (IsLocalRing.closedPoint L)

/-- A section of `A.left ⟶ Spec L` as a rational point. -/
def ofSection (t : Spec (.of L) ⟶ A.left) (ht : t ≫ A.hom = 𝟙 _) : 𝟙_ (Ob L) ⟶ A :=
  Over.homMk t ht

@[simp] theorem ofSection_left (t : Spec (.of L) ⟶ A.left) (ht : t ≫ A.hom = 𝟙 _) :
    (ofSection A t ht).left = t := rfl

theorem range_rat_left (x : 𝟙_ (Ob L) ⟶ A) : Set.range x.left = {ratPt A x} := by
  ext a
  simp only [Set.mem_range, Set.mem_singleton_iff, ratPt]
  constructor
  · rintro ⟨b, rfl⟩
    congr 1
    exact @Subsingleton.elim (Spec (.of L)) inferInstance _ _
  · rintro rfl
    exact ⟨_, rfl⟩

theorem ratPt_injective [IsAlgClosed L] : Function.Injective (ratPt A) := by
  intro x y h
  have := section_ext A.hom x.left y.left (rat_left_comp_hom A x) (rat_left_comp_hom A y) h
  exact Over.OverMorphism.ext this

end Basic

section Group

variable (A : Ob L) [GrpObj A]

theorem comp_translation (x g : 𝟙_ (Ob L) ⟶ A) : x ≫ translation A g = x * g := by
  unfold translation
  rw [MonObj.comp_mul]
  simp

theorem translation_comp_translation (g h : 𝟙_ (Ob L) ⟶ A) :
    translation A g ≫ translation A h = translation A (g * h) := by
  unfold translation
  rw [MonObj.comp_mul, MonObj.comp_mul]
  simp [mul_assoc]

end Group

section Closed

variable [IsAlgClosed L] (A : Ob L) [GrpObj A] [IsAbelianVariety L A]

/-- A closed `T ⊆ A` whose rational points are closed under products is stable under translation
by its own rational points. -/
theorem translation_mapsTo (T : Set A.left) (hT : IsClosed T)
    (hmul : ∀ x y : 𝟙_ (Ob L) ⟶ A, Set.range x.left ⊆ T → Set.range y.left ⊆ T →
      Set.range (x * y).left ⊆ T)
    (g : 𝟙_ (Ob L) ⟶ A) (hg : Set.range g.left ⊆ T) :
    ∀ s ∈ T, (translation A g).left s ∈ T := by
  refine image_subset_of_forall_rationalPoint A.hom A.hom (translation A g).left
    (Over.w (translation A g)) T hT T hT ?_
  intro t ht hrange
  have h := hmul (ofSection A t ht) g hrange hg
  have e : t ≫ (translation A g).left = (ofSection A t ht * g).left := by
    rw [← comp_translation A (ofSection A t ht) g]
    rfl
  rw [e]
  exact h

end Closed

end KLOS.AV.Poincare

end
