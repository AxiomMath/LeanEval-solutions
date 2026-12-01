module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KernelL

set_option maxSynthPendingDepth 3

/-!
# C1, step 1: the class function `ρ(x) = [(t_x^*L ⊗ L⁻¹)|_B] ∈ Pic(B)`

For `i : B ⟶ A` and a line bundle `N` on `A`, `P x = [i^* t_x^* N]`, `ρ x = P x - P 1`.
It is additive in the rational point `x` (the cube relation pulled back along `i`), takes
translation invariant values on `B` and, on points `b ≫ i` of `B`, equals `[t_b^*M] - [M]` for
`M = i^*N`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Complement

variable {L : Type u} [Field L] {A B : Ob L} [GrpObj A] [IsCommMonObj A] [IsAbelianVariety L A]

/-- A difference of two pullbacks of `N` is the pullback-class function of a line bundle. -/
theorem exists_lineBundle_sub {X : Ob L} (N : LineBundle A) (f g : X ⟶ A) :
    ∃ R : LineBundle X, ∀ {S : Ob L} (φ : S ⟶ X),
      R.pbClass φ = N.pbClass (φ ≫ f) - N.pbClass (φ ≫ g) := by
  have h₁ := Stacks.Groupoids.isInvertible_pullbackOver f N.M N.inv
  have h₂ := Stacks.Groupoids.isInvertible_pullbackOver g N.M N.inv
  obtain ⟨N₂, hN₂, t₂⟩ := Stacks.SheafOfModules.exists_invertible_isTrivial_tensorSheaf _ h₂
  refine ⟨⟨_, Stacks.SheafOfModules.isInvertible_schemeTensor X.left _ _ h₁ hN₂⟩, ?_⟩
  intro S φ
  have c1 : ∀ h : X ⟶ A, Stacks.SheafOfModules.pullbackPicardClass φ.left
      (Stacks.Groupoids.pullbackOver h N.M) (Stacks.Groupoids.isInvertible_pullbackOver h N.M N.inv)
      = N.pbClass (φ ≫ h) := fun h =>
    (Stacks.SheafOfModules.pullbackPicardClass_comp φ.left h.left N.M N.inv _).symm
  show Stacks.SheafOfModules.pullbackPicardClass φ.left _ _ = _
  rw [Stacks.SheafOfModules.pullbackPicardClass_schemeTensor φ.left _ N₂ h₁ hN₂,
    Stacks.SheafOfModules.pullbackPicardClass_eq_neg_of_isTrivial_tensorSheaf φ.left _ N₂ h₂ hN₂
      (Stacks.SheafOfModules.isInvertible_schemeTensor _ _ _ h₂ hN₂) t₂, c1, c1]
  abel

/-- `P x = [i^* t_x^* N] ∈ Pic(B)`. -/
def P (i : B ⟶ A) (N : LineBundle A) (x : 𝟙_ (Ob L) ⟶ A) :=
  N.pbClass (i ≫ translation A x)

/-- `ρ x = [i^* t_x^* N] - [i^* N]`. -/
def rho (i : B ⟶ A) (N : LineBundle A) (x : 𝟙_ (Ob L) ⟶ A) :=
  P i N x - N.pbClass i

/-- Theorem of the square pulled back along `i`. -/
theorem square_along (i : B ⟶ A) (N : LineBundle A) (x y : 𝟙_ (Ob L) ⟶ A) :
    P i N (x * y) + N.pbClass i = P i N x + P i N y := by
  have h := Poincare.cube_picardClass N.M N.inv i (CartesianMonoidalCategory.toUnit B ≫ x)
    (CartesianMonoidalCategory.toUnit B ≫ y)
  have e : ∀ z : 𝟙_ (Ob L) ⟶ A, i ≫ translation A z =
      i * (CartesianMonoidalCategory.toUnit B ≫ z) := fun z => by
    simp [translation, MonObj.comp_mul]
  have e1 : (CartesianMonoidalCategory.toUnit B ≫ x) * (CartesianMonoidalCategory.toUnit B ≫ y)
      = CartesianMonoidalCategory.toUnit B ≫ (x * y) := by rw [MonObj.comp_mul]
  have c : ∀ z : 𝟙_ (Ob L) ⟶ A, N.pbClass (CartesianMonoidalCategory.toUnit B ≫ z) = 0 :=
    fun z => N.pbClass_const z
  have p : ∀ f : B ⟶ A, Poincare.pc N.M N.inv f = N.pbClass f := fun f => rfl
  rw [mul_assoc, e1] at h
  simp only [p, c, add_zero] at h
  unfold P
  rw [e, e, e]
  exact h

theorem rho_mul (i : B ⟶ A) (N : LineBundle A) (x y : 𝟙_ (Ob L) ⟶ A) :
    rho i N (x * y) = rho i N x + rho i N y := by
  have h := eq_sub_of_add_eq (square_along i N x y)
  unfold rho
  rw [h]
  abel

theorem rho_one (i : B ⟶ A) (N : LineBundle A) : rho i N 1 = 0 := by
  unfold rho P
  rw [translation_one, Category.comp_id, sub_self]

theorem rho_inv (i : B ⟶ A) (N : LineBundle A) (x : 𝟙_ (Ob L) ⟶ A) :
    rho i N x⁻¹ = - rho i N x := by
  have h := rho_mul i N x x⁻¹
  rw [mul_inv_cancel, rho_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- On a point `b ≫ i` of `B`, `ρ` is `[t_b^* M] - [M]` for `M = i^*N`. -/
theorem rho_comp (i : B ⟶ A) [GrpObj B] [IsMonHom i] (N : LineBundle A) (b : 𝟙_ (Ob L) ⟶ B) :
    rho i N (b ≫ i) = (N.pullback i).pbClass (translation B b) - (N.pullback i).cls := by
  unfold rho P
  rw [LineBundle.pbClass_pullback, LineBundle.cls_pullback, translation_comp_hom i b]

/-- The line bundle `(t_x^*N ⊗ N⁻¹)|_B`: classes along every `φ : S ⟶ B`, and it is
translation invariant under rational points of `B`. -/
theorem exists_lineBundle_rho (i : B ⟶ A) [GrpObj B] [IsMonHom i] (N : LineBundle A)
    (x : 𝟙_ (Ob L) ⟶ A) :
    ∃ R : LineBundle B, R.cls = rho i N x ∧
      ∀ b : 𝟙_ (Ob L) ⟶ B, R.pbClass (translation B b) = R.cls := by
  obtain ⟨R, hR⟩ := exists_lineBundle_sub N (i ≫ translation A x) i
  have hcls : R.cls = rho i N x := by
    rw [← LineBundle.pbClass_id, hR]
    simp [rho, P]
  refine ⟨R, hcls, fun b => ?_⟩
  rw [hcls, hR]
  have e1 : translation B b ≫ i = i ≫ translation A (b ≫ i) := translation_comp_hom i b
  have e2 : translation B b ≫ i ≫ translation A x = i ≫ translation A ((b ≫ i) * x) := by
    rw [← Category.assoc, e1, Category.assoc, Poincare.translation_comp_translation]
  rw [e1, e2]
  have h := eq_sub_of_add_eq (square_along i N (b ≫ i) x)
  unfold P at h
  unfold rho P
  rw [h]
  abel

end KLOS.AV.Complement

end
