module

public import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Pullback

set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-!
# C-a: the theorem of the square for families (node AV-C, `blueprint/B-AV-poincare.md`)

Isomorphism classes of invertible modules are taken in the Picard group
`Stacks.SheafOfModules.PicardGroup` of a scheme (an additive commutative group, tensor product =
addition).  For a morphism `f : S ⟶ A` of `L`-schemes and an invertible `𝒪_A`-module `M`,
`pc M f = [f^* M] ∈ Pic(S)` (`Stacks.SheafOfModules.pullbackPicardClass`).

* `cube_picardClass`: the cube relation (Tag 0BFE) for arbitrary `S`-points `a b c : S ⟶ A`.
* `square_family`: for `x y : T ⟶ A`, on `A × T` (translation by `x`: `(a,t) ↦ (a+x t, t)`),
  `[t_{x+y}^*M_T] + [p^*M] = [t_x^*M_T] + [t_y^*M_T] + q^*[(x+y)^*M - x^*M - y^*M]`
  (`q : A × T ⟶ T`); the correction term is a pullback from `T`, and vanishes on `A × {t}`.
* `lambda_restrict`, `lambda_additive`: `Λ(M) = m^*M ⊗ p₁^*M⁻¹ ⊗ p₂^*M⁻¹`, its restriction to
  `A × T` along `(a,t) ↦ (a, x t)` and additivity of `x ↦ [t_x^*M ⊗ M⁻¹]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Stacks.Groupoids
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV.Poincare

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]

/-- The Picard group of (the underlying scheme of) an object over `Spec k`. -/
abbrev Pic (S : Over (Spec (.of k))) : Type (u + 1) :=
  Stacks.SheafOfModules.PicardGroup S.left.presheaf S.left.ringCatIsSheaf

theorem sq_aux1 {G : Type*} [AddCommGroup G] (a b c d e f g : G) :
    a + b - (c + d + (e - f - g)) = a + b + f + g - (c + d + e) := by abel

theorem sq_aux2 {G : Type*} [AddCommGroup G] (a b c : G) : a + -b + -c = a - b - c := by abel

theorem sq_aux3 {G : Type*} [AddCommGroup G] (a b e c f d g : G) :
    a - b - e - (c - b - f + (d - b - g)) = a + b + f + g - (c + d + e) := by abel

/-- `[f^* M] ∈ Pic(S)` for `f : S ⟶ A` and an invertible `M` on `A`. -/
def pc (M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hM : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf M)
    {S : Over (Spec (.of k))} (f : S ⟶ A) : Pic S :=
  Stacks.SheafOfModules.pullbackPicardClass f.left M hM

/-- **The cube relation in `Pic(S)`** (Tag 0BFE pulled back along `(a, b, c)`). -/
theorem cube_picardClass [IsAbelianVariety k A]
    (M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hM : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf M)
    {S : Over (Spec (.of k))} (a b c : S ⟶ A) :
    pc M hM (a * b * c) + pc M hM a + pc M hM b + pc M hM c =
      pc M hM (a * b) + pc M hM (a * c) + pc M hM (b * c) := by
  obtain ⟨e⟩ := nonempty_cubeRelation_of_isAbelianVariety A M hM
  set φ : S ⟶ cubeObj A := lift (lift a b) c with hφ
  have h₁ : φ ≫ cubeProj₁ A = a := by simp [hφ, cubeProj₁]
  have h₂ : φ ≫ cubeProj₂ A = b := by simp [hφ, cubeProj₂]
  have h₃ : φ ≫ cubeProj₃ A = c := by simp [hφ, cubeProj₃]
  have key := Stacks.SheafOfModules.pullbackPicardClass_congr φ.left _ _
    (Stacks.SheafOfModules.isInvertible_schemeTensor₄ (cubeObj A).left _ _ _ _
      (isInvertible_pullbackOver (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) M hM)
      (isInvertible_pullbackOver (cubeProj₁ A) M hM)
      (isInvertible_pullbackOver (cubeProj₂ A) M hM)
      (isInvertible_pullbackOver (cubeProj₃ A) M hM))
    (Stacks.SheafOfModules.isInvertible_schemeTensor₃ (cubeObj A).left _ _ _
      (isInvertible_pullbackOver (cubeProj₁ A * cubeProj₂ A) M hM)
      (isInvertible_pullbackOver (cubeProj₁ A * cubeProj₃ A) M hM)
      (isInvertible_pullbackOver (cubeProj₂ A * cubeProj₃ A) M hM)) e
  rw [Stacks.SheafOfModules.pullbackPicardClass_schemeTensor₄ φ.left _ _ _ _
      (isInvertible_pullbackOver (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) M hM)
      (isInvertible_pullbackOver (cubeProj₁ A) M hM)
      (isInvertible_pullbackOver (cubeProj₂ A) M hM)
      (isInvertible_pullbackOver (cubeProj₃ A) M hM),
    Stacks.SheafOfModules.pullbackPicardClass_schemeTensor₃ φ.left _ _ _
      (isInvertible_pullbackOver (cubeProj₁ A * cubeProj₂ A) M hM)
      (isInvertible_pullbackOver (cubeProj₁ A * cubeProj₃ A) M hM)
      (isInvertible_pullbackOver (cubeProj₂ A * cubeProj₃ A) M hM)] at key
  have c1 : ∀ f : cubeObj A ⟶ A, Stacks.SheafOfModules.pullbackPicardClass φ.left
      (pullbackOver f M) (isInvertible_pullbackOver f M hM) = pc M hM (φ ≫ f) := by
    intro f
    exact (Stacks.SheafOfModules.pullbackPicardClass_comp φ.left f.left M hM _).symm
  rw [c1, c1, c1, c1, c1, c1, c1] at key
  simp only [MonObj.comp_mul, h₁, h₂, h₃] at key
  exact key

/-! ### Families: translation by a `T`-point -/

section Family

variable {T : Over (Spec (.of k))}

/-- `(a, t) ↦ a + x(t)`, the composite of the translation `t_x` with the projection to `A`. -/
def translMor (x : T ⟶ A) : A ⊗ T ⟶ A := fst A T * (snd A T ≫ x)

/-- Translation of the family `A × T` by the `T`-point `x`: `(a, t) ↦ (a + x(t), t)`. -/
def translate (x : T ⟶ A) : A ⊗ T ⟶ A ⊗ T := lift (translMor x) (snd A T)

@[simp] theorem translate_fst (x : T ⟶ A) : translate x ≫ fst A T = translMor x := by
  simp [translate]

@[simp] theorem translate_snd (x : T ⟶ A) : translate x ≫ snd A T = snd A T := by
  simp [translate]

/-- The pullback `M_T = p^*M` of `M` to `A × T`, `p = fst`. -/
abbrev famModule (T : Over (Spec (.of k)))
    (M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace)) :
    SheafOfModules.{u} (structureSheafRing (A ⊗ T).left.toRingedSpace) :=
  pullbackOver (fst A T) M

theorem isInvertible_famModule
    (M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hM : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf M) :
    Stacks.SheafOfModules.IsInvertible (A ⊗ T).left.presheaf (A ⊗ T).left.ringCatIsSheaf
      (famModule T M) :=
  isInvertible_pullbackOver _ M hM

/-- `[t_x^* M_T] = [(translMor x)^* M]` in `Pic(A × T)`. -/
theorem pullbackPicardClass_translate_famModule
    (M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hM : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf M)
    (x : T ⟶ A) :
    Stacks.SheafOfModules.pullbackPicardClass (translate x).left (famModule T M)
        (isInvertible_famModule M hM) = pc M hM (translMor x) := by
  rw [← translate_fst x]
  exact (Stacks.SheafOfModules.pullbackPicardClass_comp (translate x).left (fst A T).left M hM
    _).symm

/-- **Theorem of the square for families** (from the cube relation).  For an invertible `M` on an
abelian variety `A` over `k`, an arbitrary `k`-scheme `T` and `T`-points `x y : T ⟶ A`, in
`Pic(A × T)`:
`[t_{x+y}^* M_T] + [p^* M] = [t_x^* M_T] + [t_y^* M_T] + q^*([(x+y)^*M] - [x^*M] - [y^*M])`,
where `p, q` are the projections of `A × T` and the last term (a pullback from `T`) is written as
the class of the pullback of `M` along `q ≫ (x * y)`, `q ≫ x`, `q ≫ y`.  (The correction term
cannot be dropped for general `T`: it is the pullback of the line bundle
`(x+y)^*M ⊗ x^*M⁻¹ ⊗ y^*M⁻¹` of `T`, trivial when `T` is a field, a local scheme, ….) -/
theorem square_family [IsAbelianVariety k A]
    (M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hM : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf M)
    (x y : T ⟶ A) :
    Stacks.SheafOfModules.pullbackPicardClass (translate (x * y)).left (famModule T M)
          (isInvertible_famModule M hM) + pc M hM (fst A T) =
      Stacks.SheafOfModules.pullbackPicardClass (translate x).left (famModule T M)
          (isInvertible_famModule M hM) +
        Stacks.SheafOfModules.pullbackPicardClass (translate y).left (famModule T M)
          (isInvertible_famModule M hM) +
        (pc M hM (snd A T ≫ (x * y)) - pc M hM (snd A T ≫ x) - pc M hM (snd A T ≫ y)) := by
  simp only [pullbackPicardClass_translate_famModule]
  have h := cube_picardClass M hM (fst A T) (snd A T ≫ x) (snd A T ≫ y)
  have e : translMor (x * y) = fst A T * ((snd A T ≫ x) * (snd A T ≫ y)) := by
    simp [translMor, MonObj.comp_mul]
  have e' : snd A T ≫ (x * y) = (snd A T ≫ x) * (snd A T ≫ y) := by simp [MonObj.comp_mul]
  have ex : translMor x = fst A T * (snd A T ≫ x) := rfl
  have ey : translMor y = fst A T * (snd A T ≫ y) := rfl
  rw [e, e', ex, ey, ← mul_assoc]
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  first
    | abel
    | exact sq_aux1 _ _ _ _ _ _ _

/-! ### The bundle `Λ(M) = m^*M ⊗ p₁^*M⁻¹ ⊗ p₂^*M⁻¹` on `A × A` -/

/-- `[φ^* Λ(M)] = [(φ ≫ m)^*M] - [(φ ≫ p₁)^*M] - [(φ ≫ p₂)^*M] ∈ Pic(S)` for `φ : S ⟶ A × A`,
`m = p₁ * p₂` the group law. -/
def lam (M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hM : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf M)
    {S : Over (Spec (.of k))} (φ : S ⟶ A ⊗ A) : Pic S :=
  pc M hM (φ ≫ (fst A A * snd A A)) - pc M hM (φ ≫ fst A A) - pc M hM (φ ≫ snd A A)

/-- The invertible module `Λ(M) = m^*M ⊗ p₁^*M⁻¹ ⊗ p₂^*M⁻¹` on `A × A` exists, with
`[φ^*Λ(M)] = lam M φ` for all `φ : S ⟶ A × A`. -/
theorem exists_lambda
    (M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hM : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf M) :
    ∃ (Λ : SheafOfModules.{u} (structureSheafRing (A ⊗ A).left.toRingedSpace))
      (hΛ : Stacks.SheafOfModules.IsInvertible (A ⊗ A).left.presheaf
        (A ⊗ A).left.ringCatIsSheaf Λ),
      ∀ {S : Over (Spec (.of k))} (φ : S ⟶ A ⊗ A),
        Stacks.SheafOfModules.pullbackPicardClass φ.left Λ hΛ = lam M hM φ := by
  have h₁ := isInvertible_pullbackOver (fst A A) M hM
  have h₂ := isInvertible_pullbackOver (snd A A) M hM
  have hm := isInvertible_pullbackOver (fst A A * snd A A) M hM
  obtain ⟨N₁, hN₁, t₁⟩ := Stacks.SheafOfModules.exists_invertible_isTrivial_tensorSheaf _ h₁
  obtain ⟨N₂, hN₂, t₂⟩ := Stacks.SheafOfModules.exists_invertible_isTrivial_tensorSheaf _ h₂
  refine ⟨Stacks.SheafOfModules.schemeTensor (A ⊗ A).left
      (Stacks.SheafOfModules.schemeTensor (A ⊗ A).left (pullbackOver (fst A A * snd A A) M) N₁) N₂,
    Stacks.SheafOfModules.isInvertible_schemeTensor₃ (A ⊗ A).left _ _ _ hm hN₁ hN₂, ?_⟩
  intro S φ
  rw [Stacks.SheafOfModules.pullbackPicardClass_schemeTensor₃ φ.left _ _ _ hm hN₁ hN₂,
    Stacks.SheafOfModules.pullbackPicardClass_eq_neg_of_isTrivial_tensorSheaf φ.left _ N₁ h₁ hN₁
      (Stacks.SheafOfModules.isInvertible_schemeTensor _ _ _ h₁ hN₁) t₁,
    Stacks.SheafOfModules.pullbackPicardClass_eq_neg_of_isTrivial_tensorSheaf φ.left _ N₂ h₂ hN₂
      (Stacks.SheafOfModules.isInvertible_schemeTensor _ _ _ h₂ hN₂) t₂]
  have c1 : ∀ f : A ⊗ A ⟶ A, Stacks.SheafOfModules.pullbackPicardClass φ.left
      (pullbackOver f M) (isInvertible_pullbackOver f M hM) = pc M hM (φ ≫ f) := by
    intro f
    exact (Stacks.SheafOfModules.pullbackPicardClass_comp φ.left f.left M hM _).symm
  rw [c1, c1, c1, lam]
  first
    | abel
    | exact sq_aux2 _ _ _

/-- Restriction of `Λ(M)` to the family `A × T` along `(a, t) ↦ (a, x(t))`:
`Λ(M)|_{A × {x}} = t_x^*M_T ⊗ M_T⁻¹ ⊗ q^*x^*M⁻¹`. -/
theorem lam_restrict (M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hM : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf M)
    (x : T ⟶ A) :
    lam M hM (lift (fst A T) (snd A T ≫ x)) =
      Stacks.SheafOfModules.pullbackPicardClass (translate x).left (famModule T M)
          (isInvertible_famModule M hM) - pc M hM (fst A T) - pc M hM (snd A T ≫ x) := by
  rw [pullbackPicardClass_translate_famModule M hM x, lam]
  simp [translMor, MonObj.comp_mul]

/-- **Additivity of `x ↦ [t_x^*M ⊗ M⁻¹]`**, normalized by `Λ`: the class of
`Λ(M)|_{A × {x}}` in `Pic(A × T)` is additive in the `T`-point `x`, exactly (no correction). -/
theorem lam_restrict_mul [IsAbelianVariety k A]
    (M : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hM : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf M)
    (x y : T ⟶ A) :
    lam M hM (lift (fst A T) (snd A T ≫ (x * y))) =
      lam M hM (lift (fst A T) (snd A T ≫ x)) + lam M hM (lift (fst A T) (snd A T ≫ y)) := by
  have h := cube_picardClass M hM (fst A T) (snd A T ≫ x) (snd A T ≫ y)
  have e : ∀ z : T ⟶ A, lam M hM (lift (fst A T) (snd A T ≫ z)) =
      pc M hM (fst A T * (snd A T ≫ z)) - pc M hM (fst A T) - pc M hM (snd A T ≫ z) := by
    intro z
    simp [lam, MonObj.comp_mul]
  have e' : snd A T ≫ (x * y) = (snd A T ≫ x) * (snd A T ≫ y) := by simp [MonObj.comp_mul]
  rw [e, e, e, e', ← mul_assoc]
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  first
    | abel
    | exact sq_aux3 _ _ _ _ _ _ _

end Family

end KLOS.AV.Poincare

end
