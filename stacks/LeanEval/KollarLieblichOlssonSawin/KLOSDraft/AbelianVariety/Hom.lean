module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FiniteKernel
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.IsogenyKernelCount
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.TorsionDegree

set_option maxSynthPendingDepth 3

/-!
# AV-A1: the group `Hom(A, B)` of homomorphisms of (commutative) group schemes

Conventions of `blueprint/B-AV.md`: abelian varieties are group objects `A` of `Over (Spec (.of L))`
with `[IsAbelianVariety L A]`, commutativity as `[IsCommMonObj A]`.  A homomorphism is a morphism
`f : A ⟶ B` in `Over (Spec (.of L))` with `[IsMonHom f]`.  For `B` commutative the homomorphisms
form a subgroup `homSubgroup A B` of the group `A ⟶ B` (pointwise product via the group law of `B`);
`AbHom A B` is this group written additively.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

/-- Objects over `Spec L`. -/
abbrev Ob (L : Type u) [Field L] : Type (u + 1) := Over (Spec (.of L))

/-- Multiplication by `n` on a group object, `[n] = 𝟙 A ^ n`. -/
abbrev mulN {L : Type u} [Field L] (A : Over (Spec (.of L))) [GrpObj A] (n : ℤ) : A ⟶ A :=
  (𝟙 A : A ⟶ A) ^ n

variable {L : Type u} [Field L]

/-- Homomorphisms `A ⟶ B` of group objects, as a subgroup of the group `A ⟶ B` (pointwise product
via the group law of the commutative group object `B`). -/
def homSubgroup (A B : Over (Spec (.of L))) [GrpObj A] [GrpObj B] [IsCommMonObj B] :
    Subgroup (A ⟶ B) where
  carrier := {f : A ⟶ B | IsMonHom f}
  mul_mem' {f g} hf hg := by
    haveI : IsMonHom f := hf
    haveI : IsMonHom g := hg
    exact Stacks.Groupoids.isMonHom_mul f g
  one_mem' := by
    show IsMonHom (1 : A ⟶ B)
    rw [CategoryTheory.Hom.one_def]
    infer_instance
  inv_mem' {f} hf := by
    haveI : IsMonHom f := hf
    show IsMonHom f⁻¹
    infer_instance

theorem mem_homSubgroup {A B : Over (Spec (.of L))} [GrpObj A] [GrpObj B] [IsCommMonObj B]
    (f : A ⟶ B) : f ∈ homSubgroup A B ↔ IsMonHom f := Iff.rfl

/-- The additive group `Hom(A, B)` of homomorphisms of commutative group schemes over `L`. -/
abbrev AbHom (A B : Over (Spec (.of L))) [GrpObj A] [GrpObj B] [IsCommMonObj B] : Type u :=
  Additive (homSubgroup A B)

variable {A B C : Over (Spec (.of L))} [GrpObj A] [GrpObj B] [GrpObj C]
  [IsCommMonObj B] [IsCommMonObj C]

/-- The underlying morphism of a homomorphism. -/
def AbHom.toHom (f : AbHom A B) : A ⟶ B :=
  ((Additive.toMul f : homSubgroup A B) : A ⟶ B)

theorem AbHom.isMonHom (f : AbHom A B) : IsMonHom f.toHom :=
  (mem_homSubgroup _).1 (Additive.toMul f : homSubgroup A B).2

/-- A morphism that is a homomorphism, as an element of `Hom(A, B)`. -/
def AbHom.mk' (f : A ⟶ B) [IsMonHom f] : AbHom A B := Additive.ofMul ⟨f, (mem_homSubgroup f).2 ‹_›⟩

theorem AbHom.ext {f g : AbHom A B} (h : f.toHom = g.toHom) : f = g := by
  have : (Additive.toMul f : homSubgroup A B) = Additive.toMul g := Subtype.ext h
  exact Additive.toMul.injective this

@[simp] theorem AbHom.toHom_add (f g : AbHom A B) : (f + g).toHom = f.toHom * g.toHom := rfl
@[simp] theorem AbHom.toHom_neg (f : AbHom A B) : (-f).toHom = (f.toHom)⁻¹ := rfl
@[simp] theorem AbHom.toHom_zero : (0 : AbHom A B).toHom = 1 := rfl

/-- Composition of homomorphisms. -/
def AbHom.comp [IsCommMonObj C] (f : AbHom A B) (g : AbHom B C) : AbHom A C :=
  haveI := f.isMonHom
  haveI := g.isMonHom
  AbHom.mk' (f.toHom ≫ g.toHom)

@[simp] theorem AbHom.toHom_comp (f : AbHom A B) (g : AbHom B C) :
    (f.comp g).toHom = f.toHom ≫ g.toHom := rfl

theorem AbHom.comp_add (f : AbHom A B) (g g' : AbHom B C) :
    f.comp (g + g') = f.comp g + f.comp g' := by
  apply AbHom.ext
  simp only [toHom_comp, toHom_add]
  exact MonObj.comp_mul _ _ _

theorem AbHom.add_comp (f f' : AbHom A B) (g : AbHom B C) :
    (f + f').comp g = f.comp g + f'.comp g := by
  haveI := g.isMonHom
  apply AbHom.ext
  simp only [toHom_comp, toHom_add]
  exact MonObj.mul_comp _ _ _

/-- The identity homomorphism. -/
def AbHom.id (A : Over (Spec (.of L))) [GrpObj A] [IsCommMonObj A] : AbHom A A :=
  AbHom.mk' (𝟙 A)

/-- Multiplication by `n` on `A`, as an element of `End(A)`: `n • id`. -/
def mulHom (A : Over (Spec (.of L))) [GrpObj A] [IsCommMonObj A] (n : ℤ) : AbHom A A :=
  n • AbHom.id A

theorem toHom_mulHom (A : Over (Spec (.of L))) [GrpObj A] [IsCommMonObj A] (n : ℤ) :
    (mulHom A n).toHom = (𝟙 A : A ⟶ A) ^ n := by
  have : ∀ (m : ℤ), (m • AbHom.id A).toHom = (AbHom.id A).toHom ^ m := fun m => rfl
  rw [mulHom, this]
  rfl

/-- `n • f = f ≫ [n] = [n] ≫ f` for a homomorphism `f`. -/
theorem AbHom.zsmul_toHom (n : ℤ) (f : AbHom A B) :
    (n • f).toHom = f.toHom ≫ (𝟙 B : B ⟶ B) ^ n := by
  have : (n • f).toHom = f.toHom ^ n := rfl
  rw [this, GrpObj.comp_zpow, Category.comp_id]

theorem AbHom.mulHom_comp (n : ℤ) (f : AbHom A B) [IsCommMonObj A] :
    (mulHom A n).comp f = n • f := by
  haveI := f.isMonHom
  apply AbHom.ext
  have : (n • f).toHom = f.toHom ^ n := rfl
  rw [toHom_comp, toHom_mulHom, this, GrpObj.zpow_comp, Category.id_comp]

end KLOS.AV

end
