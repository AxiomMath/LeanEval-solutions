module

public import Mathlib.CategoryTheory.Monoidal.Grp

set_option maxSynthPendingDepth 3

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace KLOS.E1

variable {C D : Type*} [Category C] [CartesianMonoidalCategory C] [Category D]
  [CartesianMonoidalCategory D] (H : C ⥤ D) [H.Monoidal] {X : C}
  (one : 𝟙_ C ⟶ X) (mul : X ⊗ X ⟶ X) (inv : X ⟶ X)

theorem ind_one_mul_iff :
    ((Functor.LaxMonoidal.ε H ≫ H.map one) ▷ H.obj X ≫
        (Functor.LaxMonoidal.μ H X X ≫ H.map mul) = (λ_ (H.obj X)).hom) ↔
      H.map (one ▷ X ≫ mul) = H.map (λ_ X).hom := by
  have key1 : H.map (one ▷ X ≫ mul) =
      (δ H (𝟙_ C) X ≫ Functor.OplaxMonoidal.η H ▷ H.obj X) ≫
        ((Functor.LaxMonoidal.ε H ≫ H.map one) ▷ H.obj X ≫
          (Functor.LaxMonoidal.μ H X X ≫ H.map mul)) := by
    rw [Functor.map_comp, Functor.Monoidal.map_whiskerRight]
    simp
  have key2 : H.map (λ_ X).hom =
      (δ H (𝟙_ C) X ≫ Functor.OplaxMonoidal.η H ▷ H.obj X) ≫ (λ_ (H.obj X)).hom := by
    rw [Functor.Monoidal.map_leftUnitor]; simp
  rw [key1, key2]
  constructor
  · intro h; rw [h]
  · intro h; exact (cancel_epi _).1 h

theorem ind_mul_one_iff :
    (H.obj X ◁ (Functor.LaxMonoidal.ε H ≫ H.map one) ≫
        (Functor.LaxMonoidal.μ H X X ≫ H.map mul) = (ρ_ (H.obj X)).hom) ↔
      H.map (X ◁ one ≫ mul) = H.map (ρ_ X).hom := by
  have key1 : H.map (X ◁ one ≫ mul) =
      (δ H X (𝟙_ C) ≫ H.obj X ◁ Functor.OplaxMonoidal.η H) ≫
        (H.obj X ◁ (Functor.LaxMonoidal.ε H ≫ H.map one) ≫
          (Functor.LaxMonoidal.μ H X X ≫ H.map mul)) := by
    rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft]
    simp
  have key2 : H.map (ρ_ X).hom =
      (δ H X (𝟙_ C) ≫ H.obj X ◁ Functor.OplaxMonoidal.η H) ≫ (ρ_ (H.obj X)).hom := by
    rw [Functor.Monoidal.map_rightUnitor]; simp
  rw [key1, key2]
  constructor
  · intro h; rw [h]
  · intro h; exact (cancel_epi _).1 h

theorem ind_mul_assoc_iff :
    ((Functor.LaxMonoidal.μ H X X ≫ H.map mul) ▷ H.obj X ≫
        (Functor.LaxMonoidal.μ H X X ≫ H.map mul) =
      (α_ (H.obj X) (H.obj X) (H.obj X)).hom ≫ H.obj X ◁ (Functor.LaxMonoidal.μ H X X ≫ H.map mul) ≫
        (Functor.LaxMonoidal.μ H X X ≫ H.map mul)) ↔
      H.map (mul ▷ X ≫ mul) = H.map ((α_ X X X).hom ≫ X ◁ mul ≫ mul) := by
  have key1 : H.map (mul ▷ X ≫ mul) =
      (δ H (X ⊗ X) X ≫ δ H X X ▷ H.obj X) ≫
        ((Functor.LaxMonoidal.μ H X X ≫ H.map mul) ▷ H.obj X ≫
          (Functor.LaxMonoidal.μ H X X ≫ H.map mul)) := by
    rw [Functor.map_comp, Functor.Monoidal.map_whiskerRight]
    simp
  have key2 : H.map ((α_ X X X).hom ≫ X ◁ mul ≫ mul) =
      (δ H (X ⊗ X) X ≫ δ H X X ▷ H.obj X) ≫
        ((α_ (H.obj X) (H.obj X) (H.obj X)).hom ≫ H.obj X ◁ (Functor.LaxMonoidal.μ H X X ≫ H.map mul) ≫
        (Functor.LaxMonoidal.μ H X X ≫ H.map mul)) := by
    rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_whiskerLeft]
    simp
  rw [key1, key2]
  constructor
  · intro h; rw [h]
  · intro h; exact (cancel_epi _).1 h

theorem ind_left_inv_iff :
    (lift (H.map inv) (𝟙 (H.obj X)) ≫ (Functor.LaxMonoidal.μ H X X ≫ H.map mul) =
        toUnit _ ≫ (Functor.LaxMonoidal.ε H ≫ H.map one)) ↔
      H.map (lift inv (𝟙 X) ≫ mul) = H.map (toUnit X ≫ one) := by
  have e1 : H.map (lift inv (𝟙 X) ≫ mul) =
      lift (H.map inv) (𝟙 (H.obj X)) ≫ (Functor.LaxMonoidal.μ H X X ≫ H.map mul) := by
    rw [Functor.map_comp, ← Functor.Monoidal.lift_μ_assoc]; simp
  have e2 : H.map (toUnit X ≫ one) = toUnit _ ≫ (Functor.LaxMonoidal.ε H ≫ H.map one) := by
    rw [Functor.map_comp, ← Functor.Monoidal.toUnit_ε_assoc]
  rw [e1, e2]

theorem ind_right_inv_iff :
    (lift (𝟙 (H.obj X)) (H.map inv) ≫ (Functor.LaxMonoidal.μ H X X ≫ H.map mul) =
        toUnit _ ≫ (Functor.LaxMonoidal.ε H ≫ H.map one)) ↔
      H.map (lift (𝟙 X) inv ≫ mul) = H.map (toUnit X ≫ one) := by
  have e1 : H.map (lift (𝟙 X) inv ≫ mul) =
      lift (𝟙 (H.obj X)) (H.map inv) ≫ (Functor.LaxMonoidal.μ H X X ≫ H.map mul) := by
    rw [Functor.map_comp, ← Functor.Monoidal.lift_μ_assoc]; simp
  have e2 : H.map (toUnit X ≫ one) = toUnit _ ≫ (Functor.LaxMonoidal.ε H ≫ H.map one) := by
    rw [Functor.map_comp, ← Functor.Monoidal.toUnit_ε_assoc]
  rw [e1, e2]


/-! ### Relation of data on `F X` to a group object `G` -/

section Rel

variable {E : Type*} [Category E] [CartesianMonoidalCategory E]
  (F : C ⥤ E) [F.Monoidal] (G : E) [GrpObj G] (β : F.obj X ≅ G)

/-- `one` is the unit of the transported structure. -/
def Rel1 : Prop := Functor.LaxMonoidal.ε F ≫ F.map one ≫ β.hom = MonObj.one (X := G)

/-- `mul` is the multiplication of the transported structure. -/
def Rel2 : Prop :=
  Functor.LaxMonoidal.μ F X X ≫ F.map mul ≫ β.hom = (β.hom ⊗ₘ β.hom) ≫ MonObj.mul (X := G)

/-- `inv` is the inverse of the transported structure. -/
def Rel3 : Prop := F.map inv ≫ β.hom = β.hom ≫ GrpObj.inv (X := G)

variable {C' : Type*} [Category C'] [CartesianMonoidalCategory C']
  (T : C ⥤ C') [T.Monoidal] (P' : C' ⥤ E) [P'.Monoidal] (c : T ⋙ P' ≅ F)

theorem Rel1.up (h : Rel1 one F G β) :
    Rel1 (Functor.LaxMonoidal.ε T ≫ T.map one) P' G (c.app X ≪≫ β) := by
  unfold Rel1 at *
  have hc : Functor.LaxMonoidal.ε (T ⋙ P') ≫ c.hom.app (𝟙_ C) = Functor.LaxMonoidal.ε F :=
    NatTrans.IsMonoidal.unit (τ := c.hom)
  rw [← h, ← hc]
  have := c.hom.naturality one
  simp only [Functor.comp_map] at this
  simp only [Functor.map_comp, Iso.trans_hom, Iso.app_hom, Category.assoc, Functor.comp_obj]
  rw [reassoc_of% this]
  simp [Functor.LaxMonoidal.comp_ε]

theorem Rel2.up (h : Rel2 mul F G β) :
    Rel2 (Functor.LaxMonoidal.μ T X X ≫ T.map mul) P' G (c.app X ≪≫ β) := by
  unfold Rel2 at *
  have hc := NatTrans.IsMonoidal.tensor (τ := c.hom) X X
  have hc' : Functor.LaxMonoidal.μ P' (T.obj X) (T.obj X) ≫ P'.map (Functor.LaxMonoidal.μ T X X) ≫
      c.hom.app (X ⊗ X) = (c.hom.app X ⊗ₘ c.hom.app X) ≫ Functor.LaxMonoidal.μ F X X := by
    rw [← hc]; simp [Functor.LaxMonoidal.comp_μ]
  have := c.hom.naturality mul
  simp only [Functor.comp_map] at this
  simp only [Functor.map_comp, Iso.trans_hom, Iso.app_hom, Category.assoc, Functor.comp_obj]
  rw [reassoc_of% this, reassoc_of% hc', h]
  simp [tensorHom_comp_tensorHom_assoc]

theorem Rel3.up (h : Rel3 inv F G β) :
    Rel3 (T.map inv) P' G (c.app X ≪≫ β) := by
  unfold Rel3 at *
  have := c.hom.naturality inv
  simp only [Functor.comp_map] at this
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, Functor.comp_obj]
  rw [reassoc_of% this, h]

end Rel


section Transport

variable {E : Type*} [Category E] [CartesianMonoidalCategory E] {Y G : E} [GrpObj G]

/-- Data on `Y` that matches the group structure of `G` under `β : Y ≅ G` satisfies the group
axioms. -/
theorem axioms_of_iso (β : Y ≅ G) (o : 𝟙_ E ⟶ Y) (m : Y ⊗ Y ⟶ Y) (i : Y ⟶ Y)
    (ho : o ≫ β.hom = MonObj.one (X := G))
    (hm : m ≫ β.hom = (β.hom ⊗ₘ β.hom) ≫ MonObj.mul (X := G))
    (hi : i ≫ β.hom = β.hom ≫ GrpObj.inv (X := G)) :
    o ▷ Y ≫ m = (λ_ Y).hom ∧ Y ◁ o ≫ m = (ρ_ Y).hom ∧
      (m ▷ Y) ≫ m = (α_ Y Y Y).hom ≫ (Y ◁ m) ≫ m ∧
      lift i (𝟙 Y) ≫ m = toUnit Y ≫ o ∧ lift (𝟙 Y) i ≫ m = toUnit Y ≫ o := by
  letI : GrpObj Y := GrpObj.ofIso β.symm
  have e1 : o = MonObj.one (X := Y) := by
    simp only [this, GrpObj.ofIso, MonObj.ofIso_one, Iso.symm_hom]
    rw [← cancel_mono β.hom, ho]; simp
  have e2 : m = MonObj.mul (X := Y) := by
    simp only [this, GrpObj.ofIso, MonObj.ofIso_mul, Iso.symm_hom, Iso.symm_inv]
    rw [← cancel_mono β.hom, hm]; simp
  have e3 : i = GrpObj.inv (X := Y) := by
    simp only [this, GrpObj.ofIso_inv, Iso.symm_hom, Iso.symm_inv]
    rw [← cancel_mono β.hom, hi]; simp
  subst e1 e2 e3
  exact ⟨MonObj.one_mul Y, MonObj.mul_one Y, MonObj.mul_assoc Y, GrpObj.left_inv Y,
    GrpObj.right_inv Y⟩

end Transport


/-! ### The group axioms for loose data -/

section Ax

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {X : C}

/-- Left unit axiom. -/
def Ax1 (o : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X) : Prop := o ▷ X ≫ m = (λ_ X).hom
/-- Right unit axiom. -/
def Ax2 (o : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X) : Prop := X ◁ o ≫ m = (ρ_ X).hom
/-- Associativity axiom. -/
def Ax3 (m : X ⊗ X ⟶ X) : Prop := (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m
/-- Left inverse axiom. -/
def Ax4 (o : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X) (i : X ⟶ X) : Prop :=
  lift i (𝟙 X) ≫ m = toUnit X ≫ o
/-- Right inverse axiom. -/
def Ax5 (o : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X) (i : X ⟶ X) : Prop :=
  lift (𝟙 X) i ≫ m = toUnit X ≫ o

variable {D : Type*} [Category D] [CartesianMonoidalCategory D] (H : C ⥤ D) [H.Monoidal]
  {o : 𝟙_ C ⟶ X} {m : X ⊗ X ⟶ X} {i : X ⟶ X}

theorem Ax1.ind (h : Ax1 o m) :
    Ax1 (Functor.LaxMonoidal.ε H ≫ H.map o) (Functor.LaxMonoidal.μ H X X ≫ H.map m) :=
  (ind_one_mul_iff H o m).2 (congrArg H.map h)
theorem Ax2.ind (h : Ax2 o m) :
    Ax2 (Functor.LaxMonoidal.ε H ≫ H.map o) (Functor.LaxMonoidal.μ H X X ≫ H.map m) :=
  (ind_mul_one_iff H o m).2 (congrArg H.map h)
theorem Ax3.ind (h : Ax3 m) : Ax3 (Functor.LaxMonoidal.μ H X X ≫ H.map m) :=
  (ind_mul_assoc_iff H m).2 (by
    have := congrArg H.map h
    simpa [Functor.map_comp] using this)
theorem Ax4.ind (h : Ax4 o m i) :
    Ax4 (Functor.LaxMonoidal.ε H ≫ H.map o) (Functor.LaxMonoidal.μ H X X ≫ H.map m) (H.map i) :=
  (ind_left_inv_iff H o m i).2 (congrArg H.map h)
theorem Ax5.ind (h : Ax5 o m i) :
    Ax5 (Functor.LaxMonoidal.ε H ≫ H.map o) (Functor.LaxMonoidal.μ H X X ≫ H.map m) (H.map i) :=
  (ind_right_inv_iff H o m i).2 (congrArg H.map h)

end Ax

end KLOS.E1
