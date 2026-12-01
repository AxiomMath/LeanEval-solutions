module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.BaseChange

set_option maxSynthPendingDepth 3

/-!
# The fibre of a constant family over a rational point is the original group object
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj
open scoped CategoryTheory.Obj

namespace KLOS.AV

variable {S X : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ X) (hg : g ≫ f = 𝟙 S) (B : Over S) [GrpObj B]

/-- The comparison `g^*(f^* B) ⟶ B` for a section `g` of `f`. -/
def fibreComp : (Over.pullback g).obj ((Over.pullback f).obj B) ⟶ B :=
  Over.homMk (pullback.fst _ _ ≫ pullback.fst _ _) (by
    change (pullback.fst (pullback.snd B.hom f) g ≫ pullback.fst B.hom f) ≫ B.hom =
      pullback.snd (pullback.snd B.hom f) g
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
      hg, Category.comp_id])

instance fibreComp_isMonHom : IsMonHom (fibreComp f g hg B) := by
  refine ⟨?_, ?_⟩
  · apply Over.OverMorphism.ext
    have e1 : pullback.fst (𝟙 S) f = pullback.snd (𝟙 S) f ≫ f := by
      simpa using pullback.condition (f := 𝟙 S) (g := f)
    have e2 : pullback.fst (𝟙 X) g = pullback.snd (𝟙 X) g ≫ g := by
      simpa using pullback.condition (f := 𝟙 X) (g := g)
    simp [fibreComp, e1, e2, Category.assoc, hg]
    try simp only [pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
    first
      | rw [IsIso.inv_hom_id_assoc, ← Category.assoc g f, hg, Category.id_comp]
      | rw [← Category.assoc g f, hg, Category.id_comp]
  · apply Over.OverMorphism.ext
    simp [fibreComp]
    try simp only [pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
    repeat rw [← Category.assoc]
    congr 1
    apply Over.tensorObj_ext
    · simp
      have h1 : (Functor.LaxMonoidal.μ (Over.pullback f) B B).left ≫
          pullback.fst (pullback.fst B.hom B.hom ≫ B.hom) f ≫ pullback.fst B.hom B.hom =
          pullback.fst (pullback.snd B.hom f) (pullback.snd B.hom f) ≫ pullback.fst B.hom f :=
        Over.μ_pullback_left_fst_fst (f := f) B B
      have h2 : (Functor.LaxMonoidal.μ (Over.pullback g) ((Over.pullback f).obj B)
            ((Over.pullback f).obj B)).left ≫
          pullback.fst (pullback.fst (pullback.snd B.hom f) (pullback.snd B.hom f) ≫
            pullback.snd B.hom f) g ≫
          pullback.fst (pullback.snd B.hom f) (pullback.snd B.hom f) =
          pullback.fst (pullback.snd (pullback.snd B.hom f) g)
            (pullback.snd (pullback.snd B.hom f) g) ≫ pullback.fst (pullback.snd B.hom f) g :=
        Over.μ_pullback_left_fst_fst (f := g) ((Over.pullback f).obj B) ((Over.pullback f).obj B)
      rw [h1, ← Category.assoc, ← Category.assoc, Category.assoc _ _
        (pullback.fst (pullback.snd B.hom f) (pullback.snd B.hom f)), h2]
      simp
    · simp
      have h1 : (Functor.LaxMonoidal.μ (Over.pullback f) B B).left ≫
          pullback.fst (pullback.fst B.hom B.hom ≫ B.hom) f ≫ pullback.snd B.hom B.hom =
          pullback.snd (pullback.snd B.hom f) (pullback.snd B.hom f) ≫ pullback.fst B.hom f :=
        Over.μ_pullback_left_fst_snd (f := f) B B
      have h2 : (Functor.LaxMonoidal.μ (Over.pullback g) ((Over.pullback f).obj B)
            ((Over.pullback f).obj B)).left ≫
          pullback.fst (pullback.fst (pullback.snd B.hom f) (pullback.snd B.hom f) ≫
            pullback.snd B.hom f) g ≫
          pullback.snd (pullback.snd B.hom f) (pullback.snd B.hom f) =
          pullback.snd (pullback.snd (pullback.snd B.hom f) g)
            (pullback.snd (pullback.snd B.hom f) g) ≫ pullback.fst (pullback.snd B.hom f) g :=
        Over.μ_pullback_left_fst_snd (f := g) ((Over.pullback f).obj B) ((Over.pullback f).obj B)
      rw [h1, ← Category.assoc, ← Category.assoc, Category.assoc _ _
        (pullback.snd (pullback.snd B.hom f) (pullback.snd B.hom f)), h2]
      simp

/-- The section `b ↦ (b, g (B.hom b))` of `B ×_S X ⟶ B`. -/
def fibreSec : B.left ⟶ pullback B.hom f :=
  pullback.lift (𝟙 _) (B.hom ≫ g) (by rw [Category.id_comp, Category.assoc, hg, Category.comp_id])

theorem fibreSec_fst : fibreSec f g hg B ≫ pullback.fst B.hom f = 𝟙 _ := pullback.lift_fst _ _ _

theorem fibreSec_snd : fibreSec f g hg B ≫ pullback.snd B.hom f = B.hom ≫ g :=
  pullback.lift_snd _ _ _

/-- The inverse of the comparison: `b ↦ (b, g(f b))`. -/
def fibreCompInv : B.left ⟶ ((Over.pullback g).obj ((Over.pullback f).obj B)).left :=
  pullback.lift (fibreSec f g hg B) B.hom (fibreSec_snd f g hg B)

theorem fibreCompInv_fst : fibreCompInv f g hg B ≫ pullback.fst ((Over.pullback f).obj B).hom g =
    fibreSec f g hg B := pullback.lift_fst _ _ _

theorem fibreCompInv_snd : fibreCompInv f g hg B ≫ pullback.snd ((Over.pullback f).obj B).hom g =
    B.hom := pullback.lift_snd _ _ _

theorem fibreComp_left : (fibreComp f g hg B).left =
    pullback.fst ((Over.pullback f).obj B).hom g ≫ pullback.fst B.hom f := rfl

theorem fibreComp_left_comp_inv : (fibreComp f g hg B).left ≫ fibreCompInv f g hg B = 𝟙 _ := by
  have hw : (fibreComp f g hg B).left ≫ B.hom = pullback.snd ((Over.pullback f).obj B).hom g :=
    Over.w (fibreComp f g hg B)
  apply pullback.hom_ext
  · rw [Category.assoc, fibreCompInv_fst, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, fibreSec_fst, Category.comp_id, fibreComp_left]
    · rw [Category.assoc, fibreSec_snd, ← Category.assoc, hw]
      exact (pullback.condition (f := pullback.snd B.hom f) (g := g)).symm
  · rw [Category.assoc, fibreCompInv_snd, hw, Category.id_comp]

theorem fibreComp_inv_comp_left : fibreCompInv f g hg B ≫ (fibreComp f g hg B).left = 𝟙 _ := by
  rw [fibreComp_left, ← Category.assoc, fibreCompInv_fst, fibreSec_fst]

instance fibreComp_isIso : IsIso (fibreComp f g hg B) := by
  haveI : IsIso (fibreComp f g hg B).left :=
    ⟨fibreCompInv f g hg B, fibreComp_left_comp_inv f g hg B, fibreComp_inv_comp_left f g hg B⟩
  haveI : IsIso ((Over.forget S).map (fibreComp f g hg B)) := this
  exact isIso_of_reflects_iso _ (Over.forget S)

theorem fibreComp_inv_left : (inv (fibreComp f g hg B)).left = fibreCompInv f g hg B := by
  have h1 : (fibreComp f g hg B).left ≫ (inv (fibreComp f g hg B)).left = 𝟙 _ := by
    rw [← Over.comp_left, IsIso.hom_inv_id]; rfl
  calc (inv (fibreComp f g hg B)).left
      = (fibreCompInv f g hg B ≫ (fibreComp f g hg B).left) ≫ (inv (fibreComp f g hg B)).left := by
        rw [fibreComp_inv_comp_left, Category.id_comp]
    _ = fibreCompInv f g hg B := by rw [Category.assoc, h1, Category.comp_id]

theorem pullbackMap_left_fst {T S' : Scheme.{u}} (p : T ⟶ S') {A B : Over S'} (h : A ⟶ B) :
    ((Over.pullback p).map h).left ≫ pullback.fst B.hom p = pullback.fst A.hom p ≫ h.left :=
  pullback.lift_fst _ _ _

theorem pullbackMap_left_snd {T S' : Scheme.{u}} (p : T ⟶ S') {A B : Over S'} (h : A ⟶ B) :
    ((Over.pullback p).map h).left ≫ pullback.snd B.hom p = pullback.snd A.hom p :=
  pullback.lift_snd _ _ _

end KLOS.AV

end
