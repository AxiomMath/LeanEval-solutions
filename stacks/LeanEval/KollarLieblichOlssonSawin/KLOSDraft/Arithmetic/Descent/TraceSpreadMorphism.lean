module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadMorphismAux2

set_option maxSynthPendingDepth 3

/-!
# (S2) Spreading out a morphism from an algebraic extension `L` to a finite subextension

Let `K ⊆ L` be an algebraic field extension, `p : X ⟶ Spec K` quasi-compact and quasi-separated and
`q : Y ⟶ Spec K` locally of finite presentation.  Every `L`-morphism `X_L ⟶ Y_L` is the base change
of a `K₂`-morphism `X_{K₂} ⟶ Y_{K₂}` for a finite subextension `K₂` (EGA IV 8.8.2: `X_L = lim X_{K₂}`
with affine transition maps, and `Y` is locally of finite presentation).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent

variable {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L]

/-- `Spec K₂ ⟶ Spec K` for an intermediate field `K ⊆ K₂ ⊆ L`. -/
def specToBase (K₂ : IntermediateField K L) :
    Spec (CommRingCat.of K₂) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K K₂))

/-- `Spec L ⟶ Spec K₂`. -/
def specLTo (K₂ : IntermediateField K L) :
    Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K₂) :=
  Spec.map (CommRingCat.ofHom (algebraMap K₂ L))

/-- `Spec L ⟶ Spec K`. -/
def specLBase (K : Type u) [Field K] (L : Type u) [Field L] [Algebra K L] :
    Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- the comparison `X_L ⟶ X_{K₂}`. -/
def baseChangeComparison (K₂ : IntermediateField K L) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) :
    pullback p (specLBase K L) ⟶ pullback p (specToBase K₂) :=
  pullback.map p (specLBase K L) p (specToBase K₂) (𝟙 X) (specLTo K₂) (𝟙 _) (by simp)
    (by
      unfold specLBase specLTo specToBase
      rw [← Spec.map_comp]
      rfl)

section Spread

variable (K L)

/-- the diagram `K₂ ↦ Spec K₂` over the finite intermediate fields. -/
def specFieldDiagram : (FinSubFld K L)ᵒᵖ ⥤ Scheme.{u} := (fieldFun K L).op ⋙ Scheme.Spec

/-- the structure maps `Spec K₂ ⟶ Spec K`. -/
def specFieldToBase : specFieldDiagram K L ⟶ (Functor.const (FinSubFld K L)ᵒᵖ).obj
    (Spec (CommRingCat.of K)) where
  app i := Spec.map (CommRingCat.ofHom (algebraMap K i.unop.1))
  naturality {i j} f := by
    show Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (leOfHom f.unop)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K j.unop.1)) =
      Spec.map (CommRingCat.ofHom (algebraMap K i.unop.1)) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    rfl

/-- The cone over `specFieldDiagram` with vertex `Spec L`, obtained by applying `Spec` to the colimit cocone of finite subextensions of `L / K`. -/
def specFieldCone : Cone (specFieldDiagram K L) := Scheme.Spec.mapCone (fieldCocone K L).op

/-- `specFieldCone` is a limit cone when `L / K` is algebraic: `Spec L` is the limit of `Spec K'` over finite subextensions `K'`. -/
def specFieldConeIsLimit [Algebra.IsAlgebraic K L] : IsLimit (specFieldCone K L) :=
  isLimitOfPreserves Scheme.Spec (fieldCoconeIsColimit K L).op

lemma specFieldCone_comp (i : (FinSubFld K L)ᵒᵖ) :
    (specFieldCone K L).π.app i ≫ (specFieldToBase K L).app i = specLBase K L := by
  show Spec.map (CommRingCat.ofHom i.unop.1.val.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K i.unop.1)) = _
  rw [← Spec.map_comp]
  rfl

instance (i j : (FinSubFld K L)ᵒᵖ) (f : i ⟶ j) : IsAffineHom ((specFieldDiagram K L).map f) :=
  inferInstanceAs (IsAffineHom (Spec.map _))

instance (i : (FinSubFld K L)ᵒᵖ) : IsAffineHom ((specFieldToBase K L).app i) :=
  inferInstanceAs (IsAffineHom (Spec.map _))

variable {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))

/-- the diagram `K₂ ↦ X_{K₂}`. -/
abbrev baseChangeDiagram : (FinSubFld K L)ᵒᵖ ⥤ Scheme.{u} := pbDiagram p _ (specFieldToBase K L)

/-- the cone `X_L` over it. -/
abbrev baseChangeCone : Cone (baseChangeDiagram K L p) :=
  pbCone (x := p) (u := specFieldToBase K L) (specFieldCone K L) (specLBase K L)
    (specFieldCone_comp K L)

/-- `baseChangeCone` is a limit cone when `L / K` is algebraic, as a base change of the limit cone `specFieldCone`. -/
def baseChangeConeIsLimit [Algebra.IsAlgebraic K L] : IsLimit (baseChangeCone K L p) :=
  pbConeIsLimit _ _ _ (specFieldConeIsLimit K L)

lemma baseChangeCone_app (i : (FinSubFld K L)ᵒᵖ) :
    (baseChangeCone K L p).π.app i = baseChangeComparison i.unop.1 p := by
  apply pullback.hom_ext
  · exact (pbLeg_fst (x := p) (u := specFieldToBase K L) _ _ (specFieldCone_comp K L) i).trans
      (pullback.lift_fst _ _ _).symm
  · simp [baseChangeComparison, pullback.map]
    rfl

instance (i j : (FinSubFld K L)ᵒᵖ) (f : i ⟶ j) : IsAffineHom ((baseChangeDiagram K L p).map f) :=
  pbDiagram_isAffineHom p _ _ f

instance (i : (FinSubFld K L)ᵒᵖ) : IsAffineHom (pullback.fst p ((specFieldToBase K L).app i)) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback p _).flip inferInstance

instance [QuasiCompact p] (i : (FinSubFld K L)ᵒᵖ) :
    CompactSpace ((baseChangeDiagram K L p).obj i) := by
  have : QuasiCompact (pullback.fst p ((specFieldToBase K L).app i) ≫ p) := inferInstance
  exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst p ((specFieldToBase K L).app i) ≫ p)

instance [QuasiSeparated p] (i : (FinSubFld K L)ᵒᵖ) :
    QuasiSeparatedSpace ((baseChangeDiagram K L p).obj i) := by
  have : QuasiSeparated (pullback.fst p ((specFieldToBase K L).app i) ≫ p) := inferInstance
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst p ((specFieldToBase K L).app i) ≫ p)

/-- the structure maps `X_{K₂} ⟶ Spec K`. -/
def baseChangeToBase : baseChangeDiagram K L p ⟶ (Functor.const (FinSubFld K L)ᵒᵖ).obj
    (Spec (CommRingCat.of K)) where
  app i := pullback.fst p ((specFieldToBase K L).app i) ≫ p
  naturality {i j} f := by
    simp

end Spread

lemma baseChangeComparison_fst (K₂ : IntermediateField K L) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) :
    baseChangeComparison K₂ p ≫ pullback.fst p (specToBase K₂) = pullback.fst p (specLBase K L) :=
  pullback.lift_fst _ _ _

lemma baseChangeComparison_snd (K₂ : IntermediateField K L) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) :
    baseChangeComparison K₂ p ≫ pullback.snd p (specToBase K₂) =
      pullback.snd p (specLBase K L) ≫ specLTo K₂ :=
  pullback.lift_snd _ _ _

/-- **(S2) Spreading out a morphism** (EGA IV 8.8.2). -/
theorem spread_morphism [Algebra.IsAlgebraic K L] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K))
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation q]
    (f : pullback p (specLBase K L) ⟶ pullback q (specLBase K L))
    (hf : f ≫ pullback.snd q (specLBase K L) = pullback.snd p (specLBase K L)) :
    ∃ (K₂ : IntermediateField K L) (_ : FiniteDimensional K K₂)
      (f₂ : pullback p (specToBase K₂) ⟶ pullback q (specToBase K₂)),
      f₂ ≫ pullback.snd q (specToBase K₂) = pullback.snd p (specToBase K₂) ∧
      baseChangeComparison K₂ p ≫ f₂ = f ≫ baseChangeComparison K₂ q := by
  have ha : (baseChangeCone K L p).π ≫ baseChangeToBase K L p =
      (Functor.const _).map ((f ≫ pullback.fst q (specLBase K L)) ≫ q) := by
    ext i
    have h1 : (baseChangeCone K L p).π.app i ≫ pullback.fst p ((specFieldToBase K L).app i) ≫ p =
        pullback.fst p (specLBase K L) ≫ p := by
      rw [← Category.assoc]
      exact congrArg (· ≫ p) (pbLeg_fst (x := p) (u := specFieldToBase K L) _ _
        (specFieldCone_comp K L) i)
    have h2 : (f ≫ pullback.fst q (specLBase K L)) ≫ q = pullback.fst p (specLBase K L) ≫ p := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hf, pullback.condition]
    exact h1.trans h2.symm
  obtain ⟨i, g, hg1, hg2⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (baseChangeDiagram K L p) (baseChangeToBase K L p) q (baseChangeCone K L p)
    (baseChangeConeIsLimit K L p) (f ≫ pullback.fst q (specLBase K L)) ha
  let g' : pullback p (specToBase i.unop.1) ⟶ Y := g
  have hcond : g' ≫ q = pullback.snd p (specToBase i.unop.1) ≫ specToBase i.unop.1 := by
    rw [show g' ≫ q = g ≫ q from rfl, hg2]
    exact pullback.condition
  have hπ : baseChangeComparison i.unop.1 p ≫ g' = f ≫ pullback.fst q (specLBase K L) := by
    rw [← baseChangeCone_app K L p i]
    exact hg1
  refine ⟨i.unop.1, i.unop.2, pullback.lift g' (pullback.snd p (specToBase i.unop.1)) hcond,
    pullback.lift_snd _ _ _, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, hπ]
    rw [baseChangeComparison_fst]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, baseChangeComparison_snd,
      baseChangeComparison_snd _ q, reassoc_of% hf]

end KLOS.Descent

end
