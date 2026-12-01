module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadColim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Core of the spreading-out argument

Applying `Spec` to the colimit of `TraceSpreadColim` exhibits `Spec (A ⊗ₖ Ω)` as a cofiltered
limit of affine `Spec (A ⊗ₖ S)` over `Spec A`, with affine transition maps. Since `J → Spec A` is
locally of finite presentation, a section over the limit factors through some stage.

## Main results
* `KLOS.Descent.specConeIsLimit` : `Spec (A ⊗ₖ Ω)` is the limit of the diagram `specDiagram`.
* `KLOS.Descent.spread_core` : a point of `J` over `A ⊗ₖ Ω` descends to some `Spec (A ⊗ₖ S)`
  with `S` finitely generated.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable (k A Ω : Type u) [Field k] [CommRing A] [Algebra k A] [Field Ω] [Algebra k Ω]

/-- the diagram of schemes `S ↦ Spec (A ⊗ S)` over `Spec A`. -/
def specDiagram : (FGSub k Ω)ᵒᵖ ⥤ Scheme.{u} := (tensorFun k A Ω).op ⋙ Scheme.Spec

/-- The cone over `specDiagram` with vertex `Spec (Ω ⊗[k] A)`, obtained by applying `Spec` to the colimit cocone. -/
def specCone : Cone (specDiagram k A Ω) := Scheme.Spec.mapCone (tensorCocone k A Ω).op

/-- `specCone` is a limit cone: `Spec (Ω ⊗ A)` is the limit of the `Spec (S ⊗ A)` over finitely generated subalgebras `S ⊆ Ω`. -/
def specConeIsLimit : IsLimit (specCone k A Ω) :=
  isLimitOfPreserves Scheme.Spec (tensorCoconeIsColimit k A Ω).op

/-- `A → A ⊗ S`. -/
def baseHom (S : FGSub k Ω) : CommRingCat.of A ⟶ (tensorFun k A Ω).obj S :=
  CommRingCat.ofHom (algebraMap A (TensorProduct k A S.1))

/-- the structure maps to `Spec A`. -/
def specDiagramToBase : specDiagram k A Ω ⟶ (Functor.const (FGSub k Ω)ᵒᵖ).obj (Spec (CommRingCat.of A)) where
  app i := Spec.map (baseHom k A Ω i.unop)
  naturality {i j} f := by
    show Spec.map ((tensorFun k A Ω).map f.unop) ≫ Spec.map (baseHom k A Ω j.unop) =
      Spec.map (baseHom k A Ω i.unop) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1

instance (i j : (FGSub k Ω)ᵒᵖ) (f : i ⟶ j) : IsAffineHom ((specDiagram k A Ω).map f) :=
  inferInstanceAs (IsAffineHom (Spec.map ((tensorFun k A Ω).map f.unop)))

instance (i : (FGSub k Ω)ᵒᵖ) : CompactSpace ((specDiagram k A Ω).obj i) :=
  inferInstanceAs (CompactSpace (Spec ((tensorFun k A Ω).obj i.unop)))

instance (i : (FGSub k Ω)ᵒᵖ) : QuasiSeparatedSpace ((specDiagram k A Ω).obj i) :=
  inferInstanceAs (QuasiSeparatedSpace (Spec ((tensorFun k A Ω).obj i.unop)))

variable {k A Ω} (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
  [LocallyOfFinitePresentation J.hom]

theorem spread_core (s : PtsAt J (algebraMap A (TensorProduct k A Ω))) :
    ∃ (i : (FGSub k Ω)ᵒᵖ) (g : (specDiagram k A Ω).obj i ⟶ J.left),
      (specCone k A Ω).π.app i ≫ g = s.left ∧
      g ≫ J.hom = (specDiagramToBase k A Ω).app i := by
  refine Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation (specDiagram k A Ω)
    (specDiagramToBase k A Ω) J.hom (specCone k A Ω) (specConeIsLimit k A Ω) s.left ?_
  ext i
  have hs : s.left ≫ J.hom = Spec.map (CommRingCat.ofHom (algebraMap A (TensorProduct k A Ω))) := by
    simpa using Over.w s
  show Spec.map ((tensorCocone k A Ω).ι.app i.unop) ≫ Spec.map (baseHom k A Ω i.unop) =
    Over.Hom.left s ≫ J.hom
  rw [hs]
  rw [← Spec.map_comp]
  congr 1

end KLOS.Descent
end
