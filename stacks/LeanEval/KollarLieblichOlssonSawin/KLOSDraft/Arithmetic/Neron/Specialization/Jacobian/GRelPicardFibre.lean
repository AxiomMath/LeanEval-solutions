module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDegreeConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianSchemeFirstCohomologyGenericPoint

set_option maxSynthPendingDepth 3

/-!
# The fibre of an abelian scheme at a field point is an abelian variety
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.MordellWeil.Weak.Spreading

universe u

namespace KLOS.Neron.Spec.G

/-- **The base change of an abelian scheme `P/Spec A` to a field point `Spec κ → Spec A` is an
abelian variety** (fibre at the image point is an abelian variety over the residue field, then
base change along the field extension). -/
theorem isAbelianVariety_restrict {A κ : Type u} [CommRing A] [Field κ] [Algebra A κ]
    (P : Over (Spec (CommRingCat.of A))) [GrpObj P] [IsAbelianScheme P] :
    IsAbelianVariety κ (restrictGrpObj κ P) := by
  set g : Spec (CommRingCat.of κ) ⟶ Spec (CommRingCat.of A) := specAlg A κ with hg
  let y : Spec (CommRingCat.of κ) := IsLocalRing.closedPoint κ
  haveI i : IsIso ((Spec (CommRingCat.of κ)).fromSpecResidueField y) :=
    DegConst.isIso_fromSpecResidueField_of_field y
  let x : Spec (CommRingCat.of A) := g y
  let s : Spec (CommRingCat.of κ) ⟶ Spec ((Spec (CommRingCat.of A)).residueField x) :=
    inv ((Spec (CommRingCat.of κ)).fromSpecResidueField y) ≫ Spec.map (g.residueFieldMap y)
  have hs : s ≫ (Spec (CommRingCat.of A)).fromSpecResidueField x = g := by
    simp only [s, Category.assoc]
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    simp
  have hfib := (IsAbelianScheme.fibre_isAbelianVariety (G := P) x)
  have hgi : GeometricallyIntegral (pullback.snd P.hom ((Spec (CommRingCat.of A)).fromSpecResidueField x)) :=
    hfib.toGeometricallyIntegral
  let h₁₁ : pullback P.hom g ⟶ pullback P.hom ((Spec (CommRingCat.of A)).fromSpecResidueField x) :=
    pullback.lift (pullback.fst P.hom g) (pullback.snd P.hom g ≫ s)
      (by rw [pullback.condition, Category.assoc, hs])
  have hw : h₁₁ ≫ pullback.snd P.hom ((Spec (CommRingCat.of A)).fromSpecResidueField x) =
      pullback.snd P.hom g ≫ s := pullback.lift_snd _ _ _
  have hout : IsPullback (h₁₁ ≫ pullback.fst P.hom ((Spec (CommRingCat.of A)).fromSpecResidueField x))
      (pullback.snd P.hom g) P.hom (s ≫ (Spec (CommRingCat.of A)).fromSpecResidueField x) := by
    rw [hs, pullback.lift_fst]
    exact IsPullback.of_hasPullback P.hom g
  have hleft : IsPullback h₁₁ (pullback.snd P.hom g)
      (pullback.snd P.hom ((Spec (CommRingCat.of A)).fromSpecResidueField x)) s :=
    IsPullback.of_right hout hw (IsPullback.of_hasPullback P.hom _)
  have hgi' : GeometricallyIntegral (pullback.snd P.hom g) :=
    MorphismProperty.of_isPullback hleft hgi
  haveI : IsProper (restrictGrpObj κ P).hom := inferInstanceAs (IsProper (pullback.snd P.hom g))
  haveI : GeometricallyIntegral (restrictGrpObj κ P).hom := hgi'
  haveI : IsIntegral (restrictGrpObj κ P).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (restrictGrpObj κ P).hom
  exact .mk (toIsProperVariety := .mk (toIsVariety := .mk))

end KLOS.Neron.Spec.G

end
