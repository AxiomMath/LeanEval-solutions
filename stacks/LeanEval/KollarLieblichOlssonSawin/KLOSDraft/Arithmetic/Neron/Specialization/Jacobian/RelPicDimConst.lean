module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicardFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.BaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyConstant

set_option maxSynthPendingDepth 3

/-!
# Constancy of the fibre dimension of an abelian scheme

For an abelian scheme `J` over `Spec A` and a ring map `ψ : A → M` to a field, the dimension of the
abelian variety `J_ψ` equals the dimension of the fibre of `J → Spec A` at the image point
(`Stacks 0D4J`: the fibre dimension of a proper flat finitely presented morphism is locally
constant).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.R2

theorem nonempty_pullback_iso_of_eq' {S T : Scheme.{u}} (J : Over S) {a b : T ⟶ S} (h : a = b) :
    Nonempty ((Over.pullback a).obj J ≅ (Over.pullback b).obj J) := by
  subst h; exact ⟨Iso.refl _⟩

/-- the fibre of the base change at `y` is the field extension of the fibre at `g y`
(copy of `KLOS.Descent.fibre_pullback_iso`, which lives in a file that cannot be imported here
without an import cycle). -/
theorem fibre_pullback_iso' {S T : Scheme.{u}} (g : T ⟶ S) (J : Over S) (y : T) :
    Nonempty ((Over.pullback (T.fromSpecResidueField y)).obj ((Over.pullback g).obj J) ≅
      (Over.pullback (Spec.map (g.residueFieldMap y))).obj
        ((Over.pullback (S.fromSpecResidueField (g y))).obj J)) := by
  obtain ⟨e⟩ := nonempty_pullback_iso_of_eq' J
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g y).symm
  exact ⟨((Over.pullbackComp (T.fromSpecResidueField y) g).app J).symm ≪≫ e ≪≫
    (Over.pullbackComp (Spec.map (g.residueFieldMap y)) (S.fromSpecResidueField (g y))).app J⟩

theorem topologicalKrullDim_eq_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] :
    topologicalKrullDim X = topologicalKrullDim Y :=
  IsHomeomorph.topologicalKrullDim_eq _
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (asIso e))).isHomeomorph

variable {A : Type u} [CommRing A] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
  [IsAbelianScheme J] {M : Type u} [Field M] (ψ : A →+* M)

/-- The point of `Spec A` under the (unique) point of `Spec M`. -/
def imagePt : Spec (CommRingCat.of A) :=
  (Spec.map (CommRingCat.ofHom ψ)) (IsLocalRing.closedPoint M)

theorem dim_restrict_eq_fiberDimension :
    ((Stacks.Groupoids.abelianVarietyDimension
      (@KLOS.MordellWeil.Weak.Spreading.restrictGrpObj A _ M _ ψ.toAlgebra J _) : ℕ) :
        WithBot ℕ∞) = J.hom.fiberDimension (imagePt ψ) := by
  letI : Algebra A M := ψ.toAlgebra
  let g : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom ψ)
  let y : Spec (CommRingCat.of M) := IsLocalRing.closedPoint M
  haveI : IsIso ((Spec (CommRingCat.of M)).fromSpecResidueField y) :=
    DegConst.isIso_fromSpecResidueField_of_field y
  let F : Over (Spec (CommRingCat.of M)) := (Over.pullback g).obj J
  haveI : IsAbelianVariety M F := isAbelianVariety_restrict J
  change ((Stacks.Groupoids.abelianVarietyDimension F : ℕ) : WithBot ℕ∞) = _
  rw [← Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension F]
  obtain ⟨e⟩ := fibre_pullback_iso' g J y
  have hs : imagePt ψ = g y := rfl
  let Fs : Over (Spec (CommRingCat.of ((Spec (CommRingCat.of A)).residueField (g y)))) :=
    (Over.pullback ((Spec (CommRingCat.of A)).fromSpecResidueField (g y))).obj J
  letI : Algebra ((Spec (CommRingCat.of A)).residueField (g y))
      ((Spec (CommRingCat.of M)).residueField y) := (g.residueFieldMap y).hom.toAlgebra
  haveI hFs : IsAbelianVariety ((Spec (CommRingCat.of A)).residueField (g y)) Fs :=
    IsAbelianScheme.fibre_isAbelianVariety (G := J) (g y)
  haveI hFM := AlgebraicGeometry.isAbelianVariety_pullbackObj
    (k := (Spec (CommRingCat.of A)).residueField (g y))
    (K := (Spec (CommRingCat.of M)).residueField y) Fs
  have h2 := KLOS.AV.abelianVarietyDimension_pullback
    (k := (Spec (CommRingCat.of A)).residueField (g y))
    (K := (Spec (CommRingCat.of M)).residueField y) Fs
  have h3 := Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension Fs
  let Fm : Over (Spec (CommRingCat.of ((Spec (CommRingCat.of M)).residueField y))) :=
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap
      ((Spec (CommRingCat.of A)).residueField (g y))
      ((Spec (CommRingCat.of M)).residueField y))))).obj Fs
  have h4 := Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension Fm
  have a1 : topologicalKrullDim F.left =
      topologicalKrullDim ((Over.pullback ((Spec (CommRingCat.of M)).fromSpecResidueField y)).obj F).left :=
    (topologicalKrullDim_eq_of_isIso
      (pullback.fst F.hom ((Spec (CommRingCat.of M)).fromSpecResidueField y))).symm
  have a2 : topologicalKrullDim ((Over.pullback ((Spec (CommRingCat.of M)).fromSpecResidueField y)).obj F).left =
      topologicalKrullDim Fm.left :=
    topologicalKrullDim_eq_of_isIso (e.hom.left : _ ⟶ Fm.left)
  calc topologicalKrullDim F.left = _ := a1
    _ = topologicalKrullDim Fm.left := a2
    _ = ((Stacks.Groupoids.abelianVarietyDimension Fm : ℕ) : WithBot ℕ∞) := h4
    _ = ((Stacks.Groupoids.abelianVarietyDimension Fs : ℕ) : WithBot ℕ∞) := by rw [h2]
    _ = topologicalKrullDim Fs.left := h3.symm
    _ = J.hom.fiberDimension (imagePt ψ) := rfl

/-- **Constancy of the fibre dimension of an abelian scheme over a domain.** -/
theorem dim_restrict_const [IsDomain A] {M₁ M₂ : Type u} [Field M₁] [Field M₂]
    (ψ₁ : A →+* M₁) (ψ₂ : A →+* M₂) :
    Stacks.Groupoids.abelianVarietyDimension
        (@KLOS.MordellWeil.Weak.Spreading.restrictGrpObj A _ M₁ _ ψ₁.toAlgebra J _) =
      Stacks.Groupoids.abelianVarietyDimension
        (@KLOS.MordellWeil.Weak.Spreading.restrictGrpObj A _ M₂ _ ψ₂.toAlgebra J _) := by
  have hfp : FinitePresentation J.hom := FinitePresentation.mk inferInstance inferInstance inferInstance
  have hlc := isLocallyConstant_fiberDimension J.hom hfp
  haveI : PreconnectedSpace (Spec (CommRingCat.of A)) := inferInstance
  have := hlc.apply_eq_of_preconnectedSpace (imagePt ψ₁) (imagePt ψ₂)
  rw [← dim_restrict_eq_fiberDimension J ψ₁, ← dim_restrict_eq_fiberDimension J ψ₂] at this
  exact_mod_cast this

end KLOS.Neron.Spec.R2

end
