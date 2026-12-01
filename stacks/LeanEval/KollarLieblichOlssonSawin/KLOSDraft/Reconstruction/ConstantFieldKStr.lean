module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ConstantFieldProj

set_option maxSynthPendingDepth 3

/-!
# The `κ`-structure on `X` for an abstract constant field `κ`

If `κ → K(X)` is a constant field (`IsConstantField`), then `κ ≃ Γ(X, ⊤)` and `X` carries a
projective, geometrically integral structure morphism `g : X ⟶ Spec κ` compatible with `κ → K(X)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

/-- A field embedding is a ring isomorphism onto its range. -/
def ringEquivRange {A B : Type*} [Field A] [Field B] (a : A →+* B) : A ≃+* a.range :=
  RingEquiv.ofBijective a.rangeRestrict
    ⟨fun _ _ h => a.injective (congrArg Subtype.val h), a.rangeRestrict_surjective⟩

theorem geometricallyReduced_comp_isIso {X Y Z : Scheme.{u}} (g : X ⟶ Y) (e : Y ⟶ Z) [CategoryTheory.IsIso e]
    [AlgebraicGeometry.GeometricallyReduced g] : AlgebraicGeometry.GeometricallyReduced (g ≫ e) := by
  rw [AlgebraicGeometry.GeometricallyReduced.eq_geometrically] at *
  exact ((MorphismProperty.cancel_right_of_respectsIso _ g e).mpr ‹_›)

theorem geometricallyIrreducible_comp_isIso {X Y Z : Scheme.{u}} (g : X ⟶ Y) (e : Y ⟶ Z) [CategoryTheory.IsIso e]
    [AlgebraicGeometry.GeometricallyIrreducible g] : AlgebraicGeometry.GeometricallyIrreducible (g ≫ e) := by
  rw [AlgebraicGeometry.GeometricallyIrreducible.eq_geometrically] at *
  exact ((MorphismProperty.cancel_right_of_respectsIso _ g e).mpr ‹_›)

theorem exists_structureMorphism (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (hX : IsNormalScheme X) {K : Type u} [Field K] [CharZero K] (f : X ⟶ Spec (.of K))
    (hf : IsProjectiveHom f) (κ : Type u) [Field κ] [Algebra κ X.functionField]
    (hc : IsConstantField X κ) :
    ∃ g : X ⟶ Spec (.of κ), IsProjectiveHom g ∧ GeometricallyReduced g ∧
      GeometricallyIrreducible g ∧
      ∀ c : κ, X.germToFunctionField ⊤ (((Scheme.ΓSpecIso (.of κ)).inv ≫ g.appTop) c) =
        algebraMap κ X.functionField c := by
  have : IsProper f := isProper_of_isProjectiveHom hf
  have hc' := isConstantField_constantField X hX f
  have hrange : Set.range (algebraMap κ X.functionField) =
      Set.range (algebraMap (constantField f) X.functionField) := by
    ext g; rw [← hc g, ← hc' g]
  let e : κ ≃+* constantField f :=
    ((ringEquivRange (algebraMap κ X.functionField)).trans
      (RingEquiv.subringCongr (by ext x; exact Set.ext_iff.mp hrange x))).trans
      (ringEquivRange (algebraMap (constantField f) X.functionField)).symm
  have hj : ∀ c, algebraMap (constantField f) X.functionField (e c) =
      algebraMap κ X.functionField c := fun c => by
    exact congrArg Subtype.val ((ringEquivRange (algebraMap (constantField f)
      X.functionField)).apply_symm_apply (RingEquiv.subringCongr
        (by ext x; exact Set.ext_iff.mp hrange x) (ringEquivRange (algebraMap κ X.functionField) c)))
  have := geometricallyIntegral_toSpec f hX
  let eI := e.toCommRingCatIso
  have : CategoryTheory.IsIso (Spec.map eI.hom) := inferInstance
  refine ⟨constantField.toSpec f ≫ Spec.map eI.hom, ?_, ?_, ?_, ?_⟩
  · refine isProjectiveHom_of_comp f
      (e.symm.toRingHom.comp (algebraMap K (constantField f))) _ ?_ hf
    rw [Category.assoc, ← Spec.map_comp]
    have h : CommRingCat.ofHom (e.symm.toRingHom.comp (algebraMap K (constantField f))) ≫ eI.hom =
        CommRingCat.ofHom (algebraMap K (constantField f)) := by
      ext c; simp [eI]
    rw [h]; exact constantField.toSpec_comp f
  · exact geometricallyReduced_comp_isIso _ _
  · exact geometricallyIrreducible_comp_isIso _ _
  · intro c
    rw [← hj c]
    have hg : (Scheme.ΓSpecIso (.of κ)).inv ≫ (constantField.toSpec f ≫ Spec.map eI.hom).appTop =
        eI.hom := by
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc]
      show eI.hom ≫ (Scheme.ΓSpecIso (CommRingCat.of (constantField f))).inv ≫
        X.toSpecΓ.appTop = eI.hom
      rw [Scheme.toSpecΓ_appTop]
      have h : (Scheme.ΓSpecIso (CommRingCat.of (constantField f))).inv ≫
          (Scheme.ΓSpecIso Γ(X, ⊤)).hom = 𝟙 (CommRingCat.of (constantField f)) :=
        (Scheme.ΓSpecIso (CommRingCat.of (constantField f))).inv_hom_id
      rw [h]
      exact Category.comp_id _
    rw [hg]
    rfl

end KLOS

end
