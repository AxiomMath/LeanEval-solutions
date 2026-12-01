module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Curves
public import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationProperProjective
public import StacksFrontier.AlgebraicGeometry.Curves.ModelNormalization

set_option maxSynthPendingDepth 3

/-!
# Normalisation of a projective variety is an `NPVar` (helper for `normalisation_surface`)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry KLOS KLOS.LeanEvalDefs

universe u

namespace KLOS.P648.Hodge.Norm

variable {Z : Scheme.{u}} {k : Type u} [Field k] (p : Z ⟶ Spec (.of k)) [IsVariety k p]

theorem projective_normalization (hp : IsProjectiveHom p) :
    IsProjectiveHom (normalizationOverField k p ≫ p) := by
  haveI : IsProper p := isProper_of_isProjectiveHom hp
  have h1 : IsProjective p := by
    have := isProjectiveMorphism_of_isProjectiveHom hp
    exact (isProjective_iff_isProjectiveMorphism_of_isAffine p).mpr this
  have h2 := (isProper_and_isProjective_normalizationOverField k p).2 h1
  have := (isProjective_iff_isProjectiveMorphism_of_isAffine _).mp h2
  exact isProjectiveHom_of_isProjectiveMorphism this

theorem normal_normalization : IsNormalScheme (normalizationSchemeOverField k p) := by
  haveI : IsNormal (normalizationSchemeOverField k p) :=
    Scheme.isNormal_normalizationScheme Z _
  exact isNormalScheme_of_isNormal _

instance : IsVariety k (normalizationOverField k p ≫ p) := isVariety_normalizationOverField k p

theorem functionFieldMap_algebraMap (a : k) :
    letI : IrreducibleSpace Z := inferInstance
    letI : IrreducibleSpace (normalizationSchemeOverField k p) := inferInstance
    letI : Algebra k Z.functionField := functionFieldAlgebra p
    letI : Algebra k (normalizationSchemeOverField k p).functionField :=
      functionFieldAlgebra (normalizationOverField k p ≫ p)
    (Scheme.Hom.functionFieldMap (normalizationOverField k p)).hom
        (algebraMap k Z.functionField a) =
      algebraMap k (normalizationSchemeOverField k p).functionField a := by
  have := isDominant_normalizationOverField k p
  letI : Algebra k Z.functionField := functionFieldAlgebra p
  letI : Algebra k (normalizationSchemeOverField k p).functionField :=
    functionFieldAlgebra (normalizationOverField k p ≫ p)
  let _ : Nonempty (⊤ : Z.Opens) := ⟨⟨genericPoint Z, trivial⟩⟩
  let _ : Nonempty (⊤ : (normalizationSchemeOverField k p).Opens) :=
    ⟨⟨genericPoint (normalizationSchemeOverField k p), trivial⟩⟩
  have hle : (⊤ : (normalizationSchemeOverField k p).Opens) ≤
      normalizationOverField k p ⁻¹ᵁ (⊤ : Z.Opens) := by simp
  show (Scheme.Hom.functionFieldMap (normalizationOverField k p)).hom
      ((Z.germToFunctionField ⊤).hom
        ((p.appTop).hom (((Scheme.ΓSpecIso (.of k)).inv).hom a))) = _
  rw [Scheme.Hom.functionFieldMap_germToFunctionField (normalizationOverField k p) hle]
  show _ = ((normalizationSchemeOverField k p).germToFunctionField ⊤).hom
      (((normalizationOverField k p ≫ p).appTop).hom
        (((Scheme.ΓSpecIso (.of k)).inv).hom a))
  have happ : (normalizationOverField k p).appLE ⊤ ⊤ hle =
      (normalizationOverField k p).appTop := by
    rw [Scheme.Hom.appLE,
      show (homOfLE hle) = 𝟙 (⊤ : (normalizationSchemeOverField k p).Opens) from
        Subsingleton.elim _ _]
    simp only [TopologicalSpace.Opens.map_top, op_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [Scheme.Hom.comp_appTop]
  exact congrArg _ (congrFun (congrArg _ (congrArg CommRingCat.Hom.hom happ)) _)

theorem normalisation_general [CharZero k] (hp : IsProjectiveHom p)
    (hk : letI : IrreducibleSpace Z := inferInstance
      letI := functionFieldAlgebra p
      ∀ a : Z.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k Z.functionField)) :
    ∃ (S : Scheme.{u}) (g : S ⟶ Spec (.of k)) (hS : NPVar S k g) (ρ : S ⟶ Z),
      ρ ≫ p = g ∧ topologicalKrullDim S = topologicalKrullDim Z ∧ IsFinite ρ ∧
      Function.Surjective ρ.base ∧ (haveI := hS.irreducible; IsIso (ρ.stalkMap (genericPoint S))) ∧
      IsBirational ρ := by
  haveI : IsProper p := isProper_of_isProjectiveHom hp
  haveI : LocallyOfFiniteType p := inferInstance
  have hfin : IsFinite (normalizationOverField k p) := isFinite_normalizationOverField k p
  have hdom : IsDominant (normalizationOverField k p) := isDominant_normalizationOverField k p
  have hbir : IsBirational (normalizationOverField k p) :=
    Scheme.isBirational_normalization Z (finite_irreducibleComponents_of_locallyOfFiniteType k p)
  haveI hirr : IrreducibleSpace (normalizationSchemeOverField k p) :=
    haveI := (inferInstance : IsVariety k (normalizationOverField k p ≫ p)).toIsIntegral
    inferInstance
  have hstalk : IsIso ((normalizationOverField k p).stalkMap
      (genericPoint (normalizationSchemeOverField k p))) := by
    have hgen : genericPoint (normalizationSchemeOverField k p) ∈
        genericPoints (normalizationSchemeOverField k p) := by
      rw [genericPoints_eq_singleton]; rfl
    exact hbir.isIso_stalkMap _ hgen
  refine ⟨normalizationSchemeOverField k p, normalizationOverField k p ≫ p, ⟨inferInstance, hirr,
    normal_normalization p, projective_normalization p hp, ?_⟩, normalizationOverField k p, rfl,
    topologicalKrullDim_normalizationSchemeOverField k p, hfin, ?_, hstalk, hbir⟩
  · letI := functionFieldAlgebra (normalizationOverField k p ≫ p)
    letI := functionFieldAlgebra p
    intro a ha
    haveI : IsIso (Scheme.Hom.functionFieldMap (normalizationOverField k p)) :=
      isIso_functionFieldMap_normalizationOverField k p
    have hbij : Function.Bijective (Scheme.Hom.functionFieldMap (normalizationOverField k p)).hom :=
      ConcreteCategory.bijective_of_isIso _
    obtain ⟨b, rfl⟩ := hbij.2 a
    let φ : Z.functionField →ₐ[k] (normalizationSchemeOverField k p).functionField :=
      { (Scheme.Hom.functionFieldMap (normalizationOverField k p)).hom with
        commutes' := fun c => functionFieldMap_algebraMap p c }
    have hb : IsAlgebraic k b := (isAlgebraic_algHom_iff φ hbij.1).1 ha
    obtain ⟨c, rfl⟩ := hk b hb
    exact ⟨c, (functionFieldMap_algebraMap p c).symm⟩
  · have hc := (Scheme.Hom.isClosedMap (normalizationOverField k p)).isClosed_range
    have hd : DenseRange (normalizationOverField k p).base := hdom.denseRange
    intro x
    have : Set.range (normalizationOverField k p).base = Set.univ := by
      rw [← hc.closure_eq]; exact hd.closure_range
    have hx : x ∈ Set.range (normalizationOverField k p).base := by rw [this]; trivial
    exact hx

end KLOS.P648.Hodge.Norm

end
