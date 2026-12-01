module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# Local algebra of the stalk at a closed point (helper for `isGeomRational_of_smoothBasePoint`)

For `f : X ⟶ Spec k` of finite type, `X` integral, the stalk `𝒪_{X,x}` is a `k`-algebra, the
`k`-structure is compatible with the one of `K(X)` (`IsScalarTower k 𝒪_{X,x} K(X)`),
`𝒪_{X,x}` is essentially of finite type over `k`, and for closed `x` the residue field is finite
over `k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Rat

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The `k`-algebra structure on the stalk `𝒪_{X,x}` induced by `f : X ⟶ Spec k`. -/
@[instance_reducible]
def stalkAlgebra (f : X ⟶ Spec (.of k)) (x : X) : Algebra k (X.presheaf.stalk x) :=
  (((X.presheaf.germ ⊤ x trivial).hom.comp (f.appTop.hom.comp
    (Scheme.ΓSpecIso (.of k)).inv.hom))).toAlgebra

theorem isScalarTower_stalk [IsIntegral X] (f : X ⟶ Spec (.of k)) (x : X) :
    letI := functionFieldAlgebra f
    letI := stalkAlgebra f x
    IsScalarTower k (X.presheaf.stalk x) X.functionField := by
  letI := functionFieldAlgebra f
  letI := stalkAlgebra f x
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  change _ = algebraMap (X.presheaf.stalk x) X.functionField
    (X.presheaf.germ ⊤ x trivial (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)))
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨x, trivial⟩⟩
  erw [Scheme.algebraMap_germ_eq_germToFunctionField]
  rfl

theorem essFiniteType_stalk (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    letI := stalkAlgebra f x
    Algebra.EssFiniteType k (X.presheaf.stalk x) := by
  letI := stalkAlgebra f x
  have h2 : (f.stalkMap x).hom.EssFiniteType := LocallyOfFiniteType.stalkMap f x
  have h1 : ((Spec (.of k)).presheaf.germ ⊤ (f x) trivial).hom.EssFiniteType := by
    letI := TopCat.Presheaf.algebra_section_stalk (Spec (.of k)).presheaf
      (⟨f x, trivial⟩ : (⊤ : (Spec (.of k)).Opens))
    have := (isAffineOpen_top (Spec (.of k))).isLocalization_stalk ⟨f x, trivial⟩
    have h : Algebra.EssFiniteType Γ(Spec (.of k), ⊤) ((Spec (.of k)).presheaf.stalk (f x)) :=
      Algebra.EssFiniteType.of_isLocalization (R := Γ(Spec (.of k), ⊤)) (S := (Spec (.of k)).presheaf.stalk (f x))
      (M := ((isAffineOpen_top (Spec (.of k))).primeIdealOf ⟨f x, trivial⟩).asIdeal.primeCompl)
    exact h
  have h0 : (Scheme.ΓSpecIso (.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2
  have h3 := (h0.essFiniteType.comp h1).comp h2
  have : algebraMap k (X.presheaf.stalk x) = (f.stalkMap x).hom.comp
      (((Spec (.of k)).presheaf.germ ⊤ (f x) trivial).hom.comp
        (Scheme.ΓSpecIso (.of k)).inv.hom) := by
    ext c
    simp only [RingHom.comp_apply]
    erw [Scheme.Hom.germ_stalkMap_apply]
    rfl
  have h4 : (algebraMap k (X.presheaf.stalk x)).EssFiniteType := by
    rw [this]; exact h3
  exact h4

theorem finite_residueField_stalk (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (hx : IsClosed ({x} : Set X)) :
    letI := stalkAlgebra f x
    Module.Finite k (IsLocalRing.ResidueField (X.presheaf.stalk x)) := by
  letI := stalkAlgebra f x
  haveI := LocallyOfFiniteType.jacobsonSpace f
  haveI := isClosed_singleton_iff_isClosedImmersion.mp hx
  haveI : LocallyOfFiniteType (X.fromSpecResidueField x ≫ f) := inferInstance
  have hfin : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField] at hfin
  haveI : IsFinite (Spec.map (f.residueFieldMap x)) := IsFinite.of_comp (Spec.map (f.residueFieldMap x)) ((Spec (.of k)).fromSpecResidueField (f x))
  have hr : (f.residueFieldMap x).hom.Finite := (IsFinite.SpecMap_iff _).mp this
  have hsurj : Function.Surjective ((Spec (.of k)).Γevaluation (f x)).hom := by
    letI := TopCat.Presheaf.algebra_section_stalk (Spec (.of k)).presheaf
      (⟨f x, trivial⟩ : (⊤ : (Spec (.of k)).Opens))
    have hU := isAffineOpen_top (Spec (.of k))
    have := hU.isLocalization_stalk ⟨f x, trivial⟩
    have hfield : IsField Γ(Spec (.of k), ⊤) :=
      MulEquiv.isField (Field.toIsField k) (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
    have hb := IsField.localization_map_bijective (R := Γ(Spec (.of k), ⊤))
      (M := (hU.primeIdealOf ⟨f x, trivial⟩).asIdeal.primeCompl) (Rₘ := (Spec (.of k)).presheaf.stalk (f x))
      (fun h => h (zero_mem _)) hfield
    exact (IsLocalRing.residue_surjective).comp hb.2
  have hi : ((Spec (.of k)).Γevaluation (f x)).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom |>.Finite :=
    RingHom.Finite.of_surjective _ (hsurj.comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  have heq : algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x)) =
      (f.residueFieldMap x).hom.comp (((Spec (.of k)).Γevaluation (f x)).hom.comp
        (Scheme.ΓSpecIso (.of k)).inv.hom) := by
    ext c
    exact (Scheme.Γevaluation_naturality_apply f x _).symm
  have h := hr.comp hi
  rw [← heq] at h
  exact h

end KLOS.Rat

end
