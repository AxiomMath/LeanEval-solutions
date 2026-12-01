module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.GenericallyFiniteDominant
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.AtPointCriteria
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.OpenLocus
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UnramifiedLocusBaseChange

set_option maxSynthPendingDepth 3

/-!
# Birational fibres: generic unramifiedness in characteristic zero
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2.BirFib

/-- Naturality of residue maps against stalk maps transported along an equality of points. -/
theorem residue_stalkMap_transport' {X S : Scheme.{u}} (f : X ⟶ S) (x : X) {y : S}
    (h : f.base x = y) (a : S.presheaf.stalk y) :
    X.residue x ((h ▸ f.stalkMap x).hom a) =
      f.residueFieldMap x ((S.residueFieldCongr h).inv (S.residue y a)) := by
  cases h
  have hnat := ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap f x) a
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
  simp [← hnat]

/-- The maximal ideal of the stalk at the generic point of an integral scheme is zero. -/
theorem maximalIdeal_stalk_eq_bot {X : Scheme.{u}} [IsIntegral X] (y : X)
    (hy : y = genericPoint X) :
    IsLocalRing.maximalIdeal (X.presheaf.stalk y) = ⊥ := by
  subst hy
  exact IsLocalRing.maximalIdeal_eq_bot (R := X.functionField)

/-- The function field is the residue field of the generic point. -/
def ffEquivRes (X : Scheme.{u}) [IsIntegral X] :
    X.functionField ≃+* X.residueField (genericPoint X) :=
  RingEquiv.ofBijective (X.residue (genericPoint X)).hom
    ⟨(X.residue (genericPoint X)).hom.injective, X.residue_surjective (genericPoint X)⟩

/-- A dominant morphism of integral schemes, locally of finite type, whose function field
extension is finite and separable, is unramified at the generic point of the source. -/
theorem unramifiedAt_genericPoint {V X : Scheme.{u}} [IsIntegral V] [IsIntegral X]
    (χ : V ⟶ X) [LocallyOfFiniteType χ] [IsDominant χ]
    (hfin : letI : Algebra X.functionField V.functionField :=
        (dominantFunctionFieldMap χ).toAlgebra
      Module.Finite X.functionField V.functionField)
    (hsep : letI : Algebra X.functionField V.functionField :=
        (dominantFunctionFieldMap χ).toAlgebra
      Algebra.IsSeparable X.functionField V.functionField) :
    UnramifiedAt χ (genericPoint V) := by
  have hgen : χ.base (genericPoint V) = genericPoint X :=
    ((tfae_isDominant_of_isIntegral χ).out 1 2).mp (inferInstance : IsDominant χ)
  refine ((unramifiedAt_tfae χ (genericPoint V)).out 1 7).mpr ?_
  refine ⟨?_, ?_⟩
  · rw [maximalIdeal_stalk_eq_bot _ hgen, maximalIdeal_stalk_eq_bot (genericPoint V) rfl,
      Ideal.map_bot]
  · letI : Algebra X.functionField V.functionField := (dominantFunctionFieldMap χ).toAlgebra
    letI : Algebra (X.residueField (χ.base (genericPoint V))) (V.residueField (genericPoint V)) :=
      (χ.residueFieldMap (genericPoint V)).hom.toAlgebra
    let i : X.functionField ≃+* X.residueField (χ.base (genericPoint V)) :=
      (ffEquivRes X).trans (X.residueFieldCongr hgen).commRingCatIsoToRingEquiv.symm
    have hcomp : (algebraMap (X.residueField (χ.base (genericPoint V)))
        (V.residueField (genericPoint V))).comp (i : X.functionField →+* _) =
        ((ffEquivRes V : V.functionField →+* _)).comp
          (algebraMap X.functionField V.functionField) := by
      ext a
      exact (residue_stalkMap_transport' χ (genericPoint V) hgen a).symm
    haveI := hfin
    haveI := hsep
    exact ⟨Module.Finite.of_equiv_equiv i (ffEquivRes V) hcomp,
      Algebra.IsSeparable.of_equiv_equiv i (ffEquivRes V) hcomp⟩

/-- The function field of an integral scheme over a field `k` of characteristic zero has
characteristic zero. -/
theorem charZero_functionField {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    [IsIntegral X] (gX : X ⟶ Spec (.of k)) : CharZero X.functionField := by
  let φ : k →+* X.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ gX.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom
  exact (RingHom.charZero_iff φ.injective).mp ‹_›

/-- A dominant morphism of integral schemes over a field of characteristic zero, locally of
finite type, with only the generic point over the generic point, is unramified at the generic
point. -/
theorem unramifiedAt_genericPoint_of_charZero {k : Type u} [Field k] [CharZero k]
    {V X : Scheme.{u}} [IsIntegral V] [IsIntegral X] (gX : X ⟶ Spec (.of k))
    (χ : V ⟶ X) [LocallyOfFiniteType χ] [IsDominant χ]
    (hgen : ∀ x : V, χ x = genericPoint X → x = genericPoint V) :
    UnramifiedAt χ (genericPoint V) := by
  letI : Algebra X.functionField V.functionField := (dominantFunctionFieldMap χ).toAlgebra
  have hfin : Module.Finite X.functionField V.functionField :=
    ((tfae_trdeg_functionField_eq_zero χ).out 1 2).mp
      (trdeg_functionField_eq_zero_of_eq_genericPoint χ hgen)
  haveI := hfin
  haveI : CharZero X.functionField := charZero_functionField gX
  haveI : Algebra.IsAlgebraic X.functionField V.functionField := Algebra.IsAlgebraic.of_finite _ _
  exact unramifiedAt_genericPoint χ hfin (Algebra.IsAlgebraic.isSeparable_of_perfectField)

theorem exists_open_unramified' {k : Type u} [Field k] [CharZero k] {V X : Scheme.{u}}
    (gV : V ⟶ Spec (.of k))
    (gX : X ⟶ Spec (.of k)) [IsIntegral V] [IsIntegral X] [LocallyOfFiniteType gV]
    [LocallyOfFiniteType gX] (χ : V ⟶ X) (hχ : χ ≫ gX = gV) [LocallyOfFiniteType χ]
    [IsDominant χ]
    (hgen : ∀ x : V, χ x = genericPoint X → x = genericPoint V) :
    ∃ W : V.Opens, genericPoint V ∈ W ∧ Unramified (W.ι ≫ χ) := by
  refine ⟨⟨{x | UnramifiedAt χ x}, isOpen_setOf_unramifiedAt χ⟩,
    unramifiedAt_genericPoint_of_charZero gX χ hgen, ⟨fun w => ?_⟩⟩
  rw [unramifiedAt_iff_formallyUnramified_stalkMap, Scheme.Hom.stalkMap_comp]
  exact RingHom.FormallyUnramified.comp
    ((unramifiedAt_iff_formallyUnramified_stalkMap χ _).mp w.2)
    (RingHom.FormallyUnramified.of_surjective
      (ConcreteCategory.bijective_of_isIso (Scheme.Hom.stalkMap _ w)).2)

end KLOS.Chow.N2.BirFib

end
