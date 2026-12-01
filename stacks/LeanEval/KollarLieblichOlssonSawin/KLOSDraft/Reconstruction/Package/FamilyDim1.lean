module

public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.DimensionEquality
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.StalkwiseRegular
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.BaseChangeComponentDimension

set_option maxSynthPendingDepth 3

/-!
# Dimension is invariant under extension of the base field
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

/-- (B1) The dimension of a geometrically integral finite type `κ`-scheme is unchanged by a field extension. -/
theorem topologicalKrullDim_eq_of_isPullback {X : Scheme.{u}} {κ : Type u} [Field κ]
    {g : X ⟶ Spec (.of κ)} [IsIntegral X] [LocallyOfFiniteType g]
    (hr : GeometricallyReduced g) (hi : GeometricallyIrreducible g)
    {K : Type u} [Field K] (j : Spec (.of K) ⟶ Spec (.of κ))
    {W : Scheme.{u}} (w : W ⟶ X) (r : W ⟶ Spec (.of K)) (hw : IsPullback w r g j) :
    topologicalKrullDim W = topologicalKrullDim X := by
  haveI := hr
  haveI := hi
  let B : Stacks.Chow.FlatBaseChangeSituation.{u} :=
    { base := Stacks.Chow.fieldChowSituation κ
      baseChange := Stacks.Chow.fieldChowSituation K
      g := j
      flat := by
        rw [← Spec.map_preimage j]
        exact Flat.SpecMap_iff.mpr
          (RingHom.Flat.of_isField (Field.toIsField κ) (Spec.preimage j).hom)
      c := 0
      dimensionFunction_eq_add := fun _ _ ↦ by
        simp [Stacks.Chow.fieldDimensionFunction, AlgebraicGeometry.fieldBaseDimensionFunction] }
  set Cκ := Stacks.Chow.fieldChowSituation κ
  set CK := Stacks.Chow.fieldChowSituation K
  -- `dim X` is a natural number `n`, and so is the delta-dimension of `X`.
  have hXdim : topologicalKrullDim X =
      ((Stacks.Chow.relativeDimension Cκ.dimensionFunction g (genericPoint X)).toNat : ℕ) := by
    simpa using Stacks.Chow.topologicalKrullDim_eq_relativeDimension_toNat Cκ (fun _ _ => rfl) g
      (𝟙 X) (genericPoint X) (genericPoint_spec X)
  set n := (Stacks.Chow.relativeDimension Cκ.dimensionFunction g (genericPoint X)).toNat
  have hk : Stacks.Chow.schemeDeltaDimension B.base g = (((n : ℤ)) : EInt) :=
    Stacks.Chow.schemeDeltaDimension_fieldChowSituation_eq_of_topologicalKrullDim_eq g hXdim
  -- the chosen pullback is integral
  set P := pullback g j
  haveI : IsReduced P := hr.geometrically_isReduced j (pullback.fst g j) (pullback.snd g j)
    (IsPullback.of_hasPullback g j)
  haveI : IrreducibleSpace P :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (pullback.snd g j)
  haveI : IsIntegral P := isIntegral_of_irreducibleSpace_of_isReduced P
  have hZ : (Set.univ : Set P) ∈ irreducibleComponents P := by
    rw [irreducibleComponents_eq_singleton]
    rfl
  have hδ := Stacks.Chow.deltaDimension_component_baseChange B g n hk ⟨Set.univ, hZ⟩
  rw [Stacks.Chow.deltaDimension_eq_of_isGenericPoint _ _ _ (genericPoint P)
    (genericPoint_spec P)] at hδ
  have hPdim : topologicalKrullDim P =
      ((Stacks.Chow.relativeDimension CK.dimensionFunction (pullback.snd g j)
        (genericPoint P)).toNat : ℕ) := by
    simpa using Stacks.Chow.topologicalKrullDim_eq_relativeDimension_toNat CK (fun _ _ => rfl)
      (pullback.snd g j) (𝟙 P) (genericPoint P) (genericPoint_spec P)
  have hWP : topologicalKrullDim W = topologicalKrullDim P :=
    IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso hw.isoPullback).isHomeomorph
  rw [hWP, hPdim, hXdim]
  change (((Stacks.Chow.relativeDimension B.baseChange.dimensionFunction (pullback.snd g j)
    (genericPoint P)).toNat : ℕ) : WithBot ℕ∞) = _
  rw [hδ]
  change ((((n : ℤ) + 0).toNat : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞)
  simp

end KLOS.Family

end
