module

public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.NormalBase
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

set_option maxSynthPendingDepth 3

/-!
# Stein factorisation: geometric connectedness of a smooth proper family from its generic fibre

A proper smooth morphism `f : X ⟶ S` onto a normal integral scheme whose generic fibre is
geometrically connected has geometrically connected fibres (Stacks 0AY8, applied to the smooth
case where `X` is reduced, the generic points of `X` lie over the generic point of `S` by flatness,
and `H⁰` of the generic fibre is the residue field by `isIso_globalSections_iff_geometricallyConnected`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Lsim

/-- **Zariski connectedness for smooth proper families.** -/
theorem geometricallyConnected_of_smooth_of_proper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    [Smooth f] [IsIntegral S] [IsNormal S]
    (h : GeometricallyConnected (f.fiberToSpecResidueField (genericPoint S))) :
    GeometricallyConnected f := by
  have hred : IsReduced X := isReduced_of_smooth f
  refine Stacks.SteinFactorization.geometricallyConnected_of_isNormal f ?_ ?_
  · intro x hx
    have h := AlgebraicGeometry.mem_genericPoints_of_generalizingMap
      (Flat.generalizingMap f) hx
    rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at h
  · have hsm : Smooth (f.fiberToSpecResidueField (genericPoint S)) :=
      inferInstanceAs (Smooth (pullback.snd f (S.fromSpecResidueField (genericPoint S))))
    have : GeometricallyReduced (f.fiberToSpecResidueField (genericPoint S)) :=
      geometricallyReduced_of_smooth _
    have : IsProper (f.fiberToSpecResidueField (genericPoint S)) :=
      inferInstanceAs (IsProper (pullback.snd f (S.fromSpecResidueField (genericPoint S))))
    exact (isIso_globalSections_iff_geometricallyConnected (S.residueField (genericPoint S))
      (f.fiberToSpecResidueField (genericPoint S))).2 h

end KLOS.Lsim

end
