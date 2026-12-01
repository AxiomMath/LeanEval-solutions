module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2d.Reduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2d.Irreducible

set_option maxSynthPendingDepth 3

/-!
# Spreading out geometric integrality, scheme version (E2d)

EGA IV₃ 9.7.7: for `f : X → Spec R₁` of finite presentation with `R₁` a Noetherian domain, the set
of points of `Spec R₁` over which the fibre is geometrically integral is constructible
(geometrically irreducible: 9.7.7 (i); geometrically reduced: 9.7.7 (iii), cf. Stacks 0579 and
`isLocallyConstructible_geometricallyReduced_fiber_of_isAffine` in StacksDraft; combined with
Stacks 0575/0578 for the integral locus).  If it contains the generic point it contains a
nonempty open, hence some `D(a)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2d

open KLOS.MordellWeil.Weak.Spreading

/-- **(E2d-stage, EGA IV₃ 9.7.7)** If the generic fibre of `f : X → Spec R₁` (`f` of finite
presentation, `R₁` a Noetherian domain with fraction field `K'`) is geometrically integral, then
`f` is geometrically integral over `D(a)` for some `a ≠ 0`: after base change to any `R₁`-algebra
`T` in which `a` is invertible, the morphism is geometrically integral. -/
theorem exists_geometricallyIntegral_of_generic (R₁ : Type u) [CommRing R₁] [IsDomain R₁]
    [IsNoetherianRing R₁] (K' : Type u) [Field K'] [Algebra R₁ K'] [IsFractionRing R₁ K']
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R₁)) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f]
    (hgen : GeometricallyIntegral (pullback.snd f (specAlg R₁ K'))) :
    ∃ a : R₁, a ≠ 0 ∧ ∀ (T : Type u) [CommRing T] [Algebra R₁ T],
      IsUnit (algebraMap R₁ T a) → GeometricallyIntegral (pullback.snd f (specAlg R₁ T)) := by
  haveI : GeometricallyReduced (pullback.snd f (specAlg R₁ K')) := inferInstance
  haveI : GeometricallyIrreducible (pullback.snd f (specAlg R₁ K')) := inferInstance
  obtain ⟨a₁, ha₁, H₁⟩ := exists_geometricallyReduced_of_generic R₁ K' f inferInstance
  obtain ⟨a₂, ha₂, H₂⟩ := exists_geometricallyIrreducible_of_generic R₁ K' f inferInstance
  refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, fun T _ _ hT => ?_⟩
  rw [map_mul] at hT
  haveI := H₁ T (isUnit_of_mul_isUnit_left hT)
  haveI := H₂ T (isUnit_of_mul_isUnit_right hT)
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end KLOS.MordellWeil.Weak.Spreading.E2d

end
