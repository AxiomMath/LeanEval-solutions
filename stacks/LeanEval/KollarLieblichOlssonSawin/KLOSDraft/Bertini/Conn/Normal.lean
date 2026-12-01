module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.Normal
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcDescentProperties.PullbackNormal
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

set_option maxSynthPendingDepth 3

/-!
# Normal varieties over a field of characteristic `0` stay normal after base change
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Bertini.Conn

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}

/-- In characteristic `0` a normal scheme over `k` is geometrically normal. -/
theorem isGeometricallyNormal_of_isNormal (f : X ⟶ Spec (.of k)) [IsNormal X] :
    IsGeometricallyNormal f := by
  intro x
  refine ((geometricallyNormalAt_tfae k X f x).out 1 2).mpr ?_
  intro K _ _ _ _ x' hx'
  have : Algebra.IsSeparable k K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hsurj : Function.Surjective (algebraMap k K) :=
    IsPurelyInseparable.surjective_algebraMap_of_isSeparable k K
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    let e : CommRingCat.of k ≅ CommRingCat.of K :=
      (RingEquiv.ofBijective (algebraMap k K) ⟨(algebraMap k K).injective, hsurj⟩).toCommRingCatIso
    have : CommRingCat.ofHom (algebraMap k K) = e.hom := rfl
    rw [this]
    infer_instance
  subst hx'
  have : IsIso ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap x') :=
    inferInstance
  have h1 : IsDomain (X.presheaf.stalk ((pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) x')) := IsNormal.stalk_isDomain _
  have h2 := IsNormal.stalk_normal (X := X) ((pullback.fst f
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) x')
  exact IsNormalRing.congr (asIso ((pullback.fst f
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))).stalkMap x')).commRingCatIsoToRingEquiv
    (IsNormalRing.of_isIntegrallyClosed _)

/-- Base change of a normal scheme along an extension of the base field in char `0`. -/
theorem isNormal_pullback (f : X ⟶ Spec (.of k)) [IsNormal X] (K : Type u) [Field K] [Algebra k K] :
    IsNormal (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) := by
  haveI : IsNormal (Spec (.of K)) := isNormal_spec_of_isIntegrallyClosed K
  exact isNormal_pullback_of_isGeometricallyNormal f _ (isGeometricallyNormal_of_isNormal f)

end KLOS.Bertini.Conn

end
