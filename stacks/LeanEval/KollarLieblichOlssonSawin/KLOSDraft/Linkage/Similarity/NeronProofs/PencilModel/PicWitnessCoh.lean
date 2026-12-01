module

public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
public import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension

set_option maxSynthPendingDepth 3

/-!
# Pencil model: closed points of smooth curves have coheight one

A closed point of a scheme smooth of relative dimension one over a field has coheight one in the
specialization order. Used for the Picard-witness cohomological computation in the pencil model.

## Main results
* `KLOS.Lsim.coheight_eq_one_of_smooth_closed` : closed points of smooth relative curves have coheight `1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Lsim

/-- A closed point of a scheme smooth of relative dimension one over a field has coheight one. -/
theorem coheight_eq_one_of_smooth_closed {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] (x : X)
    (hx : IsClosed ({x} : Set X)) : Order.coheight x = 1 := by
  have h1 := topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field 1 f x
  have : AlgebraicGeometry.Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : LocallyOfFiniteType f := inferInstance
  rw [topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f x hx,
    ringKrullDim_stalk_eq_coheight] at h1
  exact_mod_cast h1

end KLOS.Lsim

end
