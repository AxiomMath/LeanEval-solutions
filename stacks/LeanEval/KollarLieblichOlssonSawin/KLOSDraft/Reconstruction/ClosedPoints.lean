module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.PicardGroup

set_option maxSynthPendingDepth 3

/-!
# Homeomorphisms of Jacobson spaces agreeing on closed points agree (KLOS N4.2.8)

The closed points of a Jacobson space are dense in every closed subset, and `Y` is T0, so two
homeomorphisms `X ≃ₜ Y` agreeing on closed points are equal. A scheme locally of finite type over a
field is Jacobson (Mathlib: `JacobsonSpace` instances for schemes).
-/

@[expose] public noncomputable section

namespace KLOS

theorem homeomorph_eq_of_closedPoints {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [JacobsonSpace X] [T0Space Y] (Φ ψ : X ≃ₜ Y)
    (h : ∀ z : X, IsClosed ({z} : Set X) → Φ z = ψ z) : Φ = ψ := by
  ext x
  have hZ : IsClosed (closure {x}) := isClosed_closure
  have hdense := JacobsonSpace.closure_inter_closedPoints hZ
  have himg : Φ '' (closure {x} ∩ closedPoints X) = ψ '' (closure {x} ∩ closedPoints X) := by
    refine Set.image_congr fun z hz => h z ?_
    exact mem_closedPoints_iff.mp hz.2
  have key : closure {Φ x} = closure {ψ x} := by
    have h1 : Φ '' closure {x} = closure {Φ x} := by
      rw [Φ.image_closure, Set.image_singleton]
    have h2 : ψ '' closure {x} = closure {ψ x} := by
      rw [ψ.image_closure, Set.image_singleton]
    rw [← h1, ← h2]
    calc Φ '' closure {x} = Φ '' closure (closure {x} ∩ closedPoints X) := by rw [hdense]
      _ = ψ '' closure (closure {x} ∩ closedPoints X) := by
        rw [Φ.image_closure, ψ.image_closure, himg]
      _ = ψ '' closure {x} := by rw [hdense]
  exact (inseparable_iff_closure_eq.mpr key).eq

/-- A scheme locally of finite type over a field is Jacobson (Mathlib: `LocallyOfFiniteType`
preserves the Jacobson property; a field's spectrum is a point, hence T1). -/
theorem jacobsonSpace_of_locallyOfFiniteType_field {X : AlgebraicGeometry.Scheme}
    {K : Type*} [Field K] (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of K))
    [AlgebraicGeometry.LocallyOfFiniteType f] : JacobsonSpace X :=
  AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace f

end KLOS

end
