module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.TopTraceDiagonal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

set_option maxSynthPendingDepth 3

/-!
# Topological dimension of smooth curves

A scheme smooth of relative dimension one over a field has topological Krull dimension at most
one. Used to apply degree/Euler-characteristic results on curves in the Lang–Néron descent.

## Main results
* `KLOS.Neron.Spec.topologicalKrullDim_le_one_of_smooth` : if `Y → Spec k` is smooth of
  relative dimension one, then `topologicalKrullDim Y ≤ 1`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec

/-- A scheme smooth of relative dimension one over a field has topological dimension `≤ 1`. -/
theorem topologicalKrullDim_le_one_of_smooth {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q] : topologicalKrullDim Y ≤ 1 := by
  obtain ⟨y⟩ : Nonempty (Spec (.of k)) := inferInstance
  have h := Stacks.EtaleCohomology.TopTrace.topologicalKrullDim_fiber_le_one q y
  have : IsIso ((Spec (.of k)).fromSpecResidueField y) := isIso_fromSpecResidueField_of_field k y
  have : IsIso (q.fiberι y) := inferInstanceAs (IsIso (pullback.fst q _))
  rw [← (IsHomeomorph.topologicalKrullDim_eq _ (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
    (asIso (q.fiberι y)))).isHomeomorph)]
  exact h

end KLOS.Neron.Spec

end
