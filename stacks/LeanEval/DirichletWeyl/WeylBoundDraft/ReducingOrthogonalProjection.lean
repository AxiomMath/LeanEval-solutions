module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ReducingOrthogonalProjection
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] (S : ClosedSubmodule 𝕜 E) (T : E →L[𝕜] E)
  (hT : T.IsSymmetric) (hS : ∀ x ∈ S, T x ∈ S)

include hT hS in
lemma preserves_orthogonal {x : E} (hx : x ∈ S.toSubmoduleᗮ) : T x ∈ S.toSubmoduleᗮ := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  exact (hT y x).symm.trans (hx (T y) (hS y hy))

include hT hS in
/-- An invariant closed subspace reduces a bounded symmetric operator. -/
theorem commute (x : E) : S.toSubmodule.starProjection (T x) =
    T (S.toSubmodule.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (hS _ (S.toSubmodule.orthogonalProjectionOnto x).property)
  rw [← map_sub]
  exact preserves_orthogonal S T hT hS (S.toSubmodule.sub_starProjection_mem_orthogonal x)

end DirichletWeylBound.ReducingOrthogonalProjection
