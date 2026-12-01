module
public import LeanEval.DirichletWeyl.WeylBoundDraft.IsometricChannelProjection

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.IsometricChannelIntertwining
open IsometricChannelProjection
variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (J : E→ₗᵢ[𝕜] H) (T : H→L[𝕜] H) (A : E→L[𝕜] E)
  (hT : T.IsSymmetric) (hJ : ∀ f,T (J f)=J (A f))

include hT hJ in
lemma symmetric : A.IsSymmetric := by
  intro f g
  calc
    inner 𝕜 (A f) g = inner 𝕜 (J (A f)) (J g) := (J.inner_map_map _ _).symm
    _ = inner 𝕜 (T (J f)) (J g) := by rw [hJ]
    _ = inner 𝕜 (J f) (T (J g)) := hT _ _
    _ = inner 𝕜 f (A g) := by rw [hJ,J.inner_map_map]

include hT hJ in
/-- The actual adjoint restriction intertwines a bounded symmetric operator. -/
lemma restriction_intertwining (F : H) : restriction J (T F)=A (restriction J F) := by
  apply ext_inner_right 𝕜
  intro g
  calc
    inner 𝕜 (restriction J (T F)) g = inner 𝕜 (T F) (J g) := inner_restriction J _ _
    _ = inner 𝕜 F (T (J g)) := hT F (J g)
    _ = inner 𝕜 F (J (A g)) := by rw [hJ]
    _ = inner 𝕜 (restriction J F) (A g) := (inner_restriction J _ _).symm
    _ = inner 𝕜 (A (restriction J F)) g := (symmetric J T A hT hJ _ _).symm

lemma projection_apply (F : H) : projection J F=J (restriction J F) := by
  apply ext_inner_left 𝕜
  intro G
  rw [inner_projection]
  exact inner_restriction J G (restriction J F)

include hT hJ in
/-- The orthogonal projection onto an isometric invariant channel commutes with the operator. -/
lemma projection_commute (F : H) : projection J (T F)=T (projection J F) := by
  rw [projection_apply,projection_apply]
  rw [restriction_intertwining J T A hT hJ,hJ]

end DirichletWeylBound.IsometricChannelIntertwining
