module
public import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.IsometricChannelProjection
variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (J : E →ₗᵢ[𝕜] H)

/-- The bounded restriction adjoint of a genuine isometric channel. -/
def restriction : H →L[𝕜] E := J.toContinuousLinearMap.adjoint

/-- The channel projection in the original ambient Hilbert space. -/
def projection : H →L[𝕜] H := J.toContinuousLinearMap.comp (restriction J)

lemma restriction_channel (f : E) : restriction J (J f) = f :=
  DFunLike.congr_fun J.adjoint_comp_self f

lemma projection_channel (f : E) : projection J (J f) = J f := by
  change J (restriction J (J f)) = _
  rw [restriction_channel]

lemma idempotent (F : H) : projection J (projection J F) = projection J F :=
  projection_channel J (restriction J F)

lemma selfadjoint : (projection J).adjoint = projection J := by
  simp only [projection, restriction, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

lemma range_eq : (projection J).range = J.toLinearMap.range := by
  ext F
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨restriction J G, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨J f, projection_channel J f⟩

lemma inner_restriction (F : H) (g : E) :
    inner 𝕜 (restriction J F) g = inner 𝕜 F (J g) :=
  J.toContinuousLinearMap.adjoint_inner_left g F

lemma inner_projection (F G : H) :
    inner 𝕜 F (projection J G) = inner 𝕜 (restriction J F) (restriction J G) :=
  (inner_restriction J F (restriction J G)).symm

lemma inner_projected (F G : H) :
    inner 𝕜 (projection J F) (projection J G) =
      inner 𝕜 (restriction J F) (restriction J G) :=
  J.inner_map_map _ _

lemma norm_projection (F : H) : ‖projection J F‖ = ‖restriction J F‖ := J.norm_map _

lemma restriction_eq_zero_iff (F : H) : restriction J F = 0 ↔
    ∀ g : E, inner 𝕜 F (J g) = 0 := by
  constructor
  · intro h g
    rw [← inner_restriction, h, inner_zero_left]
  · intro h
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    rw [inner_restriction, h]

lemma re_inner_projection_nonneg (F : H) : 0 ≤ RCLike.re (inner 𝕜 F (projection J F)) := by
  rw [inner_projection]
  exact inner_self_nonneg

end DirichletWeylBound.IsometricChannelProjection
