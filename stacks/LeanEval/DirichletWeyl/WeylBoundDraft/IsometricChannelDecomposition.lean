module
public import LeanEval.DirichletWeyl.WeylBoundDraft.IsometricChannelProjection

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.IsometricChannelDecomposition
open IsometricChannelProjection
variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (J : E →ₗᵢ[𝕜] H)

def residual (F : H) : H := F-projection J F

lemma restriction_residual (F : H) : restriction J (residual J F)=0 := by
  apply (restriction_eq_zero_iff J _).mpr
  intro g
  rw [residual,inner_sub_left]
  apply sub_eq_zero.mpr
  have h := inner_projection J F (J g)
  rw [projection_channel,restriction_channel] at h
  have hh := inner_projected J F (J g)
  rw [projection_channel,restriction_channel] at hh
  exact h.trans hh.symm

lemma residual_projected_inner (F G : H) :
    inner 𝕜 (residual J F) (projection J G)=0 := by
  rw [inner_projection,restriction_residual,inner_zero_left]

lemma projected_residual_inner (F G : H) :
    inner 𝕜 (projection J F) (residual J G)=0 := by
  rw [← inner_conj_symm, residual_projected_inner, map_zero]

lemma decompose (F : H) : projection J F+residual J F=F := by
  unfold residual
  abel

/-- Exact pairwise orthogonal decomposition in the original ambient Hilbert space. -/
theorem inner_identity (F G : H) :
    inner 𝕜 F G=inner 𝕜 (projection J F) (projection J G)+
      inner 𝕜 (residual J F) (residual J G) := by
  have hh := congrArg₂ (inner 𝕜) (decompose J F) (decompose J G)
  rw [inner_add_left,inner_add_right,inner_add_right,
    projected_residual_inner,residual_projected_inner,add_zero,zero_add] at hh
  exact hh.symm

/-- Exact Pythagoras for the isometric channel and its actual residual. -/
theorem norm_sq_identity (F : H) :
    ‖F‖^2=‖projection J F‖^2+‖residual J F‖^2 := by
  have hh := congrArg RCLike.re (inner_identity J F F)
  simpa only [map_add,←norm_sq_eq_re_inner (𝕜:=𝕜)] using hh

lemma norm_sq_projection_le (F : H) : ‖projection J F‖^2 ≤ ‖F‖^2 := by
  rw [norm_sq_identity J F]
  exact le_add_of_nonneg_right (sq_nonneg _)

end DirichletWeylBound.IsometricChannelDecomposition
