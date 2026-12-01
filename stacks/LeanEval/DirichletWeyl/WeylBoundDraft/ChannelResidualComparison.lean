module
public import LeanEval.DirichletWeyl.WeylBoundDraft.IsometricChannelDecomposition

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ChannelResidualComparison
open IsometricChannelProjection IsometricChannelDecomposition
variable {E K H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact comparison of two actual isometric channels; no range inclusion is required. -/
theorem residual_inner (J : E →ₗᵢ[ℂ] H) (L : K →ₗᵢ[ℂ] H) (F G : H) :
    inner ℂ (residual J F) (residual J G) =
      inner ℂ (restriction L F) (restriction L G) -
      inner ℂ (restriction J F) (restriction J G) +
      inner ℂ (residual L F) (residual L G) := by
  have hJ := IsometricChannelDecomposition.inner_identity J F G
  have hL := IsometricChannelDecomposition.inner_identity L F G
  rw [inner_projected] at hJ hL
  exact eq_sub_of_add_eq' (hJ.symm.trans hL) |>.trans (by abel)

omit [CompleteSpace H] in
/-- A positive weighted bilinear pairing is a difference of two genuine energies. -/
theorem weighted_polarization (c : ℝ) (F G : H) :
    ((c : ℂ) * inner ℂ F G).re = c / 4 * (‖F + G‖ ^ 2 - ‖F - G‖ ^ 2) := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [norm_add_sq (𝕜:=ℂ), norm_sub_sq (𝕜:=ℂ)]
  simp only [RCLike.re_to_complex]
  ring

omit [CompleteSpace H] in
/-- The true negative energy controls the negative part without an unjustified sign assertion. -/
theorem negative_energy_bound (c : ℝ) (hc : 0 ≤ c) (F G : H) :
    -(c / 4 * ‖F - G‖ ^ 2) ≤ ((c : ℂ) * inner ℂ F G).re := by
  rw [weighted_polarization]
  nlinarith [mul_nonneg (div_nonneg hc (by norm_num : (0:ℝ)≤4)) (sq_nonneg ‖F+G‖)]

end DirichletWeylBound.ChannelResidualComparison
