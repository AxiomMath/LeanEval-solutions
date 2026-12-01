module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringMultiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspNegativeResidual
open Classical Complex AllCuspLogPackets AllCuspNegativeProjection AllCuspPositiveL2Projection
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

/-- The remaining original wave defect is itself orthogonal to the original cuspidal space. -/
lemma residual_mem_cusp_orthogonal (h : SingularCusp χ→SchwartzMap ℝ ℂ) :
    residual χ hχ h∈(CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ := by
  apply ((CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.mem_orthogonal _).mpr
  intro F hF
  rw [AllCuspNegativeProjection.residual,inner_sub_right,inner_schwartz_cusp χ hχ F hF h]
  have he := ((CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.mem_orthogonal _).mp
    (range_le_cusp_orthogonal χ hχ (projection_mem_range χ hχ (AllCuspSchwartzSynthesis.wave χ h))) F hF
  rw [he,sub_self]

/-- A precise uniqueness obligation: proving the genuine residual cuspidal would force its vanishing. -/
lemma residual_cuspidal_iff_zero (h : SingularCusp χ→SchwartzMap ℝ ℂ) :
    residual χ hχ h∈CuspidalZeroModeClosed.closedSubmodule χ ↔ residual χ hχ h=0 := by
  constructor
  · intro hc
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    exact ((CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.mem_orthogonal _).mp
      (residual_mem_cusp_orthogonal χ hχ h) _ hc
  · intro hz
    rw [hz]
    exact (CuspidalZeroModeClosed.closedSubmodule χ).zero_mem

/-- The additional range equality needed for norm preservation is explicit, with no completeness assumption. -/
lemma norm_preserving_iff_negative_range_le :
    (∀ F : AllCuspPositiveL2Data.H χ,‖AllCuspScatteringContraction.operator χ hχ F‖=‖F‖) ↔
      (AllCuspNegativeChannel.isometry χ hχ).toLinearMap.range≤range χ hχ := by
  constructor
  · rintro hn _ ⟨F,rfl⟩
    exact (AllCuspScatteringContraction.norm_preserved_iff χ hχ F).mp (hn F)
  · intro hr F
    exact (AllCuspScatteringContraction.norm_preserved_iff χ hχ F).mpr (hr ⟨F,rfl⟩)

end DirichletWeylBound.AllCuspNegativeResidual
