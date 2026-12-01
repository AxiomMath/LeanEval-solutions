module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspActualCompactScattering
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspReducingChannels

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspActualNegativeChannel
open Classical Complex AllCuspLogPackets AllCuspPositiveL2Projection
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

include hχ in
/-- Literal original scattering unitarity, including the genuine threshold value. -/
lemma matrix_product (t : ℝ) :
    AllCuspBoundaryMatrix.matrix χ t*AllCuspBoundaryMatrix.matrix χ (-t)=1 :=
  (AllCuspActualCompactScattering.matrix_and_residual χ hχ).1 t

include hχ in
lemma matrix_reverse_product (t : ℝ) :
    AllCuspBoundaryMatrix.matrix χ (-t)*AllCuspBoundaryMatrix.matrix χ t=1 := by
  simpa only [neg_neg] using matrix_product χ hχ (-t)

lemma schwartz_residual (h : SingularCusp χ→SchwartzMap ℝ ℂ)
    (hh : ∀j,AllCuspNegativeSchwartz.Negative (h j)) :
    AllCuspNegativeProjection.residual χ hχ h=0 :=
  (AllCuspActualCompactScattering.matrix_and_residual χ hχ).2 h hh

/-- The original scattering operator preserves every genuine full half-line L2 norm. -/
lemma norm_operator (F : AllCuspPositiveL2Data.H χ) :
    ‖AllCuspScatteringContraction.operator χ hχ F‖=‖F‖ :=
  (AllCuspCompactWaveDefect.norm_preserving_iff_strict_compact χ hχ).mpr
    (AllCuspActualCompactScattering.wave_eq χ hχ) F

lemma negative_mem_range (F : AllCuspPositiveL2Data.H χ) :
    AllCuspNegativeChannel.isometry χ hχ F∈range χ hχ :=
  (AllCuspScatteringContraction.norm_preserved_iff χ hχ F).mp (norm_operator χ hχ F)

lemma projection_negative (F : AllCuspPositiveL2Data.H χ) :
    projection χ hχ (AllCuspNegativeChannel.isometry χ hχ F)=AllCuspNegativeChannel.isometry χ hχ F :=
  (projection_self_iff χ hχ _).mpr (negative_mem_range χ hχ F)

/-- Original incoming synthesis is exactly outgoing synthesis of its actual scattering coefficient. -/
lemma negative_eq_positive (F : AllCuspPositiveL2Data.H χ) :
    AllCuspNegativeChannel.isometry χ hχ F=
      AllCuspPositiveL2Isometry.isometry χ hχ (AllCuspScatteringContraction.operator χ hχ F) :=
  (projection_negative χ hχ F).symm

lemma residual_apply_zero (F : AllCuspPositiveL2Data.H χ) :
    AllCuspReducingChannels.residual χ hχ F=0 := by
  rw [AllCuspReducingChannels.residual_apply,projection_negative,sub_self]

/-- The actual bounded remaining negative-channel operator is identically zero. -/
lemma residual_zero : AllCuspReducingChannels.residual χ hχ=0 := by
  apply ContinuousLinearMap.ext
  intro F
  exact residual_apply_zero χ hχ F

lemma negative_range_le :
    (AllCuspNegativeChannel.isometry χ hχ).toLinearMap.range≤range χ hχ :=
  (AllCuspNegativeResidual.norm_preserving_iff_negative_range_le χ hχ).mp (norm_operator χ hχ)

lemma inner_operator (F G : AllCuspPositiveL2Data.H χ) :
    inner ℂ (AllCuspScatteringContraction.operator χ hχ F) (AllCuspScatteringContraction.operator χ hχ G)=
      inner ℂ F G :=
  AllCuspCompactAdjoint.operator_inner_of_norm_preserving χ hχ (norm_operator χ hχ) F G

end DirichletWeylBound.AllCuspActualNegativeChannel
