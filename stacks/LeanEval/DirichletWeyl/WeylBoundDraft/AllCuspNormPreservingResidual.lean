module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPointwiseUnitarity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactWaveDefect

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspNormPreservingResidual
open Classical Complex AllCuspLogPackets AllCuspPositiveL2Projection
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

/-- Exact zero-residual consequence of norm preservation for the actual original operator,
covering every genuine negative Schwartz family. The premise is explicit. -/
lemma residual_eq_zero_of_norm_preserving
    (hn : ∀ F : AllCuspPositiveL2Data.H χ,‖AllCuspScatteringContraction.operator χ hχ F‖=‖F‖)
    (h : SingularCusp χ→SchwartzMap ℝ ℂ) (hh : ∀ j,AllCuspNegativeSchwartz.Negative (h j)) :
    AllCuspNegativeProjection.residual χ hχ h=0 := by
  have hm := (AllCuspScatteringContraction.norm_preserved_iff χ hχ
    (AllCuspPositiveSchwartzData.data χ (AllCuspNegativeChannel.positiveSeed χ h hh))).mp (hn _)
  rw [AllCuspNegativeChannel.isometry_original_negative] at hm
  have hc : (Real.sqrt (2*Real.pi):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hw : AllCuspSchwartzSynthesis.wave χ h∈range χ hχ := by
    have hs := (range χ hχ).smul_mem (Real.sqrt (2*Real.pi):ℂ)⁻¹ hm
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using hs
  rw [AllCuspNegativeProjection.residual,(projection_self_iff χ hχ _).mpr hw,sub_self]

/-- The remaining actual compact-wave equality suffices for BOTH literal all-frequency matrix
unitarity and zero original full-cusp negative-wave residual. This theorem keeps that genuine
synthesis obligation visible and does not infer it from the already-proved column equation. -/
lemma matrix_and_residual_of_strict_compact_wave_eq
    (hw : ∀ g : SingularCusp χ→StrictPositiveSmoothL2.space,
      AllCuspCompactWaveDefect.negativeWave χ g=
        AllCuspCompactFrequency.wave χ (AllCuspStrictPositiveData.positive χ (AllCuspStrictPositiveData.scattered χ g))) :
    (∀ t : ℝ,AllCuspBoundaryMatrix.matrix χ t*AllCuspBoundaryMatrix.matrix χ (-t)=1) ∧
    (∀ (h : SingularCusp χ→SchwartzMap ℝ ℂ) (_hh : ∀ j,AllCuspNegativeSchwartz.Negative (h j)),
      AllCuspNegativeProjection.residual χ hχ h=0) := by
  have hn := (AllCuspCompactWaveDefect.norm_preserving_iff_strict_compact χ hχ).mpr hw
  exact ⟨AllCuspPointwiseUnitarity.product_of_norm_preserving χ hχ hn,
    residual_eq_zero_of_norm_preserving χ hχ hn⟩

end DirichletWeylBound.AllCuspNormPreservingResidual
