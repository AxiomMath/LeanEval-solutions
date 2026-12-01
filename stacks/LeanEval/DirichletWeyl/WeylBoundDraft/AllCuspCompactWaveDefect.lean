module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspStrictPositiveData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCompactWaveDefect
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspStrictPositiveData
open AllCuspPositiveL2Projection
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

def negativeSeeds (g : SingularCusp χ→StrictPositiveSmoothL2.space) : SingularCusp χ→SchwartzMap ℝ ℂ :=
  AllCuspNegativeChannel.reflectedSeeds χ (AllCuspPositiveSchwartzData.compactSeeds χ (positive χ g))

def negativeWave (g : SingularCusp χ→StrictPositiveSmoothL2.space) : CompactQuotientL2.DomainL2 q :=
  AllCuspSchwartzSynthesis.wave χ (negativeSeeds χ g)

lemma negative_isometry_data (g : SingularCusp χ→StrictPositiveSmoothL2.space) :
    AllCuspNegativeChannel.isometry χ hχ (data χ g)=
      (Real.sqrt (2*Real.pi):ℂ) • negativeWave χ g := by
  unfold data
  rw [←AllCuspPositiveSchwartzData.data_compactSeeds,AllCuspNegativeChannel.isometry_schwartz]
  rfl

/-- The actual positive projection of each original strict compact negative wave is exactly its
literal scattered positive wave. This does not assert equality before projection. -/
lemma projection_negativeWave (g : SingularCusp χ→StrictPositiveSmoothL2.space) :
    projection χ hχ (negativeWave χ g)=
      AllCuspCompactFrequency.wave χ (positive χ (scattered χ g)) := by
  have he : projection χ hχ ((Real.sqrt (2*Real.pi):ℂ) • negativeWave χ g)=
      (Real.sqrt (2*Real.pi):ℂ) • AllCuspCompactFrequency.wave χ (positive χ (scattered χ g)) := by
    rw [←negative_isometry_data χ hχ g,projection_apply]
    change AllCuspPositiveL2Isometry.isometry χ hχ (AllCuspScatteringContraction.operator χ hχ (data χ g))=_
    rw [operator_data,data,AllCuspPositiveL2Isometry.isometry_compact]
  rw [map_smul] at he
  have hc : (Real.sqrt (2*Real.pi):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have h := congrArg (fun F : CompactQuotientL2.DomainL2 q=>(Real.sqrt (2*Real.pi):ℂ)⁻¹ • F) he
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using h

/-- The original residual is exactly the unresolved difference between genuine compact negative
synthesis and its concrete scattered positive synthesis. -/
lemma residual_eq (g : SingularCusp χ→StrictPositiveSmoothL2.space) :
    AllCuspNegativeProjection.residual χ hχ (negativeSeeds χ g)=
      negativeWave χ g-AllCuspCompactFrequency.wave χ (positive χ (scattered χ g)) := by
  change negativeWave χ g-projection χ hχ (negativeWave χ g)=_
  rw [projection_negativeWave]

lemma norm_preserved_data_iff (g : SingularCusp χ→StrictPositiveSmoothL2.space) :
    ‖AllCuspScatteringContraction.operator χ hχ (data χ g)‖=‖data χ g‖ ↔
      negativeWave χ g=AllCuspCompactFrequency.wave χ (positive χ (scattered χ g)) := by
  rw [AllCuspScatteringContraction.norm_preserved_iff,←projection_self_iff,
    negative_isometry_data,map_smul,projection_negativeWave]
  have hc : (Real.sqrt (2*Real.pi):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  constructor
  · intro he
    have h := congrArg (fun F : CompactQuotientL2.DomainL2 q=>(Real.sqrt (2*Real.pi):ℂ)⁻¹ • F) he
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using h.symm
  · intro he
    rw [he]

/-- Exact reduction to the genuine strict compact wave equality, using proved density. The right
side remains the actual synthesis obligation and is not inferred from the column identity alone. -/
lemma norm_preserving_iff_strict_compact :
    (∀ F : AllCuspPositiveL2Data.H χ,‖AllCuspScatteringContraction.operator χ hχ F‖=‖F‖) ↔
      ∀ g : SingularCusp χ→StrictPositiveSmoothL2.space,
        negativeWave χ g=AllCuspCompactFrequency.wave χ (positive χ (scattered χ g)) := by
  constructor
  · intro h g
    exact (norm_preserved_data_iff χ hχ g).mp (h (data χ g))
  · intro h F
    refine (denseRange_data χ).induction_on
      (p:=fun F=>‖AllCuspScatteringContraction.operator χ hχ F‖=‖F‖) F
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro g
    exact (norm_preserved_data_iff χ hχ g).mpr (h g)

end DirichletWeylBound.AllCuspCompactWaveDefect
