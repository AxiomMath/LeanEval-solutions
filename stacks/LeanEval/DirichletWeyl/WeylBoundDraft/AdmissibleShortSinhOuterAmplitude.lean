module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhOuterAmplitude
open AdmissibleShortPacketEnvelope

lemma norm_center (b v : ℝ) : ‖ShortPacketIdentity.centerPhase (-1) b v‖=1 := by
  simp [ShortPacketIdentity.centerPhase,Complex.norm_exp]

/-- Both genuine corrected packets give arbitrary Delta-scaled decay of the original amplitude. -/
theorem exists_amplitude_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ v : ℝ),
      1≤Δ → Δ^2≤T → 0<y₁ → 0<y₂ →
      ‖AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v‖≤C/(1+Δ*|v|)^N := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortPacketDecay.exists_scaled_decay N 0 0 0
  refine ⟨2*C,by positivity,?_⟩
  intro q χ T Δ y₁ y₂ v hΔ hDT hy₁ hy₂
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  have hb' (b : ℝ)(hbt : |b|=T) : ‖jet χ 0 0 0 (-1) T Δ b y₁ y₂ v‖≤C/(1+Δ*|v|)^N := by
    simpa only [normalizedJet,pow_zero,one_mul,mul_one] using
      hb χ (-1) T Δ b y₁ y₂ v (by norm_num) hΔ hDT hbt hy₁ hy₂
  rw [AdmissibleShortPacketIdentity.amplitude_two_packets χ hΔ (by nlinarith only [hΔ,hDT]) hy₁ hy₂]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_center,one_mul]
  exact (add_le_add (hb' T (abs_of_pos hT)) (hb' (-T) (by rw [abs_neg,abs_of_pos hT]))).trans_eq (by ring)

/-- Absolute spatial integration preserves the true packet decay for every original frequency. -/
theorem exists_original_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ σ X : ℝ)(m : Fin 3→ℝ)(v : ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ →
      ‖AdmissibleShortSinhPartition.original χ T Δ Y₁ Y₂ σ X m v‖≤C/(1+Δ*|v|)^N := by
  obtain ⟨C,hC,hb⟩ := exists_amplitude_bound N
  let I₀ := ∫u : CoupledPoissonWeight.Space,|DyadicRescale.profile u|
  have hI : 0≤I₀ := integral_nonneg (fun _=>abs_nonneg _)
  have hi : Integrable (fun u : CoupledPoissonWeight.Space=>|DyadicRescale.profile u|) :=
    (DyadicRescale.contDiff_profile.continuous.integrable_of_hasCompactSupport DyadicRescale.compact_profile).abs
  refine ⟨C*(I₀+1),by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ σ X m v hΔ hDT hY₁ hY₂
  have hpoint (u : CoupledPoissonWeight.Space) :
      ‖AdmissibleShortMinusSpatialOscillatory.wave χ T Δ Y₁ Y₂ σ X m v u‖≤
        |DyadicRescale.profile u| *(C/(1+Δ*|v|)^N) := by
    rw [AdmissibleShortMinusSpatialOscillatory.norm_wave,AdmissibleShortSpatialAmplitude.amplitude,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb χ T Δ _ _ v hΔ hDT
      (mul_pos hY₁ (AdmissibleShortSpatialAmplitude.coordinate_pos 0 u))
      (mul_pos hY₂ (mul_pos (AdmissibleShortSpatialAmplitude.coordinate_pos 1 u)
        (AdmissibleShortSpatialAmplitude.coordinate_pos 2 u)))) (abs_nonneg _)
  rw [AdmissibleShortSinhPartition.original,←AdmissibleShortMinusSpatialOscillatory.wave_eq]
  calc
    _ ≤ ∫u : CoupledPoissonWeight.Space,|DyadicRescale.profile u| *(C/(1+Δ*|v|)^N) :=
      norm_integral_le_of_norm_le (hi.mul_const _) (Filter.Eventually.of_forall hpoint)
    _ = I₀*C/(1+Δ*|v|)^N := by rw [integral_mul_const];dsimp [I₀];ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith only [hC]

/-- The unchanged original theta and nearzero cutoffs do not weaken absolute packet decay. -/
theorem exists_retained_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ σ X R : ℝ)(m : Fin 3→ℝ)(v : ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ →
      ‖AdmissibleShortSinhPartition.retained χ T Δ Y₁ Y₂ σ X R m v‖≤C/(1+Δ*|v|)^N := by
  obtain ⟨C,hC,hb⟩ := exists_original_bound N
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ σ X R m v hΔ hDT hY₁ hY₂
  rw [AdmissibleShortSinhPartition.retained,norm_mul,norm_mul]
  have hcut : ‖1-AdmissibleShortSinhPartition.nearCutoff X R v‖≤1 := ShortSmallCutoff.norm_complement_le_one _
  calc
    _ ≤ (1*1)*‖AdmissibleShortSinhPartition.original χ T Δ Y₁ Y₂ σ X m v‖ := by
      gcongr
      exact AdmissibleShortSinhPartition.norm_theta σ X m v
    _ ≤ _ := by simpa only [one_mul] using hb χ T Δ Y₁ Y₂ σ X m v hΔ hDT hY₁ hY₂

end DirichletWeylBound.AdmissibleShortSinhOuterAmplitude
