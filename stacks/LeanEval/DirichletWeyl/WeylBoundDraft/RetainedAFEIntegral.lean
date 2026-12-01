module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RetainedAFEAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHCompact

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RetainedAFEIntegral
open Complex Real MeasureTheory Set Filter AFEParameterDecay

/-- Uniform AFE saving for the actual retained spatial oscillatory integral. -/
theorem exists_retained_bound (A : ℝ) (hA : 0<A) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v s X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ →
      ‖AdmissibleShortSpatialComplementIdentity.retained χ T Δ Y₁ Y₂ s X m v‖≤C*pair A T Y₁ Y₂ := by
  obtain ⟨C,hC,hb⟩ := RetainedAFEAmplitude.exists_spatial_bound A hA
  let V : ℝ := ∫u : CoupledPoissonWeight.Space,|DyadicRescale.profile u|
  have hV : 0≤V := integral_nonneg (fun _=>abs_nonneg _)
  have hi : Integrable (fun u : CoupledPoissonWeight.Space=>|DyadicRescale.profile u|) :=
    (DyadicRescale.contDiff_profile.continuous.integrable_of_hasCompactSupport DyadicRescale.compact_profile).abs
  refine ⟨C*(V+1),by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ v s X m hΔ hDT hY₁ hY₂
  have hT : 0<T := by nlinarith
  have hE := pair_pos A hT hY₁.le hY₂.le
  have hf (u : CoupledPoissonWeight.Space) :
      ‖Complex.exp ((I*((2*Real.pi/1:ℝ):ℂ))*(TriplePhaseGeometry.phase (s*(X*Real.cosh v)) m u:ℂ))*
        AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u‖≤|DyadicRescale.profile u| * (C*pair A T Y₁ Y₂) := by
    rw [norm_mul,Complex.norm_exp]
    simpa using hb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ u
  have hm := norm_integral_le_of_norm_le (hi.mul_const (C*pair A T Y₁ Y₂)) (Eventually.of_forall hf)
  rw [integral_mul_const] at hm
  rw [AdmissibleShortSpatialComplementIdentity.retained,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (AdmissibleShortSpatialComplementIdentity.norm_cutoff s X m v)).trans
  apply hm.trans
  change V*(C*pair A T Y₁ Y₂)≤_
  nlinarith

/-- The actual fixed compact physical-v retention preserves arbitrary AFE suppression. -/
theorem exists_bound (A : ℝ) (hA : 0<A) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ →
      ‖∫v,AdmissibleShortRetainedHCompact.cutoff v*
        AdmissibleShortSpatialComplementIdentity.retained χ T Δ Y₁ Y₂ s X m v‖≤C*pair A T Y₁ Y₂ := by
  obtain ⟨C,hC,hb⟩ := exists_retained_bound A hA
  let V : ℝ := volume.real (Icc (-(1/4:ℝ)) (1/4))
  have hV : 0≤V := ENNReal.toReal_nonneg
  refine ⟨C*(V+1),by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂
  have hT : 0<T := by nlinarith
  have hE := pair_pos A hT hY₁.le hY₂.le
  have hf (v : ℝ) : ‖AdmissibleShortRetainedHCompact.cutoff v*
      AdmissibleShortSpatialComplementIdentity.retained χ T Δ Y₁ Y₂ s X m v‖≤C*pair A T Y₁ Y₂ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ShortSmallCutoff.norm_le_one _)).trans
      (hb χ T Δ Y₁ Y₂ v s X m hΔ hDT hY₁ hY₂)
  have hz : ∀v∉Icc (-(1/4:ℝ)) (1/4),AdmissibleShortRetainedHCompact.cutoff v*
      AdmissibleShortSpatialComplementIdentity.retained χ T Δ Y₁ Y₂ s X m v=0 := by
    intro v hv
    have hh : AdmissibleShortRetainedHCompact.cutoff v=0 :=
      not_not.mp (fun hn=>hv (AdmissibleShortRetainedHCompact.support hn))
    rw [hh,zero_mul]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hm := norm_setIntegral_le_of_norm_le_const_ae' (isCompact_Icc.measure_lt_top (μ:=volume))
    (Eventually.of_forall (fun v (_ : v∈Icc (-(1/4:ℝ)) (1/4))=>hf v))
  apply hm.trans
  change (C*pair A T Y₁ Y₂)*V≤_
  nlinarith

end DirichletWeylBound.RetainedAFEIntegral
