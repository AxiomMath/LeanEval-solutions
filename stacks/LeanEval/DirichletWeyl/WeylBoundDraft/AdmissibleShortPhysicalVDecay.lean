module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialComplementIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortPhysicalVDecay
open Complex Real Set MeasureTheory Filter ProductMellin

lemma norm_center (s b v : ℝ) : ‖ShortPacketIdentity.centerPhase s b v‖=1 := by
  simp [ShortPacketIdentity.centerPhase,Complex.norm_exp]

/-- Original corrected cosine amplitude has arbitrary Delta*v decay uniformly in both GL2 scales. -/
theorem exists_cosh_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v : ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ →
      ‖AdmissibleShortCoshAmplitude.amplitude χ T Δ Y₁ Y₂ v‖≤C/(1+Δ*|v|)^N := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortPacketDecay.exists_scaled_decay N 0 0 0
  refine ⟨2*C,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂
  have hDT' : Δ≤T := by nlinarith
  have hT : 0≤T := by linarith
  have hp := hb χ (-1) T Δ T Y₁ Y₂ v (by norm_num) hΔ hDT (by simp [abs_of_nonneg hT]) hY₁ hY₂
  have hm := hb χ (-1) T Δ (-T) Y₁ Y₂ v (by norm_num) hΔ hDT (by simp [abs_of_nonneg hT]) hY₁ hY₂
  simp only [AdmissibleShortPacketEnvelope.normalizedJet,pow_zero,one_mul,mul_one] at hp hm
  rw [AdmissibleShortPacketIdentity.amplitude_two_packets χ hΔ hDT' hY₁ hY₂ v]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_center,norm_center,one_mul,one_mul]
  exact (add_le_add hp hm).trans_eq (by ring)

/-- The literal compact spatial amplitude inherits uniform Delta*v decay, independently of all frequencies. -/
theorem exists_spatial_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v : ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ → ∀u : TriplePhaseGeometry.Vector,
      ‖AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u‖≤C/(1+Δ*|v|)^N := by
  obtain ⟨C,hC,hb⟩ := exists_cosh_bound N
  obtain ⟨B,hB,hp⟩ := DyadicRescale.exists_profile_derivative_bound 0
  refine ⟨B*C,mul_pos hB hC,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ u
  have hb' : ‖(DyadicRescale.profile u:ℂ)‖≤B := by
    simpa only [Complex.norm_real,norm_iteratedFDeriv_zero] using hp u
  rw [AdmissibleShortSpatialAmplitude.amplitude,norm_mul]
  exact (mul_le_mul hb' (hb χ T Δ _ _ v hΔ hDT
    (mul_pos hY₁ (AdmissibleShortSpatialAmplitude.coordinate_pos _ _))
    (mul_pos hY₂ (mul_pos (AdmissibleShortSpatialAmplitude.coordinate_pos _ _)
      (AdmissibleShortSpatialAmplitude.coordinate_pos _ _)))) (norm_nonneg _) hB.le).trans_eq (by ring)

/-- The original oscillatory spatial integral has uniform Delta*v decay at every frequency. -/
theorem exists_integral_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v s H c : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ →
      ‖TriplePhaseIntegral.integral s H c m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
        C/(1+Δ*|v|)^N := by
  obtain ⟨C,hC,hb⟩ := exists_spatial_bound N
  let V : ℝ := volume.real TriplePhaseIntegral.unitBox
  have hV : 0≤V := ENNReal.toReal_nonneg
  refine ⟨C*(V+1),by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ v s H c m hΔ hDT hY₁ hY₂
  let f : TriplePhaseGeometry.Vector→ℂ := fun u=>
    Complex.exp ((I*((2*Real.pi/c:ℝ):ℂ))*(TriplePhaseGeometry.phase (s*H) m u:ℂ))*
      AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u
  have hf (u : TriplePhaseGeometry.Vector) : ‖f u‖≤C/(1+Δ*|v|)^N := by
    have he : ‖Complex.exp ((I*((2*Real.pi/c:ℝ):ℂ))*(TriplePhaseGeometry.phase (s*H) m u:ℂ))‖=1 := by
      rw [Complex.norm_exp]
      simp
    rw [show f u=_ by rfl,norm_mul,he,one_mul]
    exact hb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ u
  have hz : ∀u∉TriplePhaseIntegral.unitBox,f u=0 := by
    intro u hu
    have ha : AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u=0 :=
      not_not.mp (fun hn=>hu (AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v hn))
    simp [f,ha]
  change ‖∫u,f u‖≤_
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hm := norm_setIntegral_le_of_norm_le_const_ae'
    ((ProductMellin.isCompact_box (d:=3) _ _).measure_lt_top (μ:=volume))
    (Eventually.of_forall (fun u (_ : u∈TriplePhaseIntegral.unitBox)=>hf u))
  apply hm.trans
  change C/(1+Δ*|v|)^N*V≤_
  have hd : 0<(1+Δ*|v|)^N := by positivity
  apply (le_div_iff₀ hd).mpr
  have he : C/(1+Δ*|v|)^N*V*(1+Δ*|v|)^N=C*V := by field_simp
  rw [he]
  nlinarith

/-- Stationary-theta retention cannot destroy the original uniform v decay; no bounded-frequency
or compact stationary-parameter hypothesis is required. -/
theorem exists_retained_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v s X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ →
      ‖AdmissibleShortSpatialComplementIdentity.retained χ T Δ Y₁ Y₂ s X m v‖≤C/(1+Δ*|v|)^N := by
  obtain ⟨C,hC,hb⟩ := exists_integral_bound N
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ v s X m hΔ hDT hY₁ hY₂
  rw [AdmissibleShortSpatialComplementIdentity.retained,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (AdmissibleShortSpatialComplementIdentity.norm_cutoff s X m v)).trans
    (hb χ T Δ Y₁ Y₂ v s (X*Real.cosh v) 1 m hΔ hDT hY₁ hY₂)

end DirichletWeylBound.AdmissibleShortPhysicalVDecay
