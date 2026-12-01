module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearCompactProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.RetainedAFEAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearAFESize
open Complex Real Set MeasureTheory ProductMellin Filter
open AdmissibleShortSinhNearCompactProfile AFEParameterDecay

/-- The actual nonlinear nearzero kernel keeps the original AFE size saving. -/
lemma exists_kernel_bound (A : ℝ) (hA : 0<A) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c : ℝ) (m : Fin 3→ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ → ∀p : SinhNearLogPhase.Chart,∀u : Space 3,
      ‖AdmissibleShortSinhNearLogKernel.kernel χ T Δ Y₁ Y₂ s X R c m (p,u)‖≤C*pair A T Y₁ Y₂ := by
  obtain ⟨B,hB,hb⟩ := RetainedAFEAmplitude.exists_scaled_bound A hA
  obtain ⟨D,hD,hd⟩ := DyadicRescale.exists_profile_derivative_bound 0
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R c m hΔ hDT hY₁ hY₂ p u
  have hΔT : Δ≤T := by nlinarith
  have hy₁ : 0<Y₁*RescaledMinusJets.coord 0 u := mul_pos hY₁ (RescaledMinusJets.coord_pos _ _)
  have hy₂ : 0<Y₂*(RescaledMinusJets.coord 1 u*RescaledMinusJets.coord 2 u) :=
    mul_pos hY₂ (mul_pos (RescaledMinusJets.coord_pos _ _) (RescaledMinusJets.coord_pos _ _))
  have h2 : 1/16≤RescaledMinusJets.coord 1 u*RescaledMinusJets.coord 2 u := by
    calc
      _ = (1/4:ℝ)*(1/4) := by norm_num
      _ ≤ _ := mul_le_mul (RescaledMinusJets.coord_lower 1 u) (RescaledMinusJets.coord_lower 2 u) (by norm_num) (RescaledMinusJets.coord_pos 1 u).le
  have hprof : ‖DyadicRescale.profile u‖≤D := by simpa only [norm_iteratedFDeriv_zero] using hd u
  have hh := hb χ T Δ Y₁ Y₂ _ _ ((R/X)*AdmissibleShortSinhNearLogAmplitude.shape p)
    hΔ hDT hY₁ hY₂ (RescaledMinusJets.coord_lower 0 u) h2
  rw [AdmissibleShortCoshAmplitude.amplitude_eq_jet χ hΔ hΔT hy₁ hy₂] at hh
  have hw : ‖SinhNearLogPhase.wave 1 (R/X) (SinhNearPhaseCoefficients.coefficients s R c m u) p‖=1 := by
    rw [SinhNearLogPhase.wave,Complex.norm_exp];simp
  simp only [AdmissibleShortSinhNearLogKernel.kernel,norm_mul,hw,one_mul,Complex.norm_real,
    AdmissibleShortSinhNearJointAmplitude.amplitude,AdmissibleShortSinhNearLogAmplitude.amplitude]
  calc
    _ ≤ D*(B*pair A T Y₁ Y₂) := mul_le_mul hprof hh (norm_nonneg _) hD.le
    _ = _ := by ring

/-- Zeroth bound for the original compact profile, with arbitrary AFE size saving. -/
theorem exists_bound (A : ℝ) (hA : 0<A) : ∃C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X R c L : ℝ) (m : Fin 3→ℝ)
      (a : BroadUniformLogProfile.Index),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ → 0<L → ∀z : Space 4,
      ‖profile χ T Δ Y₁ Y₂ s X R c L m a z‖≤C*pair A T Y₁ Y₂ := by
  obtain ⟨B,hB,hb⟩ := exists_kernel_bound A hA
  obtain ⟨W,hW,hw⟩ := SinhNearLowWindow.exists_bound 0
  let V : ℝ := (volume integrationBox).toReal+1
  refine ⟨V*(2*W*B),by dsimp [V];positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R c L m a hΔ hDT hY₁ hY₂ hL z
  have hT : 0<T := by nlinarith
  have hP := pair_pos A hT hY₁.le hY₂.le
  let E : ℝ := 2*W*B*pair A T Y₁ Y₂
  have hE : 0≤E := by dsimp [E];positivity
  have hf (v : Integration) : ‖integrand χ T Δ Y₁ Y₂ s X R c L m a (z,v)‖≤
      integrationBox.indicator (fun _ : Integration=>E) v := by
    by_cases hv : v∈integrationBox
    · rw [Set.indicator_of_mem hv]
      by_cases hz : z∈BroadLogCutoffFamily.box
      · have he : Real.exp (z 3)≤2 := by
          calc
            _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (hz 3).2
            _ = _ := Real.exp_log (by norm_num)
        have hw' : ‖SinhNearLowWindow.value a L m z‖≤W := by
          simpa only [norm_iteratedFDeriv_zero] using hw a L hL m 0 le_rfl z
        have hk := hb χ T Δ Y₁ Y₂ s X R c m hΔ hDT hY₁ hY₂ (z,v.1) v.2
        simp only [integrand,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ W*2*1*(B*pair A T Y₁ Y₂) := by
            gcongr
            exact ShortSmallCutoff.norm_le_one v.1
          _ = E := by dsimp [E];ring
      · rw [zero_outside χ T Δ Y₁ Y₂ s X R c L m a (z,v) (fun h=>hz h.1),norm_zero]
        exact hE
    · rw [Set.indicator_of_notMem hv,zero_outside χ T Δ Y₁ Y₂ s X R c L m a (z,v) (fun h=>hv h.2),norm_zero]
  have hi : Integrable (integrationBox.indicator (fun _ : Integration=>E)) :=
    (integrableOn_const compact_integrationBox.measure_lt_top.ne).integrable_indicator compact_integrationBox.measurableSet
  have hh := norm_integral_le_of_norm_le hi (Eventually.of_forall hf)
  rw [integral_indicator compact_integrationBox.measurableSet,setIntegral_const,smul_eq_mul] at hh
  apply hh.trans
  change (volume integrationBox).toReal*E≤_
  dsimp [E,V]
  nlinarith

end DirichletWeylBound.AdmissibleShortSinhNearAFESize
