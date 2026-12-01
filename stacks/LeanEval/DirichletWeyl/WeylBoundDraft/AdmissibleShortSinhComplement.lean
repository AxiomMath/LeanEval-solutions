module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialUniformJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhComplementPower

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhComplement
open Complex Real Set MeasureTheory

/-- Folding a negative cubic scale changes the spatial sign and preserves the actual cutoff. -/
lemma remainder_fold (s H c : ℝ)(m : Fin 3→ℝ)(a : TriplePhaseGeometry.Vector→ℂ) :
    StationaryComplementGeometry.remainder s H c m a=
      StationaryComplementGeometry.remainder (if 0≤H then s else -s) |H| c m a := by
  by_cases hH : 0≤H
  · simp only [ite_eq_left hH,abs_of_nonneg hH]
  · have hp : StationaryComplementGeometry.parameters (-s) (-H) m=
        StationaryComplementGeometry.parameters s H m := by
      ext i
      simp [StationaryComplementGeometry.parameters]
    simp only [ite_eq_right hH,abs_of_neg (lt_of_not_ge hH),
      StationaryComplementGeometry.remainder,hp,TriplePhaseIntegral.integral,neg_mul_neg]

/-- The literal original complementary summand admits arbitrary spatial-frequency decay off v=0. -/
theorem exists_frequency_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X R : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → ∀v : ℝ,v≠0 →
      ‖AdmissibleShortSinhPartition.remainder χ T Δ Y₁ Y₂ s X R m v‖≤
        C*(1/OffstationaryIntegral.frequencyScale (X*|Real.sinh v|) m)^N := by
  obtain ⟨A,hA,hAb⟩ := AdmissibleShortSpatialUniformJets.exists_amplitude_bound N
  obtain ⟨D,hD,hDb⟩ := StationaryComplementGeometry.exists_bound N
  refine ⟨D*A,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R m hΔ hDT hY₁ hY₂ hs hX v hv
  have hsinh : Real.sinh v≠0 := by simpa using hv
  have hH : 0<X*|Real.sinh v| := mul_pos hX (abs_pos.mpr hsinh)
  have hσ : (if 0≤X*Real.sinh v then s else -s)^2=1 := by split_ifs <;> simpa using hs
  have hb := hDb (if 0≤X*Real.sinh v then s else -s) (X*|Real.sinh v|) 1 m hσ hH one_ne_zero
    (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)
    (AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v)
    (AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v) A hA.le
    (hAb χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂)
  have he := remainder_fold s (X*Real.sinh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)
  rw [abs_mul,abs_of_pos hX] at he
  rw [←he] at hb
  rw [AdmissibleShortSinhPartition.remainder_eq,mul_assoc,norm_mul]
  apply (mul_le_mul_of_nonneg_right (ShortSmallCutoff.norm_complement_le_one _) (norm_nonneg _)).trans
  simpa only [one_mul,StationaryComplementGeometry.remainder,AdmissibleShortSinhPartition.theta,
    AdmissibleShortSinhPartition.original,abs_one] using hb

/-- Outside the genuine nearzero cutoff, extra spatial IBP gives a globally integrable sinh envelope. -/
theorem exists_kernel_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X R : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → 1≤R → ∀v : ℝ,
      ‖AdmissibleShortSinhPartition.remainder χ T Δ Y₁ Y₂ s X R m v‖≤
        C*R^(-((N+1:ℕ):ℝ))*SinhResonanceKernel.kernel (X*v/R) := by
  obtain ⟨C,hC,hb⟩ := exists_frequency_bound (N+3)
  refine ⟨4*C,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R m hΔ hDT hY₁ hY₂ hs hX hR v
  have hR0 : 0<R := by linarith
  by_cases hv : |v|≤R/X
  · rw [AdmissibleShortSinhPartition.remainder_eq,AdmissibleShortSinhPartition.nearCutoff_one hX hR0 hv]
    simp only [sub_self,zero_mul,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hR0.le _)) (SinhResonanceKernel.nonneg _)
  · have hv' : R<X*|v| := by
      have h := (div_lt_iff₀ hX).mp (lt_of_not_ge hv)
      nlinarith
    have hv0 : v≠0 := by intro he;rw [he,abs_zero,mul_zero] at hv';linarith
    have hz : 1≤X*|v|/R := (le_div_iff₀ hR0).mpr (by simpa using hv'.le)
    have hF : R*(X*|v|/R)≤OffstationaryIntegral.frequencyScale (X*|Real.sinh v|) m := by
      have he : R*(X*|v|/R)=X*|v| := by field_simp
      rw [he]
      exact (mul_le_mul_of_nonneg_left (SinhResonanceKernel.abs_le_abs_sinh v) hX.le).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>abs_nonneg (m i))))
    have hp := SinhComplementPower.envelope N hR hz hF
    have he : SinhResonanceKernel.kernel (X*|v|/R)=SinhResonanceKernel.kernel (X*v/R) := by
      simp only [SinhResonanceKernel.kernel,abs_div,abs_mul,abs_abs]
    rw [he] at hp
    exact (hb χ T Δ Y₁ Y₂ s X R m hΔ hDT hY₁ hY₂ hs hX v hv0).trans
      ((mul_le_mul_of_nonneg_left hp hC.le).trans_eq (by ring))

/-- The original both-sign MINUS remainder has arbitrary R-saving, with its exact unit normalization. -/
theorem exists_unit_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X R : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X → 1≤R →
      ‖AdmissibleShortSinhPartition.unitRemainder χ T Δ Y₁ Y₂ X R m‖≤
        C*Δ*T/X*R^(-(N:ℝ)) := by
  obtain ⟨A,hA,hb⟩ := exists_kernel_bound N
  let K : ℝ := |∫v : ℝ,SinhResonanceKernel.kernel v|+1
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨A*K/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X R m hΔ hDT hY₁ hY₂ hX hR
  have hR0 : 0<R := by linarith
  have hi : Integrable (fun v : ℝ=>SinhResonanceKernel.kernel (X*v/R)) := by
    simpa only [div_mul_eq_mul_div] using SinhResonanceKernel.integrable_scaled (div_pos hX hR0)
  have hpoint (v : ℝ) :
      ‖AdmissibleShortSinhPartition.remainder χ T Δ Y₁ Y₂ 1 X R m v+
        AdmissibleShortSinhPartition.remainder χ T Δ Y₁ Y₂ (-1) X R m v‖≤
      (2*A*R^(-((N+1:ℕ):ℝ)))*SinhResonanceKernel.kernel (X*v/R) := by
    exact (norm_add_le _ _).trans ((add_le_add
      (hb χ T Δ Y₁ Y₂ 1 X R m hΔ hDT hY₁ hY₂ (by norm_num) hX hR v)
      (hb χ T Δ Y₁ Y₂ (-1) X R m hΔ hDT hY₁ hY₂ (by norm_num) hX hR v)).trans_eq (by ring))
  have hh := norm_integral_le_of_norm_le (hi.const_mul (2*A*R^(-((N+1:ℕ):ℝ)))) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hh
  have he : (∫v : ℝ,SinhResonanceKernel.kernel (X*v/R))=
      (R/X)*(∫v : ℝ,SinhResonanceKernel.kernel v) := by
    have h := SinhResonanceKernel.integral_scaled (div_pos hX hR0)
    simp only [div_mul_eq_mul_div] at h
    rw [h]
    field_simp
  rw [he] at hh
  have hmass : (∫v : ℝ,SinhResonanceKernel.kernel v)≤K :=
    (le_abs_self _).trans (by dsimp [K];linarith)
  have hh' := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmass (div_pos hR0 hX).le) (by positivity))
  have hp := SinhComplementPower.radius_cancel N hR0
  have hD : 0<Δ := by linarith
  have hT : 0<T := by linarith
  have hn : ‖(Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)‖=Δ*T/(2*Real.pi) := by
    simp [Complex.norm_real,abs_of_pos hD,abs_of_pos hT,abs_of_pos Real.pi_pos]
  rw [AdmissibleShortSinhPartition.unitRemainder,norm_mul,hn]
  apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0≤Δ*T/(2*Real.pi))).trans_eq
  calc
    _ = (A*K/Real.pi)*Δ*T/X*(R^(-((N+1:ℕ):ℝ))*R) := by ring
    _ = _ := by rw [hp]

end DirichletWeylBound.AdmissibleShortSinhComplement
