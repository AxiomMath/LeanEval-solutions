module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFECompactDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortAFEMoments

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RetainedAFEAmplitude
open Complex Real MeasureTheory Set Filter AFEParameterDecay

/-- Absolute spectral integration keeps arbitrary AFE suppression. The actual compact v cutoff
will later make uniformity in v sufficient; no stationary-phase cancellation is used here. -/
theorem exists_scaled_bound (A : ℝ) (hA : 0<A) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ z₁ z₂ v : ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ → 1/4≤z₁ → 1/16≤z₂ →
      ‖AdmissibleShortCoshAmplitude.amplitude χ T Δ (Y₁*z₁) (Y₂*z₂) v‖≤C*pair A T Y₁ Y₂ := by
  obtain ⟨C₁,hC₁,hb₁⟩ := AFECompactDecay.rescaled_bound 1 (by norm_num) 0 A hA (1/4) (by norm_num) (by norm_num)
  obtain ⟨C₂,hC₂,hb₂⟩ := AFECompactDecay.rescaled_bound 2 (by norm_num) 0 A hA (1/16) (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge (3*A)
  obtain ⟨D,hD,hd⟩ := AdmissibleShortAFEMoments.normalized_moment 0 N
  refine ⟨C₁*C₂*D,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ z₁ z₂ v hΔ hDT hY₁ hY₂ hz₁ hz₂
  have hT : 0<T := by nlinarith
  have hΔ0 : 0<Δ := by linarith
  have hE := pair_pos A hT hY₁.le hY₂.le
  have hb (t : ℝ) : ‖(t:ℂ)*(Real.tanh (Real.pi*t):ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)*
      GL2AFEWeight.weight χ 1 t (Y₁*z₁)*GL2AFEWeight.weight χ 2 t (Y₂*z₂)*(Real.cos (2*t*v):ℂ)‖≤
      (C₁*C₂*pair A T Y₁ Y₂)*(‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^0*(1+((1+|t|)/T)^N)) := by
    have h1 : ‖GL2AFEWeight.weight χ 1 t (Y₁*z₁)‖≤C₁*factor A 1 (1+|t|) Y₁ := by
      simpa only [norm_iteratedFDeriv_zero] using hb₁ q χ t Y₁ z₁ hY₁ hz₁
    have h2 : ‖GL2AFEWeight.weight χ 2 t (Y₂*z₂)‖≤C₂*factor A 2 (1+|t|) Y₂ := by
      simpa only [norm_iteratedFDeriv_zero] using hb₂ q χ t Y₂ z₂ hY₂ hz₂
    have hf1 := factor_pos A 1 (by positivity : 0<1+|t|) hY₁.le
    have hf2 := factor_pos A 2 (by positivity : 0<1+|t|) hY₂.le
    have ht := (Real.abs_tanh_lt_one (Real.pi*t)).le
    have hc := Real.abs_cos_le_one (2*t*v)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |t| *1*‖AdmissibleShortTest.test T Δ (t:ℂ)‖*
        (C₁*factor A 1 (1+|t|) Y₁)*(C₂*factor A 2 (1+|t|) Y₂)*1 := by gcongr
      _ = (C₁*C₂)*‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*pair A (1+|t|) Y₁ Y₂ := by
        simp only [AdmissibleShortCompactWeight.spectralFactor,norm_mul,Complex.norm_real,Real.norm_eq_abs,pair]
        ring
      _ ≤ (C₁*C₂)*‖AdmissibleShortCompactWeight.spectralFactor T Δ t‖*
        (pair A T Y₁ Y₂*(1+((1+|t|)/T)^N)) := mul_le_mul_of_nonneg_left
          (pair_transport hA.le (by positivity) hT hY₁.le hY₂.le N hN) (by positivity)
      _ = _ := by simp only [pow_zero,mul_one];ring
  have hi := norm_integral_le_of_norm_le ((hd T Δ hΔ hDT).1.const_mul (C₁*C₂*pair A T Y₁ Y₂)) (Eventually.of_forall hb)
  rw [integral_const_mul] at hi
  have hm := hi.trans (mul_le_mul_of_nonneg_left (hd T Δ hΔ hDT).2 (by positivity))
  rw [AdmissibleShortCoshAmplitude.amplitude,norm_mul,norm_inv,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hΔ0,abs_of_pos hT]
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by norm_num only [Nat.reduceAdd,pow_one];field_simp)

/-- The literal original dyadic spatial amplitude has arbitrary AFE saving at every point. -/
theorem exists_spatial_bound (A : ℝ) (hA : 0<A) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v : ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ → ∀u : CoupledPoissonWeight.Space,
      ‖AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v u‖≤
        |DyadicRescale.profile u| *(C*pair A T Y₁ Y₂) := by
  obtain ⟨C,hC,hb⟩ := exists_scaled_bound A hA
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ u
  rw [AdmissibleShortSpatialAmplitude.amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply hb χ T Δ Y₁ Y₂ _ _ v hΔ hDT hY₁ hY₂
  · exact RescaledMinusJets.coord_lower 0 u
  · have h1 := RescaledMinusJets.coord_lower 1 u
    have h2 := RescaledMinusJets.coord_lower 2 u
    change 1/16≤RescaledMinusJets.coord 1 u*RescaledMinusJets.coord 2 u
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

end DirichletWeylBound.RetainedAFEAmplitude
