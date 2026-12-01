module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2NaturalScaleDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshMixedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PlusCoshNaturalDecay

open Complex MeasureTheory Filter

/-- A scaled Gaussian moment, whose entire height dependence is the Jacobian T. -/
lemma exists_scaled_gaussian_moment (N : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ T : ℝ, 1 ≤ T →
    Integrable (fun t : ℝ => Real.exp (-(t/T)^2) * (1 + |t|/T)^N) ∧
    (∫ t : ℝ, Real.exp (-(t/T)^2) * (1 + |t|/T)^N) ≤ M*T := by
  obtain ⟨M, hM, hb⟩ := PlusCoshAmplitude.exists_gaussianHeight_moment N
  refine ⟨M, hM, ?_⟩
  intro T hT
  have hT0 : 0 < T := by linarith
  have he : (fun t : ℝ => Real.exp (-(t/T)^2) * (1 + |t|/T)^N) =
      fun t => PlusCoshAmplitude.gaussianHeight 1 N (t/T) := by
    funext t
    simp only [PlusCoshAmplitude.gaussianHeight, div_one, abs_div, abs_of_pos hT0]
  rw [he]
  refine ⟨(hb 1 le_rfl).1.comp_div hT0.ne', ?_⟩
  rw [Measure.integral_comp_div, smul_eq_mul, abs_of_pos hT0]
  have hh := (hb 1 le_rfl).2
  simp only [one_pow, mul_one] at hh
  calc
    _ ≤ T*M := mul_le_mul_of_nonneg_left hh hT0.le
    _ = _ := by ring

lemma exists_scaledJet_bound (r : ℕ) (hr : 1 ≤ r) (k A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T t y : ℝ), 1 ≤ T → 0 < y →
      (1 + y/T^r)^A * ‖GL2ComplexWeight.scaledJet χ r k (t : ℂ) y‖ ≤
        C * (1 + |t|/T)^(r*A) := by
  obtain ⟨C, hC, hb⟩ := GL2NaturalScaleDecay.exists_scaled_deriv r hr k A
  refine ⟨C, hC, ?_⟩
  intro q χ T t y hT hy
  simpa only [GL2ComplexWeight.scaledJet_real χ r hr k t hy, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy] using hb q χ T t y hT hy

/-- Real-axis bound for the actual spectral density, retaining both natural GL2 scales. -/
lemma exists_spectral_bound (A j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T y₁ y₂ v t : ℝ),
    1 ≤ T → 0 < y₁ → 0 < y₂ →
      ‖PlusCoshAmplitude.spectral χ j l m T y₁ y₂ v ((t : ℂ)*I)‖ ≤
        (C*T^(j+3)/T^4/((1+y₁/T)^A*(1+y₂/T^2)^A)) *
          (Real.exp (-(t/T)^2)*(1+|t|/T)^(j+3+3*A)) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_scaledJet_bound 1 (by norm_num) l A
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_scaledJet_bound 2 (by norm_num) m A
  let K : ℝ := 2/Real.cos (Real.pi/4)*Real.exp (1/4)
  have hK : 0 < K := by dsimp [K]; exact mul_pos (div_pos (by norm_num) PlusCoshAmplitude.cos_quarter_pos) (Real.exp_pos _)
  refine ⟨2^j*K*C₁*C₂, by positivity, ?_⟩
  intro q χ T y₁ y₂ v t hT hy₁ hy₂
  have hT0 : 0 < T := by linarith
  have hH : 0 < 1+|t| := by positivity
  have hs : 0 < 1+|t|/T := by positivity
  have hbase := PlusCoshAmplitude.spectralBase_bound hT (show (0 : ℝ) ∈ Set.Icc 0 (1/4) from ⟨le_rfl, by norm_num⟩) t
  simp only [Complex.ofReal_zero, zero_add] at hbase
  have hw₁ := hb₁ q χ T t y₁ hT hy₁
  simp only [pow_one, one_mul] at hw₁
  have hw₂ := hb₂ q χ T t y₂ hT hy₂
  have ht : -I*((t : ℂ)*I) = (t : ℂ) := by ring_nf; simp [I_sq]
  have he : ‖Complex.exp (-2*((t : ℂ)*I)*(v : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hd : 0 < (1+y₁/T)^A*(1+y₂/T^2)^A := by positivity
  rw [show (2^j*K*C₁*C₂*T^(j+3)/T^4/((1+y₁/T)^A*(1+y₂/T^2)^A)) *
    (Real.exp (-(t/T)^2)*(1+|t|/T)^(j+3+3*A)) =
    ((2^j*K*C₁*C₂*T^(j+3)/T^4) * (Real.exp (-(t/T)^2)*(1+|t|/T)^(j+3+3*A))) /
    ((1+y₁/T)^A*(1+y₂/T^2)^A) by ring]
  apply (le_div_iff₀ hd).mpr

  simp only [PlusCoshAmplitude.spectral, ht, norm_mul, norm_pow, norm_neg,
    norm_ofNat, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, he]
  calc
    _ = (2*|t|)^j * ‖PlusCoshAmplitude.spectralBase T ((t : ℂ)*I)‖ *
        ((1+y₁/T)^A * ‖GL2ComplexWeight.scaledJet χ 1 l (t : ℂ) y₁‖) *
        ((1+y₂/T^2)^A * ‖GL2ComplexWeight.scaledJet χ 2 m (t : ℂ) y₂‖) := by ring
    _ ≤ (2*(T*(1+|t|/T)))^j *
        ((K/T^4)*(Real.exp (-(t/T)^2)*(T*(1+|t|/T))^3)) *
        (C₁*(1+|t|/T)^A) * (C₂*(1+|t|/T)^(2*A)) := by
      gcongr
      · exact (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)).trans (GL2NaturalScaleDecay.height_le_scaled hT t)
      · exact hbase.trans (by dsimp [K]; gcongr; exact GL2NaturalScaleDecay.height_le_scaled hT t)
    _ = _ := by
      rw [show j+3+3*A = j+3+A+2*A by omega]
      simp only [mul_pow, pow_add]
      ring

/-- Both natural GL2 scales decay arbitrarily rapidly; the height loss is exactly T^j. -/
theorem exists_jet_decay (A j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T y₁ y₂ v : ℝ),
    1 ≤ T → 0 < y₁ → 0 < y₂ →
      ‖PlusCoshAmplitude.jet χ j l m T y₁ y₂ v‖ ≤
        C*T^j/(1+y₁/T)^A/(1+y₂/T^2)^A := by
  obtain ⟨C, hC, hb⟩ := exists_spectral_bound A j l m
  obtain ⟨M, hM, hi⟩ := exists_scaled_gaussian_moment (j+3+3*A)
  refine ⟨C*M, by positivity, ?_⟩
  intro q χ T y₁ y₂ v hT hy₁ hy₂
  have hT0 : 0 < T := by linarith
  have hn := norm_integral_le_of_norm_le ((hi T hT).1.const_mul
    (C*T^(j+3)/T^4/((1+y₁/T)^A*(1+y₂/T^2)^A)))
    (Eventually.of_forall (hb q χ T y₁ y₂ v · hT hy₁ hy₂))
  rw [integral_const_mul] at hn
  simp only [PlusCoshAmplitude.jet, VerticalContour.verticalIntegral, Complex.ofReal_zero, zero_add]
  calc
    _ ≤ (C*T^(j+3)/T^4/((1+y₁/T)^A*(1+y₂/T^2)^A))*(M*T) :=
      hn.trans (mul_le_mul_of_nonneg_left (hi T hT).2 (by positivity))
    _ = _ := by rw [pow_add]; field_simp

/-- This is the actual normalized mixed derivative of the original T^-2 cosine amplitude. -/
theorem exists_mixed_decay (A j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (T y₁ y₂ v : ℝ),
    1 ≤ T → 0 < y₁ → 0 < y₂ →
      y₁^l*y₂^m*‖iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
        (fun y₁ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v) y₁) y₂) v‖ ≤
        C*T^j/(1+y₁/T)^A/(1+y₂/T^2)^A := by
  obtain ⟨C, hC, hb⟩ := exists_jet_decay A j l m
  refine ⟨C, hC, ?_⟩
  intro q χ T y₁ y₂ v hT hy₁ hy₂
  have h := hb q χ T y₁ y₂ v hT hy₁ hy₂
  rw [← PlusCoshMixedJets.normalized_mixed_deriv_eq χ j l m hT hy₁ hy₂ v] at h
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hy₁, abs_of_pos hy₂] using h

end DirichletWeylBound.PlusCoshNaturalDecay
