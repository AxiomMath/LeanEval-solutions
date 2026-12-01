module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortUniformIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEParameterDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortAFEMoments
open Complex MeasureTheory Set Filter AFEParameterDecay

/-- Exact Delta dependence of the actual whole-line spectral moment. -/
lemma spectral_moment (n : ℕ) : ∃C : ℝ,0<C ∧ ∀T Δ : ℝ,1≤Δ → Δ^2≤T →
    (∫t : ℝ,‖ShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^n)≤C*Δ*T^(n+1) := by
  obtain ⟨C,hC,hb⟩ := ShortTestBounds.exists_weighted_moment (n+1)
  refine ⟨C,hC,?_⟩
  intro T Δ hΔ hDT
  have hΔ0 : 0<Δ := zero_lt_one.trans_le hΔ
  have hΔT : Δ≤T := by nlinarith
  calc
    _ ≤ ∫t : ℝ,(1+|t|)^(n+1)*‖SpectralTest.shortTest T Δ (t:ℂ)‖ := by
      apply integral_mono (ShortCompactWeight.integrable_envelope T hΔ0 n) (hb T Δ hΔ hΔT).1
      intro t
      simp only [ShortCompactWeight.spectralFactor,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ ((1+|t|)*‖SpectralTest.shortTest T Δ (t:ℂ)‖)*(1+|t|)^n := by gcongr;linarith [abs_nonneg t]
        _ = _ := by rw [pow_succ];ring
    _ ≤ _ := (hb T Δ hΔ hΔT).2

/-- Polynomial height transport costs no new power of T in the integrated short packet. -/
lemma normalized_moment (n N : ℕ) : ∃C : ℝ,0<C ∧ ∀T Δ : ℝ,1≤Δ → Δ^2≤T →
    Integrable (fun t : ℝ => ‖ShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^n*(1+((1+|t|)/T)^N)) ∧
    (∫t : ℝ,‖ShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^n*(1+((1+|t|)/T)^N))≤C*Δ*T^(n+1) := by
  obtain ⟨C,hC,hb⟩ := spectral_moment n
  obtain ⟨D,hD,hd⟩ := spectral_moment (n+N)
  refine ⟨C+D,by positivity,?_⟩
  intro T Δ hΔ hDT
  have hΔ0 : 0<Δ := zero_lt_one.trans_le hΔ
  have hT : 0<T := by nlinarith
  have h0 := ShortCompactWeight.integrable_envelope T hΔ0 n
  have hN := ShortCompactWeight.integrable_envelope T hΔ0 (n+N)
  have he : (fun t : ℝ => ‖ShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^n*(1+((1+|t|)/T)^N))=
      fun t => ‖ShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^n+
        (T^N)⁻¹*(‖ShortCompactWeight.spectralFactor T Δ t‖*(1+|t|)^(n+N)) := by
    funext t
    rw [div_pow,pow_add]
    ring
  rw [he]
  refine ⟨h0.add (hN.const_mul _),?_⟩
  rw [integral_add h0 (hN.const_mul _),integral_const_mul]
  calc
    _ ≤ C*Δ*T^(n+1)+(T^N)⁻¹*(D*Δ*T^((n+N)+1)) := add_le_add (hb T Δ hΔ hDT)
      (mul_le_mul_of_nonneg_left (hd T Δ hΔ hDT) (by positivity))
    _ = _ := by
      rw [show n+N+1=(n+1)+N by omega,pow_add]
      field_simp
      ring

end DirichletWeylBound.ShortAFEMoments
