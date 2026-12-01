module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroSpatialDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhResonanceKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory
namespace DirichletWeylBound.AdmissibleShortZeroHyperbolic
open ZeroFrequencySpatialScale

/-- A zero coordinate gives arbitrary spatial decay across the true sinh resonance, with all frequency factors retained. -/
theorem exists_sinh_bound (n : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → (∃i,m i=0) → ∀v : ℝ,v≠0 →
      ‖TriplePhaseIntegral.integral s (X*Real.sinh v) 1 m
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
          (C/(1+X*|v|)^n)*decay m := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortZeroSpatialDecay.exists_product_decay n
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs hX hm v hv
  have hv0 : 0 < |v| := abs_pos.mpr hv
  have hH : 0<X*|Real.sinh v| := mul_pos hX (hv0.trans_le (SinhResonanceKernel.abs_le_abs_sinh v))
  let σ : ℝ := if 0≤Real.sinh v then s else -s
  have hσ : σ^2=1 := by dsimp [σ];split <;> simpa using hs
  have heq : σ*(X*|Real.sinh v|)=s*(X*Real.sinh v) := by
    dsimp [σ]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)];ring
  have h := hb χ T Δ Y₁ Y₂ v σ (X*|Real.sinh v|) m hΔ hDT hY₁ hY₂ hσ hH hm
  have he : TriplePhaseIntegral.integral σ (X*|Real.sinh v|) 1 m
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)=
      TriplePhaseIntegral.integral s (X*Real.sinh v) 1 m
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v) := by
    unfold TriplePhaseIntegral.integral
    rw [heq]
  rw [he] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by unfold decay;positivity)
  apply div_le_div_of_nonneg_left hC.le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (SinhResonanceKernel.abs_le_abs_sinh v) hX.le]

/-- PLUS zero coordinates have genuine arbitrary nonstationary spatial decay in the cosh height. -/
theorem exists_cosh_bound (n : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → (∃i,m i=0) → ∀v : ℝ,
      ‖TriplePhaseIntegral.integral s (X*Real.cosh v) 1 m
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
          (C/(1+X*Real.cosh v)^n)*decay m := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortZeroSpatialDecay.exists_product_decay n
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs hX hm v
  exact hb χ T Δ Y₁ Y₂ v s (X*Real.cosh v) m hΔ hDT hY₁ hY₂ hs
    (mul_pos hX (Real.cosh_pos v)) hm

end DirichletWeylBound.AdmissibleShortZeroHyperbolic
