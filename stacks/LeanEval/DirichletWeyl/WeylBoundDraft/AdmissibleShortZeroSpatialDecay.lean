module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroFrequencySpatialScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory
namespace DirichletWeylBound.AdmissibleShortZeroSpatialDecay
open ZeroFrequencySpatialScale

/-- A genuine zero Fourier coordinate makes either signed cubic phase nonstationary. -/
lemma offstationary (s H : ℝ) (m : Fin 3→ℝ) (hm : ∃i,m i=0) :
    OffstationaryIntegral.Offstationary s H m := by
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,Or.inl (by rw [hi,mul_zero])⟩

/-- Actual repeated spatial integration by parts, uniform in the shared AFE scales and corrected test. -/
theorem exists_height_decay (n : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v s H : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<H → (∃i,m i=0) →
      ‖TriplePhaseIntegral.integral s H 1 m
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤C/(1+size H m)^n := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortSpatialUniformJets.exists_amplitude_bound n
  obtain ⟨B,hB,hb⟩ := OffstationaryIntegral.exists_bound 0
  obtain ⟨D,hD,hd⟩ := OffstationaryIntegral.exists_bound n
  refine ⟨(B*A+D*A)*2^n,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ v s H m hΔ hDT hY₁ hY₂ hs hH hm
  have hf := AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v
  have hsupport := AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v
  have hzero := hb s H 1 m hs hH one_ne_zero (offstationary s H m hm) _ hf hsupport A hA.le
    (fun j hj u=>ha χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂ j (by omega) u)
  simp only [pow_zero,mul_one] at hzero
  have hn := hd s H 1 m hs hH one_ne_zero (offstationary s H m hm) _ hf hsupport A hA.le
    (ha χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂)
  simp only [abs_one] at hn
  exact regularize n (size_pos hH m) (mul_nonneg hB.le hA.le) (mul_nonneg hD.le hA.le) hzero hn

/-- The zero-coordinate gain leaves simultaneous quadratic decay in every rescaled Fourier coordinate. -/
theorem exists_product_decay (n : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ v s H : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<H → (∃i,m i=0) →
      ‖TriplePhaseIntegral.integral s H 1 m
        (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)‖≤
          (C/(1+H)^n)*decay m := by
  obtain ⟨C,hC,hb⟩ := exists_height_decay (n+6)
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ v s H m hΔ hDT hY₁ hY₂ hs hH hm
  have h := hb χ T Δ Y₁ Y₂ v s H m hΔ hDT hY₁ hY₂ hs hH hm
  have hp := mul_le_mul_of_nonneg_left (product_bound n hH.le m) hC.le
  apply h.trans
  convert hp using 1 <;> ring

end DirichletWeylBound.AdmissibleShortZeroSpatialDecay
