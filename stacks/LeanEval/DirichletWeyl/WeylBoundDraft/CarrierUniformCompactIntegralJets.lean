module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierUniformGlobalAmplitudeJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGlobalIntegralJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierUniformCompactIntegralJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseIntegralJets

/-- Actual compact-v transverse jets, with constants before the full logarithmic family. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ),
    σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈A) → ∀z : Space,
    ‖iteratedFDeriv ℝ N (integrated χ j l m (F.value p) κ σ s T Δ b u r₁ r₂ x a) z‖≤
      C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2:ℝ)*(∫v : ℝ,‖κ v‖) := by
  obtain ⟨C,hC,hb⟩ := CarrierUniformGlobalAmplitudeJets.exists_bound F hA 0 N j l m
  refine ⟨C,hC,?_⟩
  intro p κ hκ hκc q χ σ s T Δ b u r₁ r₂ x a hσ hs hΔ hDT hbt hpar z
  have hG := F.smooth p
  have hGc := F.compact_value p
  have hDT' : Δ≤T := by nlinarith
  have hJ := contDiff_joint χ j l m hG hκ hs hΔ hDT' hbt.le σ u r₁ r₂ x a
  have hmajor := ((hκ.continuous.integrable_of_hasCompactSupport (μ:=volume) hκc).norm).const_mul
    (C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2:ℝ))
  have hh := CompactIntegralJet.norm_le (volume : Measure ℝ) hJ hGc hκc
    (joint_zero χ j l m (F.value p) κ σ s T Δ b u r₁ r₂ x a) N z hmajor (fun v => by
      rw [CarrierGlobalIntegralJets.norm_partial χ j l m hG κ σ hs hΔ hDT' hbt.le u r₁ r₂ x a N v z]
      have h := hb p χ σ s T Δ b u r₁ r₂ x a hσ hs hΔ hDT hbt hpar v z
      simp only [pow_zero,div_one] at h
      calc
        _ ≤ ‖κ v‖*(C*(1+|x|)^N*(Real.exp u)^(-3/2:ℝ)) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ ≤ ‖κ v‖*(C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2:ℝ)) := by
          gcongr
          nlinarith [abs_nonneg x]
        _ = _ := by ring)
  change ‖iteratedFDeriv ℝ N (integrated χ j l m (F.value p) κ σ s T Δ b u r₁ r₂ x a) z‖≤_ at hh
  exact hh.trans_eq (integral_const_mul _ _)

end DirichletWeylBound.CarrierUniformCompactIntegralJets
