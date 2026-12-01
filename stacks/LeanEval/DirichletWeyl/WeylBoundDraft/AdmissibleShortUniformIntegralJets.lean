module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLocalizedIntegralJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformLocalizedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortUniformIntegralJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart

open AdmissibleShortLocalizedIntegralJets
/-- Actual localized v integration preserves every transverse Gaussian jet with the true
L1 mass of the physical cutoff. The constant is independent of the Mellin frequency y. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀α : P,∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
      Function.support κ ⊆ Icc v₀ v₁ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (c σ s T Δ b u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ),
      0<c → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      (∀z∈tsupport (F.value α),0≤u+z 3 ∧ scaled a z∈A) → ∀z : Space,
      ‖iteratedFDeriv ℝ N (integrated χ j l m (F.value α) κ c σ s T Δ b u r₁ r₂ y a) z‖ ≤
        C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortUniformLocalizedJets.exists_mixed_bound F v₀ v₁ hA 0 N 0 j l m
  refine ⟨C,hC,?_⟩
  intro α
  have hG := F.smooth α
  have hGc := F.compact_value α
  intro κ hκ hκc hκs q χ c σ s T Δ b u r₁ r₂ y a hc hσ hs hΔ hDT hbt hpar z
  have hDT' : Δ≤T := by nlinarith
  have hJ := contDiff_joint χ j l m hG hκ hc hs hΔ hDT' hbt.le σ u r₁ r₂ y a
  have hmajor := ((hκ.continuous.integrable_of_hasCompactSupport (μ := volume) hκc).norm).const_mul
    (C*Δ^N*(Real.exp u)^(-3/2 : ℝ))
  have hh := CompactIntegralJet.norm_le (volume : Measure ℝ) hJ hGc hκc
    (joint_zero χ j l m (F.value α) κ c σ s T Δ b u r₁ r₂ y a) N z hmajor (fun v => by
      have hf := hG.mul (AdmissibleShortTransversePhysicalJets.contDiff_body χ j l m σ hs hΔ hDT'
        hbt.le u r₁ r₂ a v)
      have he := iteratedFDeriv_const_smul_apply' (x := z)
        (f := AdmissibleShortLocalizedTransverseJets.localized χ j l m (F.value α) σ s T Δ b u r₁ r₂ a v)
        (a := κ v*CoshMellinSmoothCutoff.phase c b y v)
        (hf.contDiffAt.of_le (by simp : (N:ℕ∞ω)≤∞))
      change iteratedFDeriv ℝ N (fun z => joint χ j l m (F.value α) κ c σ s T Δ b u r₁ r₂ y a (z,v)) z=_ at he
      rw [he,norm_smul,norm_mul,CoshMellinSmoothCutoff.norm_phase,mul_one]
      by_cases hv : κ v=0
      · simp [hv]
      · have h := hb α χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v (hκs hv) hpar
        simp only [pow_zero,div_one,Nat.add_zero,norm_iteratedFDeriv_zero] at h
        change ‖κ v‖*‖iteratedFDeriv ℝ N (fun y=>
          AdmissibleShortLocalizedJointJets.localized χ j l m (F.value α) σ s T Δ b u r₁ r₂ a (y,v)) z‖≤_
        exact (mul_le_mul_of_nonneg_left h (norm_nonneg (κ v))).trans_eq (by ring))
  change ‖iteratedFDeriv ℝ N (integrated χ j l m (F.value α) κ c σ s T Δ b u r₁ r₂ y a) z‖≤_ at hh
  exact hh.trans_eq (integral_const_mul _ _)

end DirichletWeylBound.AdmissibleShortUniformIntegralJets
