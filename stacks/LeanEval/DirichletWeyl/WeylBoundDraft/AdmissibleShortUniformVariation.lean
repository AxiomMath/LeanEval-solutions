module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseVariation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformLocalizedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortUniformVariation
open AdmissibleShortTransverseGeometry GaussianTransverseChart
open AdmissibleShortLocalizedJointJets

open AdmissibleShortTransverseVariation
/-- Genuine localized Gaussian transverse amplitudes have supremum and total variation
of order Delta^N X^(-3/2). The v derivative's extra Delta is integrated away. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀α : P,∀κ : ℝ → ℂ,ContDiff ℝ 1 κ →
    ∀ B V : ℝ,0≤B → (∀v,‖κ v‖≤B) → Integrable (deriv κ) →
      (∫v : ℝ,‖deriv κ v‖)≤V →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      tsupport κ ⊆ Icc v₀ v₁ → (∀z∈tsupport (F.value α),0≤u+z 3 ∧ scaled a z∈A) → ∀z : Space,
      (∀v,‖κ v • amplitude χ N j l m (F.value α) σ s T Δ b u r₁ r₂ a z v‖≤
        B*(C*Δ^N*(Real.exp u)^(-3/2 : ℝ))) ∧
      Integrable (deriv (fun v => κ v • amplitude χ N j l m (F.value α) σ s T Δ b u r₁ r₂ a z v)) ∧
      (∫v : ℝ,‖deriv (fun v => κ v • amplitude χ N j l m (F.value α) σ s T Δ b u r₁ r₂ a z v) v‖) ≤
        (C*Δ^N*(Real.exp u)^(-3/2 : ℝ))*(B*ScaledVariationTransfer.kernelMass+V) := by
  obtain ⟨C₀,hC₀,hb₀⟩ := AdmissibleShortUniformLocalizedJets.exists_mixed_bound F v₀ v₁ hA 0 N 0 j l m
  obtain ⟨C₁,hC₁,hb₁⟩ := AdmissibleShortUniformLocalizedJets.exists_mixed_bound F v₀ v₁ hA 2 N 1 j l m
  let C := C₀+C₁
  have hC : 0<C := add_pos hC₀ hC₁
  refine ⟨C,hC,?_⟩
  intro α
  have hG := F.smooth α
  have hGc := F.compact_value α
  intro κ hκ B V hB hκb hiκ hV q χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt hκs hpar z
  have hf := contDiff_amplitude χ N j l m hG hs hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ a z
  apply ScaledVariationTransfer.cutoff_variation_on_support (hf.of_le (by simp)) hκ
    (by linarith : 0<Δ) (by positivity) hB _ hκb _ hiκ hV
  · intro v hv
    have h := hb₀ α χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v (hκs hv) hpar
    simp only [norm_iteratedFDeriv_zero,Nat.add_zero,pow_zero,div_one] at h
    apply h.trans
    gcongr
    dsimp [C]
    linarith
  · intro v hv
    have h := hb₁ α χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v (hκs hv) hpar
    have he : ‖deriv (amplitude χ N j l m (F.value α) σ s T Δ b u r₁ r₂ a z) v‖ =
      ‖iteratedFDeriv ℝ 1 (amplitude χ N j l m (F.value α) σ s T Δ b u r₁ r₂ a z) v‖ := by
      rw [norm_iteratedFDeriv_one, norm_deriv_eq_norm_fderiv]
    rw [he]
    apply h.trans
    calc
      _ ≤ C*Δ^(N+1)*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|v|)^2 := by
        gcongr
        dsimp [C]
        linarith
      _ = _ := by rw [pow_succ];ring

end DirichletWeylBound.AdmissibleShortUniformVariation
