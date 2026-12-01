module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLocalizedJointJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledCutoffVariation
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseVariation
open AdmissibleShortTransverseGeometry GaussianTransverseChart
open AdmissibleShortLocalizedJointJets

/-- The actual operator-valued transverse jet of the compactly localized Gaussian. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (N j l m : ℕ) (G : Space → ℂ)
    (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z : Space) (v : ℝ) : Space [×N]→L[ℝ] ℂ :=
  iteratedFDeriv ℝ N (fun y => localized χ j l m G σ s T Δ b u r₁ r₂ a (y,v)) z

lemma contDiff_localized {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) {s T Δ b : ℝ}
    (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (localized χ j l m G σ s T Δ b u r₁ r₂ a) :=
  (hG.comp contDiff_fst).mul
    (AdmissibleShortTransverseJointJets.contDiff_body χ j l m σ hs hΔ hDT hb u r₁ r₂ a)

lemma contDiff_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (N j l m : ℕ)
    {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) {s T Δ b : ℝ}
    (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    ContDiff ℝ ∞ (amplitude χ N j l m G σ s T Δ b u r₁ r₂ a z) := by
  have hf := contDiff_localized χ j l m hG hs hΔ hDT hb σ u r₁ r₂ a
  have hj := JointSmoothIntegral.contDiff_partial_jets hf N
  change ContDiff ℝ ∞ ((fun p : Space×ℝ =>
      iteratedFDeriv ℝ N (fun y => localized χ j l m G σ s T Δ b u r₁ r₂ a (y,p.2)) p.1) ∘
      (fun v : ℝ => (z,v)))
  exact hj.comp (contDiff_const.prodMk contDiff_id)

/-- Genuine localized Gaussian transverse amplitudes have supremum and total variation
of order Delta^N X^(-3/2). The v derivative's extra Delta is integrated away. -/
theorem exists_bound {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ 1 κ →
    ∀ B V : ℝ,0≤B → (∀v,‖κ v‖≤B) → Integrable (deriv κ) →
      (∫v : ℝ,‖deriv κ v‖)≤V →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      tsupport κ ⊆ Icc v₀ v₁ → (∀z∈tsupport G,0≤u+z 3 ∧ scaled a z∈A) → ∀z : Space,
      (∀v,‖κ v • amplitude χ N j l m G σ s T Δ b u r₁ r₂ a z v‖≤
        B*(C*Δ^N*(Real.exp u)^(-3/2 : ℝ))) ∧
      Integrable (deriv (fun v => κ v • amplitude χ N j l m G σ s T Δ b u r₁ r₂ a z v)) ∧
      (∫v : ℝ,‖deriv (fun v => κ v • amplitude χ N j l m G σ s T Δ b u r₁ r₂ a z v) v‖) ≤
        (C*Δ^N*(Real.exp u)^(-3/2 : ℝ))*(B*ScaledVariationTransfer.kernelMass+V) := by
  obtain ⟨C₀,hC₀,hb₀⟩ := AdmissibleShortLocalizedJointJets.exists_mixed_bound hG hGc v₀ v₁ hA 0 N 0 j l m
  obtain ⟨C₁,hC₁,hb₁⟩ := AdmissibleShortLocalizedJointJets.exists_mixed_bound hG hGc v₀ v₁ hA 2 N 1 j l m
  let C := C₀+C₁
  have hC : 0<C := add_pos hC₀ hC₁
  refine ⟨C,hC,?_⟩
  intro κ hκ B V hB hκb hiκ hV q χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt hκs hpar z
  have hf := contDiff_amplitude χ N j l m hG hs hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ a z
  apply ScaledVariationTransfer.cutoff_variation_on_support (hf.of_le (by simp)) hκ
    (by linarith : 0<Δ) (by positivity) hB _ hκb _ hiκ hV
  · intro v hv
    have h := hb₀ χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v (hκs hv) hpar
    simp only [norm_iteratedFDeriv_zero,Nat.add_zero,pow_zero,div_one] at h
    apply h.trans
    gcongr
    dsimp [C]
    linarith
  · intro v hv
    have h := hb₁ χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v (hκs hv) hpar
    have he : ‖deriv (amplitude χ N j l m G σ s T Δ b u r₁ r₂ a z) v‖ =
      ‖iteratedFDeriv ℝ 1 (amplitude χ N j l m G σ s T Δ b u r₁ r₂ a z) v‖ := by
      rw [norm_iteratedFDeriv_one, norm_deriv_eq_norm_fderiv]
    rw [he]
    apply h.trans
    calc
      _ ≤ C*Δ^(N+1)*(Real.exp u)^(-3/2 : ℝ)/(1+Δ*|v|)^2 := by
        gcongr
        dsimp [C]
        linarith
      _ = _ := by rw [pow_succ];ring

end DirichletWeylBound.AdmissibleShortTransverseVariation
