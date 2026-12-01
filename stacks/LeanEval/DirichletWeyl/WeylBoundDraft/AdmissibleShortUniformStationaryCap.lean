module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseStationaryCap
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformVariation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortUniformStationaryCap
open AdmissibleShortTransverseGeometry GaussianTransverseChart
open AdmissibleShortTransverseVariation

open AdmissibleShortTransverseStationaryCap
/-- The true retained annulus gains R/sqrt(abs y) in every transverse jet.
All physical amplitude suprema and variations are proved from actual Gaussian jets. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    (v₀ v₁ W : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀α : P,∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
    ∀ B V : ℝ,0≤B → 0≤V → (∀v,‖κ v‖≤B) → Integrable (deriv κ) →
      (∫v : ℝ,‖deriv κ v‖)≤V →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (c σ s T Δ b u r₁ r₂ y r R : ℝ) (a : Fin 3 → ℝ),
      0<c → y≠0 → 0<r → r<R → R≤W → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      tsupport κ ⊆ Icc v₀ v₁ → Function.support κ ⊆ Icc (-R) (-r) ∪ Icc r R →
      (∀v∈tsupport κ,c≤CoshResidualPhase.shape v) →
      (∀z∈tsupport (F.value α),0≤u+z 3 ∧ scaled a z∈A) → ∀z : Space,
      ‖iteratedFDeriv ℝ N (AdmissibleShortLocalizedIntegralJets.integrated χ j l m (F.value α) κ c σ s T Δ b u r₁ r₂ y a) z‖ ≤
        C*(B*(1+ScaledVariationTransfer.kernelMass)+V)*Δ^N*(Real.exp u)^(-3/2 : ℝ)*R/Real.sqrt |y| := by
  obtain ⟨C,hC,hbound⟩ := AdmissibleShortUniformVariation.exists_bound F v₀ v₁ hA N j l m
  refine ⟨16*Real.cosh W*C,by positivity,?_⟩
  intro α
  have hG := F.smooth α
  have hGc := F.compact_value α
  intro κ hκ hκc B V hB hV hκb hiκ hvar q χ c σ s T Δ b u r₁ r₂ y r R a hc hy hr hrR hR1 hσ hs hΔ hDT hbt hκs hann hclip hpar z
  obtain ⟨hb,hi,hv⟩ := hbound α κ (hκ.of_le (by simp)) B V hB hκb hiκ hvar χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt hκs hpar z
  have hM : 0≤B*(C*Δ^N*(Real.exp u)^(-3/2 : ℝ)) := by positivity
  have hV' : 0≤(C*Δ^N*(Real.exp u)^(-3/2 : ℝ))*(B*ScaledVariationTransfer.kernelMass+V) := by
    have := ScaledVariationTransfer.kernelMass_nonneg
    positivity
  have hh := norm_jet_le χ N j l m hG hGc hκ hκc hc hs hΔ (by nlinarith) hbt.le
    σ u r₁ r₂ a z hy hr hrR hR1 hann hclip hM hV' hb hi hv
  exact hh.trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortUniformStationaryCap
