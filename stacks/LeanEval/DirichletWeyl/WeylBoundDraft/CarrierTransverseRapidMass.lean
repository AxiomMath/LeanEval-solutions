module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRapidSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.RapidVerticalMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.CarrierTransverseRapidMass
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- Actual vertical spectrum of a smooth compact logarithmic density is continuous. -/
lemma continuous_spectrum {g : Space → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (ρ : Fin 4 → ℝ) :
    Continuous (fun t : Space => CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)) := by
  have hi : Integrable (CompactLogMellin.weighted g ρ) :=
    (CompactLogMellin.contDiff_weighted hg ρ).continuous.integrable_of_hasCompactSupport
      (CompactLogMellin.compact_weighted hgc ρ)
  have hc : Continuous (𝓕 (CompactLogMellin.weighted g ρ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  simp_rw [CompactLogMellin.transform_verticalLine]
  convert hc.comp (continuous_const_smul ((2*Real.pi)⁻¹ : ℝ)) using 1
  rfl

/-- Degree-four weighted vertical mass of the literal compact off-annulus original packet.
This is a compact piece estimate, with no assertion yet about the full outside-core remainder. -/
theorem exists_bound {α β θ : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ)
    (M : ℝ) {B : ℝ} (hB : 0≤B) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (κ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    (hoff : ∀ w∈tsupport κ, |w|≤1/CarrierSlopeBounds.upper β ∨ 4/CarrierSlopeBounds.lower α≤|w|)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) (ρ : Fin 4 → ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀ Q T Δ σ b u r₁ r₂ x : ℝ, ∀ a : Fin 3 → ℝ,
    1≤Q → 1≤T → T≤Q → 1≤Δ → Δ^2≤T → 0≤u → 2*T≤Real.exp u →
    Q^θ≤T^2/Real.exp u → |x|≤B*Q^2 → σ^2=1 → |b|=T →
    (∀z∈tsupport Ψ, 0≤u+z 3 ∧ α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u ∧ scaled a z∈S) →
    Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform
      (original χ j l m Ψ (fun v => κ (v/(T/Real.exp u))) σ T Δ b u r₁ r₂ x a)
      (ProductMellin.verticalLine ρ t)‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform
      (original χ j l m Ψ (fun v => κ (v/(T/Real.exp u))) σ T Δ b u r₁ r₂ x a)
      (ProductMellin.verticalLine ρ t)‖)≤C*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
  obtain ⟨Cs,hCs,hspec⟩ := CarrierTransverseRapidSpectrum.exists_bound hα hβ hθ M 9 hB hS
    j l m κ hκ hs hoff hΨ hΨc ρ
  obtain ⟨Cm,hCm,hmass⟩ := RapidVerticalMass.exists_bound ρ
  refine ⟨Cm*Cs,mul_pos hCm hCs,?_⟩
  intro q χ Q T Δ σ b u r₁ r₂ x a hQ hT hTQ hΔ hDT hu hXT hU hx hσ hbt hpar
  have hR : 0<T/Real.exp u := div_pos (by linarith) (Real.exp_pos _)
  have hRh : T/Real.exp u≤1/2 := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have hg := CarrierTransverseRawJets.contDiff_original χ j l m hΨ
    (CarrierScaledCutoff.smooth hκ (T/Real.exp u)) (CarrierScaledCutoff.compact hs hR hRh)
    hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ x a
  have hgc := CarrierTransverseRawJets.compact_original χ j l m hΨc
    (fun v => κ (v/(T/Real.exp u))) σ T Δ b u r₁ r₂ x a
  obtain ⟨hi,hm⟩ := hmass _ (continuous_spectrum hg hgc ρ).aestronglyMeasurable
    (Cs*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M)) (by positivity)
    (hspec χ Q T Δ σ b u r₁ r₂ x a hQ hT hTQ hΔ hDT hu hXT hU hx hσ hbt hpar)
  exact ⟨hi,hm.trans_eq (by ring)⟩

end DirichletWeylBound.CarrierTransverseRapidMass
