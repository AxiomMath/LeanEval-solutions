module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCappedFixedCoreFEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRapidMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierCappedCoreFMass
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierCoreScalarCutoff
open AdmissibleShortTransverseTransform

/-- Actual degree-four transverse F mass for every scalar frequency, preserving the true
scalar-frequency tail and the original complex normalization. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    {H : ℝ} (hH : 0<H)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    {lo hi : ℝ} (hlo : 0<lo) (hhi : 0<hi)
    (hδ : δ≤1) (hψs : Function.support ψ⊆Icc (-δ) δ)
    (ρ : Fin 4 → ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ),
    ∀σ T Δ b u r₁ r₂ : ℝ,∀a : Fin 3 → ℝ,
    0<T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → T/Real.exp u≤H → 1≤T^2/Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈S) → ∀y : ℝ,
    Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*‖transform χ j l m (F.value p) (physical ψ d D (T/Real.exp u)) (ResidualScalarCutoff.cutoff d (2*D) lo hi) amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*‖transform χ j l m (F.value p) (physical ψ d D (T/Real.exp u)) (ResidualScalarCutoff.cutoff d (2*D) lo hi) amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖)≤
      (C*‖amp‖*Δ^9*(Real.exp u)^(-3/2:ℝ)/T)/(1+|y|/(1+2*Real.pi*(T^2/Real.exp u)))^4 := by
  obtain ⟨Ce,hCe,he⟩ := CarrierCappedFixedCoreFEnvelope.exists_bound F hH hψ hd hdD hlo hhi hδ hψs ρ hS 9 j l m
  obtain ⟨Cm,hCm,hm⟩ := RapidVerticalMass.exists_bound ρ
  refine ⟨Cm*Ce,by positivity,?_⟩
  intro p q χ amp σ T Δ b u r₁ r₂ a hT hΔ hDT hσ hbt hR hU hpar y
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs
  have hk := smooth hψ d D (T/Real.exp u)
  have hkc : HasCompactSupport (physical ψ d D (T/Real.exp u)) := hψc.mul_right
  have hg := contDiff_density χ j l m (F.smooth p) hk hkc
    (by positivity : 0<(d*(T/Real.exp u))^2/Real.cosh 1^2)
    (by norm_num : (-1:ℝ)^2=1) hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ y a
  have hgc := compact_density χ j l m (F.compact_value p) (physical ψ d D (T/Real.exp u))
    ((d*(T/Real.exp u))^2/Real.cosh 1^2) σ (-1) T Δ b u r₁ r₂ a y
  have hc := (CarrierTransverseRapidMass.continuous_spectrum hg hgc ρ).const_mul
    (amp*ShortExponentialMultiplier.kernel (ResidualScalarCutoff.cutoff d (2*D) lo hi)
      (2*Real.pi*σ*(T^2/Real.exp u)) y)
  obtain ⟨hi,hiB⟩ := hm _ hc.aestronglyMeasurable
    ((Ce*‖amp‖*Δ^9*(Real.exp u)^(-3/2:ℝ)/T)/(1+|y|/(1+2*Real.pi*(T^2/Real.exp u)))^4)
    (by positivity) (fun t => he p χ amp σ T Δ b u r₁ r₂ a hT hΔ hDT hσ hbt hR hU hpar t y)
  exact ⟨hi,hiB.trans_eq (by ring)⟩

end DirichletWeylBound.CarrierCappedCoreFMass
