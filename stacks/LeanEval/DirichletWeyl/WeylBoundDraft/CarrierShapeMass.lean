module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShapeSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRapidMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierShapeMass
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- Genuine degree-four vertical Mellin mass retaining the supported residual phase size.
This applies to the full central cutoff, including v=0, without positive scalar eta. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    (ρ : Fin 4→ℝ){A : Set (Fin 3→ℝ)}(hA : IsCompact A)(j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀κ : ℝ→ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
    ∀ {q : ℕ}(χ : DirichletCharacter ℂ q)(σ T Δ b u r₁ r₂ x : ℝ)(a : Fin 3→ℝ)(W : ℝ),
    0≤W → (∀v∈Function.support κ,|x| *CoshResidualPhase.shape v≤W) →
    σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈A) →
    Integrable (fun t : Space=>(1+‖ProductMellin.verticalLine ρ t‖)^4*
      ‖CompactLogMellin.transform (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a)
        (ProductMellin.verticalLine ρ t)‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*
      ‖CompactLogMellin.transform (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a)
        (ProductMellin.verticalLine ρ t)‖)≤
      C*(1+W)^9*(Real.exp u)^(-3/2:ℝ)*(∫v : ℝ,‖κ v‖) := by
  obtain ⟨C,hC,hb⟩ := CarrierShapeSpectrum.exists_bound F ρ hA 9 j l m
  obtain ⟨D,hD,hd⟩ := RapidVerticalMass.exists_bound ρ
  refine ⟨D*C,by positivity,?_⟩
  intro p κ hκ hκc q χ σ T Δ b u r₁ r₂ x a W hW hphase hσ hΔ hDT hbt hpar
  have hg := CarrierTransverseRawJets.contDiff_original χ j l m (F.smooth p) hκ hκc hΔ
    (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ x a
  have hgc := CarrierTransverseRawJets.compact_original χ j l m (F.compact_value p) κ σ T Δ b u r₁ r₂ x a
  have hmass : 0≤∫v : ℝ,‖κ v‖ := integral_nonneg (fun _=>norm_nonneg _)
  obtain ⟨hi,hm⟩ := hd _ (CarrierTransverseRapidMass.continuous_spectrum hg hgc ρ).aestronglyMeasurable
    (C*(1+W)^9*(Real.exp u)^(-3/2:ℝ)*(∫v : ℝ,‖κ v‖)) (by positivity)
    (hb p κ hκ hκc χ σ T Δ b u r₁ r₂ x a W hW hphase hσ hΔ hDT hbt hpar)
  exact ⟨hi,hm.trans_eq (by ring)⟩

end DirichletWeylBound.CarrierShapeMass
