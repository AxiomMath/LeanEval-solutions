module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierUniformCompactSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRapidMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierExteriorQScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierUniformCompactMassBridge
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- Actual finite physical jets upgrade an independently proved small zeroth spectrum to
weighted mass. The extra Q accounts explicitly for a compact cutoff whose L1 mass need not scale
with T/X. The zeroth hypothesis is discharged by the genuine low and dyadic high estimates. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    (ρ : Fin 4 → ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S)
    (M : ℝ) (j l m : ℕ) {B I Cs : ℝ} (hB : 0≤B) (hI : 0≤I) (hCs : 0≤Cs) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
    (∫v : ℝ,‖κ v‖)≤I →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),∀Q σ T Δ b u r₁ r₂ x : ℝ,∀a : Fin 3 → ℝ,
    1≤Q → 1≤T → T≤Q → 1≤Δ → Δ^2≤T → 1≤T^2/Real.exp u → |x|≤B*Q^2 → σ^2=1 → |b|=T →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈S) →
    (∀t : Space,‖CompactLogMellin.transform (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a)
      (ProductMellin.verticalLine ρ t)‖≤Cs*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-(2*M+55))) →
    Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform
      (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) (ProductMellin.verticalLine ρ t)‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform
      (original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) (ProductMellin.verticalLine ρ t)‖)≤
      C*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
  obtain ⟨Ch,hCh,hlarge⟩ := CarrierUniformCompactSpectrum.exists_bound F ρ hS 18 j l m
  obtain ⟨Cm,hCm,hmass⟩ := RapidVerticalMass.exists_bound ρ
  let D : ℝ := Cs+Ch*I*(B+1)^18+1
  have hD : 0<D := by dsimp [D];positivity
  have hCsD : Cs≤D := by dsimp [D];nlinarith [show 0≤Ch*I*(B+1)^18 by positivity]
  have hChD : Ch*I*(B+1)^18≤D := by dsimp [D];linarith
  refine ⟨Cm*D,by positivity,?_⟩
  intro p κ hκ hκc hκI q χ Q σ T Δ b u r₁ r₂ x a hQ hT hTQ hΔ hDT hU hx hσ hbt hpar hsmall
  have hΨ := F.smooth p
  have hΨc := F.compact_value p
  have hQ0 : 0<Q := by linarith
  have hT0 : 0<T := by linarith
  have hR : 0<T/Real.exp u := by positivity
  let A : ℝ := (Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)
  have hA : 0<A := by dsimp [A];positivity
  let g := original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a
  have hQscale : 1≤(T/Real.exp u)*Q := by
    have hh := CarrierExteriorQScale.natural_scale hQ0 hT0 (Real.exp_pos u) hTQ hU
    rw [Real.rpow_neg_one] at hh
    exact (inv_le_iff_one_le_mul₀ hQ0).mp hh
  have hspec (t : Space) : (1+‖t‖)^9*‖CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)‖≤
      (D*A)*Q^(-M) := by
    have hlo : ‖CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)‖≤(D*A)*Q^(-(2*M+55)) :=
      (hsmall t).trans (by
        calc
          _ ≤ D*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-(2*M+55)) := by gcongr
          _ = _ := by dsimp [A];ring)
    have hhi : (1+‖t‖)^(2*9)*‖CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)‖≤(D*A)*Q^(55:ℝ) := by
      have hh := hlarge p κ hκ hκc χ σ T Δ b u r₁ r₂ x a hσ hΔ hDT hbt hpar t
      have hp := CarrierSpectrumScale.polynomial hQ (by linarith : 0≤Δ) (by nlinarith : Δ≤Q) hB hx 18
      apply hh.trans
      calc
        _ ≤ Ch*((B+1)^18*Q^54)*(Real.exp u)^(-3/2:ℝ)*I := by gcongr
        _ ≤ (Ch*((B+1)^18*Q^54)*(Real.exp u)^(-3/2:ℝ)*I)*((T/Real.exp u)*Q) :=
          le_mul_of_one_le_right (by positivity) hQscale
        _ = (Ch*I*(B+1)^18)*A*Q^(55:ℝ) := by
          dsimp only [A]
          rw [show Q^(55:ℝ)=Q^54*Q by rw [show (55:ℝ)=(55:ℕ) by norm_num,Real.rpow_natCast,pow_succ]]
          ac_rfl
        _ ≤ _ := by gcongr
    exact RapidFourierInterpolation.radial_bound hQ0 (norm_nonneg t) (norm_nonneg _) (by positivity : 0≤D*A) 9 hlo hhi
  have hg := CarrierTransverseRawJets.contDiff_original χ j l m hΨ hκ hκc hΔ
    (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ x a
  have hgc := CarrierTransverseRawJets.compact_original χ j l m hΨc κ σ T Δ b u r₁ r₂ x a
  obtain ⟨hi,hm⟩ := hmass _ (CarrierTransverseRapidMass.continuous_spectrum hg hgc ρ).aestronglyMeasurable
    ((D*A)*Q^(-M)) (by positivity) hspec
  exact ⟨hi,hm.trans_eq (by dsimp [A];ring)⟩

end DirichletWeylBound.CarrierUniformCompactMassBridge
