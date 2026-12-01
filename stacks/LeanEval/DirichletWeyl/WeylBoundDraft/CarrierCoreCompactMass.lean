module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCoreSpectrumSmall
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierUniformCompactMassBridge

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierCoreCompactMass
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- Genuine arbitrary-Q-saving weighted vertical mass of the entire compact core complement,
uniform over the actual cutoff/dyadic logarithmic family. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    {α β θ d D δ : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ)
    (hd : 0<d) (hdlow : 2*CarrierSlopeBounds.upper β*d≤1) (hD : 1≤D)
    (hDhigh : 4≤CarrierSlopeBounds.lower α*D) (hδ : δ≤1/4) (M : ℝ)
    {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hs : Function.support ψ⊆Icc (-δ) δ)
    (ρ : Fin 4 → ℝ) {B : ℝ} (hB : 0≤B) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀Q T Δ σ b u r₁ r₂ x : ℝ,∀a : Fin 3 → ℝ,
    1≤Q → 1≤T → T≤Q → 1≤Δ → Δ^2≤T → d*(T/Real.exp u)≤1/2 → Q^θ≤T^2/Real.exp u →
    |x|≤B*Q^2 → σ^2=1 → |b|=T →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u ∧ scaled a z∈S) →
    Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform
      (original χ j l m (F.value p) (fun v => ψ v*(1-CarrierCorePartition.core d D (v/(T/Real.exp u)))) σ T Δ b u r₁ r₂ x a)
      (ProductMellin.verticalLine ρ t)‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform
      (original χ j l m (F.value p) (fun v => ψ v*(1-CarrierCorePartition.core d D (v/(T/Real.exp u)))) σ T Δ b u r₁ r₂ x a)
      (ProductMellin.verticalLine ρ t)‖)≤C*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
  obtain ⟨Cs,hCs,hsmall⟩ := CarrierCoreSpectrumSmall.exists_bound F hα hβ hθ hd hdlow hD hDhigh hδ (2*M+55) hS j l m ψ hψ hs ρ
  let I : ℝ := 3*(∫v : ℝ,‖ψ v‖)
  have hI : 0≤I := mul_nonneg (by norm_num) (integral_nonneg (fun _ => norm_nonneg _))
  obtain ⟨C,hC,hb⟩ := CarrierUniformCompactMassBridge.exists_bound F ρ hS M j l m hB hI hCs.le
  refine ⟨C,hC,?_⟩
  intro p q χ Q T Δ σ b u r₁ r₂ x a hQ hT hTQ hΔ hDT hRsmall hU hx hσ hbt hpar
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  let κ : ℝ → ℂ := fun v => ψ v*(1-CarrierCorePartition.core d D (v/(T/Real.exp u)))
  have hκ : ContDiff ℝ ∞ κ := hψ.mul (contDiff_const.sub ((CarrierCorePartition.smooth_core d D).comp (by fun_prop)))
  have hκc : HasCompactSupport κ := hψc.mul_right
  have hκI : (∫v : ℝ,‖κ v‖)≤I := by
    calc
      _ ≤ ∫v : ℝ,3*‖ψ v‖ := integral_mono
        (hκ.continuous.integrable_of_hasCompactSupport hκc).norm
        (((hψ.continuous.integrable_of_hasCompactSupport hψc).norm).const_mul 3) (fun v => by
          have hn := norm_sub_le (1:ℂ) (CarrierCorePartition.core d D (v/(T/Real.exp u)))
          norm_num at hn
          have hc := CarrierCorePartition.norm_core d D (v/(T/Real.exp u))
          dsimp [κ]
          rw [norm_mul]
          nlinarith [norm_nonneg (ψ v)])
      _ = I := integral_const_mul _ _
  exact hb p κ hκ hκc hκI χ Q σ T Δ b u r₁ r₂ x a hQ hT hTQ hΔ hDT
    ((Real.one_le_rpow hQ hθ.le).trans hU) hx hσ hbt
    (fun z hz => ⟨(hpar z hz).1,(hpar z hz).2.2.2⟩)
    (hsmall p χ Q T Δ σ b u r₁ r₂ x a hQ hT hΔ hDT hRsmall hU hσ hbt hpar)

end DirichletWeylBound.CarrierCoreCompactMass
