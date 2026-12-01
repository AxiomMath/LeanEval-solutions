module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoordinatePrincipalRadial
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPrincipalAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.RapidVerticalPolynomialMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.PrincipalWeightRegularity
open ProductMellin AnisotropicHMellin AnisotropicPrincipalCoordinate

lemma continuous_weight (L : Fin 4 → ℝ) (F : Amplitude) (ρ : Fin 4 → ℝ)
    (hF : Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2)) :
    Continuous (fun p : Space×ℝ=>AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ p.1) p.2) := by
  have hre (p : Space×ℝ) (i : Fin 4) : (verticalLine ρ p.1 i).re=ρ i := by simp [verticalLine]
  have h := (continuous_const (y:=∏i,L i^(ρ i))).mul
    ((((continuous_const (y:=(1:ℝ))).add ((ProductMellinShift.continuous_verticalLine ρ).comp continuous_fst).norm).add continuous_snd.abs).pow 8)
  convert h.mul hF.norm using 1
  funext p
  simp only [AnisotropicPrincipalEnvelope.weight,hre,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Function.comp_apply]

lemma lower_radial {F : Space→ℂ} {m n : ℕ} (hmn : m≤n) {B : ℝ}
    (hb : ∀t,(1+‖t‖)^n*‖F t‖≤B) : ∀t,(1+‖t‖)^m*‖F t‖≤B := by
  intro t
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [norm_nonneg t] : 1≤1+‖t‖) hmn) (norm_nonneg _)).trans (hb t)

lemma weight_amplitude (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (hL : ∀i,0<L i)
    (r : ℝ) (F : Amplitude) (s : Fin 4 → ℂ) (y : ℝ) :
    AnisotropicPrincipalEnvelope.weight L (PhysicalPrincipalAmplitude.amplitude q L r F) s y=
      AnisotropicPrincipalEnvelope.weight L F s y := by
  simp only [AnisotropicPrincipalEnvelope.weight,PhysicalPrincipalAmplitude.norm_amplitude q L hL]

lemma integrable_weight (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (ρ : Fin 4 → ℝ) (y B : ℝ) (hB : 0≤B)
    (hF : Continuous (fun t : Space=>F (verticalLine ρ t) y))
    (hb : ∀t : Space,(1+‖t‖)^13*‖F (verticalLine ρ t) y‖≤B) :
    Integrable (fun t : Space=>AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ t) y) := by
  obtain ⟨C,hC,hm⟩ := RapidVerticalPolynomialMass.exists_bound ρ 8
  have hi := (hm _ hF.aestronglyMeasurable B hB hb).1
  let K := (∏i,L i^(ρ i))*(1+|y|)^8
  have hn (t : Space) : 0≤AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ t) y :=
    AnisotropicPrincipalEnvelope.weight_nonneg L hL F _ _
  have hc := continuous_weight L (fun s _=>F s y) ρ (hF.comp continuous_fst)
  apply (hi.const_mul K).mono' (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  filter_upwards [] with t
  change ‖AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ t) y‖≤_
  rw [Real.norm_of_nonneg (hn t)]
  have hg : 1+‖verticalLine ρ t‖+|y|≤(1+|y|)*(1+‖verticalLine ρ t‖) := by
    nlinarith [norm_nonneg (verticalLine ρ t),abs_nonneg y]
  have hre (i : Fin 4) : (verticalLine ρ t i).re=ρ i := by simp [verticalLine]
  unfold AnisotropicPrincipalEnvelope.weight
  simp only [hre]
  have hprod : 0≤∏i,L i^(ρ i) := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _)
  calc
    _ ≤ (∏i,L i^(ρ i))*((1+|y|)*(1+‖verticalLine ρ t‖))^8*‖F (verticalLine ρ t) y‖ := by gcongr
    _ = _ := by dsimp [K];rw [mul_pow];ring

end DirichletWeylBound.PrincipalWeightRegularity
