module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGlobalIntegralJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.CarrierExteriorIntegralJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseIntegralJets

/-- The literal fixed-radius exterior integral has arbitrary width decay in every genuine
logarithmic transverse derivative. The cutoff may have noncompact support. -/
theorem exists_bound {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → ∀L δ : ℝ,0≤L → 0<δ →
    (∀v,‖κ v‖≤L) → (∀v,|v|<δ → κ v=0) →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ),
    σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
    (∀z∈tsupport G,0≤u+z 3 ∧ scaled a z∈A) → ∀z : Space,
    ‖iteratedFDeriv ℝ N (integrated χ j l m G κ σ s T Δ b u r₁ r₂ x a) z‖≤
      C*L*(1+|x|)^N*(Real.exp u)^(-3/2:ℝ)/(Δ*δ)^M := by
  obtain ⟨C,hC,hb⟩ := CarrierGlobalAmplitudeJets.exists_bound hG hGc hA (M+2) N j l m
  let I : ℝ := ∫v : ℝ,CarrierExteriorWeights.base v
  have hI : 0≤I := integral_nonneg (fun v => by dsimp [CarrierExteriorWeights.base];positivity)
  refine ⟨C*(I+1),by positivity,?_⟩
  intro κ hκ L δ hL hδ hκb hκz q χ σ s T Δ b u r₁ r₂ x a hσ hs hΔ hDT hbt hpar z
  have hDT' : Δ≤T := by nlinarith
  have hJ := contDiff_joint χ j l m hG hκ hs hΔ hDT' hbt.le σ u r₁ r₂ x a
  have hreg := CarrierGlobalIntegralJets.regularity χ j l m hG hGc hκ hL hκb hA
    σ s T Δ b u r₁ r₂ x a hσ hs hΔ hDT hbt hpar
  let B : ℝ := C*(1+|x|)^N*(Real.exp u)^(-3/2:ℝ)*(L/(Δ*δ)^M)
  have hB : 0≤B := by dsimp [B];positivity
  have hp (v : ℝ) :
      ‖iteratedFDeriv ℝ N (fun y => joint χ j l m G κ σ s T Δ b u r₁ r₂ x a (y,v)) z‖≤
      B*CarrierExteriorWeights.base v := by
    rw [CarrierGlobalIntegralJets.norm_partial χ j l m hG κ σ hs hΔ hDT' hbt.le u r₁ r₂ x a N v z]
    have hh := hb χ σ s T Δ b u r₁ r₂ x a hσ hs hΔ hDT hbt hpar v z
    calc
      _ ≤ ‖κ v‖*(C*(1+|x|)^N*(Real.exp u)^(-3/2:ℝ)/(1+Δ*|v|)^(M+2)) :=
        mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = (C*(1+|x|)^N*(Real.exp u)^(-3/2:ℝ))*(‖κ v‖/(1+Δ*|v|)^(M+2)) := by ring
      _ ≤ (C*(1+|x|)^N*(Real.exp u)^(-3/2:ℝ))*((L/(Δ*δ)^M)*CarrierExteriorWeights.base v) :=
        mul_le_mul_of_nonneg_left (CarrierExteriorWeights.cutoff_bound hL hΔ hδ hκb hκz M v) (by positivity)
      _ = _ := by dsimp [B];ring
  have hmeas : AEStronglyMeasurable (fun v => iteratedFDeriv ℝ N
      (fun y => joint χ j l m G κ σ s T Δ b u r₁ r₂ x a (y,v)) z) :=
    ((JointSmoothIntegral.contDiff_partial_jets hJ N).continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hmajor := CarrierExteriorWeights.integrable_base.const_mul B
  have hi := hmajor.mono' hmeas (Eventually.of_forall hp)
  rw [hreg.2 N z]
  calc
    _ ≤ ∫v : ℝ,‖iteratedFDeriv ℝ N (fun y => joint χ j l m G κ σ s T Δ b u r₁ r₂ x a (y,v)) z‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫v : ℝ,B*CarrierExteriorWeights.base v := integral_mono hi.norm hmajor hp
    _ = B*I := integral_const_mul _ _
    _ ≤ B*(I+1) := by gcongr;linarith
    _ = _ := by dsimp [B];ring

end DirichletWeylBound.CarrierExteriorIntegralJets
