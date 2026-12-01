module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGlobalAmplitudeJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseIntegralJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.DominatedIntegralJet
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierExteriorWeights

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.CarrierGlobalIntegralJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseIntegralJets

lemma norm_partial {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (κ : ℝ → ℂ) (σ : ℝ) {s T Δ b : ℝ}
    (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (N : ℕ) (v : ℝ) (z : Space) :
    ‖iteratedFDeriv ℝ N (fun y => joint χ j l m G κ σ s T Δ b u r₁ r₂ x a (y,v)) z‖=
      ‖κ v‖*‖iteratedFDeriv ℝ N (CarrierTransverseAmplitudeJets.amplitude χ j l m G σ s T Δ b u r₁ r₂ x a v) z‖ := by
  have hf := (CarrierTransverseAmplitudeJets.contDiff_joint χ j l m hG σ hs hΔ hDT hb u r₁ r₂ x a).comp
    (contDiff_id.prodMk (contDiff_const (c:=v)))
  have he := iteratedFDeriv_const_smul_apply' (x:=z)
    (f:=CarrierTransverseAmplitudeJets.amplitude χ j l m G σ s T Δ b u r₁ r₂ x a v)
    (a:=κ v*ShortPacketIdentity.centerPhase (-1) b v) (hf.contDiffAt.of_le (by simp : (N:ℕ∞ω)≤∞))
  change iteratedFDeriv ℝ N (fun y => joint χ j l m G κ σ s T Δ b u r₁ r₂ x a (y,v)) z=_ at he
  have hc : ‖ShortPacketIdentity.centerPhase (-1) b v‖=1 := by
    simp [ShortPacketIdentity.centerPhase,Complex.norm_exp]
  rw [he,norm_smul,norm_mul,hc,mul_one]

/-- Whole-v Gaussian decay gives genuine dominated partial derivatives for any fixed bounded
smooth physical cutoff, even when it has noncompact support. -/
theorem regularity {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) {L : ℝ} (hL : 0≤L) (hκb : ∀v,‖κ v‖≤L)
    {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ)
    (hσ : σ^2=1) (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hbt : |b|=T)
    (hpar : ∀z∈tsupport G,0≤u+z 3 ∧ scaled a z∈A) :
    ContDiff ℝ ∞ (integrated χ j l m G κ σ s T Δ b u r₁ r₂ x a) ∧
    ∀N z,iteratedFDeriv ℝ N (integrated χ j l m G κ σ s T Δ b u r₁ r₂ x a) z=
      ∫v : ℝ,iteratedFDeriv ℝ N (fun y => joint χ j l m G κ σ s T Δ b u r₁ r₂ x a (y,v)) z := by
  let F : ℝ → Space → ℂ := fun v z => joint χ j l m G κ σ s T Δ b u r₁ r₂ x a (z,v)
  have hDT' : Δ≤T := by nlinarith
  have hJ := contDiff_joint χ j l m hG hκ hs hΔ hDT' hbt.le σ u r₁ r₂ x a
  have hF (v : ℝ) : ContDiff ℝ ∞ (F v) := hJ.comp (contDiff_id.prodMk contDiff_const)
  have hm (k : ℕ) (z : Space) : AEStronglyMeasurable (fun v => iteratedFDeriv ℝ k (F v) z) :=
    ((JointSmoothIntegral.contDiff_partial_jets hJ k).continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound (k : ℕ) : ∃g : ℝ → ℝ,Integrable g ∧ ∀v z,‖iteratedFDeriv ℝ k (F v) z‖≤g v := by
    obtain ⟨C,hC,hb⟩ := CarrierGlobalAmplitudeJets.exists_bound hG hGc hA 2 k j l m
    let B := L*C*(1+|x|)^k*(Real.exp u)^(-3/2:ℝ)
    refine ⟨fun v => B*CarrierExteriorWeights.base v,CarrierExteriorWeights.integrable_base.const_mul B,?_⟩
    intro v z
    dsimp only [F]
    rw [norm_partial χ j l m hG κ σ hs hΔ hDT' hbt.le u r₁ r₂ x a k v z]
    have hh := hb χ σ s T Δ b u r₁ r₂ x a hσ hs hΔ hDT hbt hpar v z
    have hg : (1+|v|)^2≤(1+Δ*|v|)^2 := by gcongr; nlinarith [abs_nonneg v]
    calc
      _ ≤ L*(C*(1+|x|)^k*(Real.exp u)^(-3/2:ℝ)/(1+Δ*|v|)^2) :=
        mul_le_mul (hκb v) hh (norm_nonneg _) hL
      _ ≤ L*(C*(1+|x|)^k*(Real.exp u)^(-3/2:ℝ)/(1+|v|)^2) := by gcongr
      _ = B*CarrierExteriorWeights.base v := by dsimp [B,CarrierExteriorWeights.base];ring
  exact ⟨DominatedIntegralJet.contDiff_integral F hF hm hbound,
    fun N z => DominatedIntegralJet.jet_eq F hF hm hbound N z⟩

end DirichletWeylBound.CarrierGlobalIntegralJets
