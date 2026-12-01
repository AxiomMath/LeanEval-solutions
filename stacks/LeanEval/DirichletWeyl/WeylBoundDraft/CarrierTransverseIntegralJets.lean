module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseAmplitudeJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactIntegralJet
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRemainder

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierTransverseIntegralJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart

def joint {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (G : Space → ℂ) (κ : ℝ → ℂ)
    (σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (p : Space×ℝ) : ℂ :=
  (κ p.2*ShortPacketIdentity.centerPhase (-1) b p.2)*
    CarrierTransverseAmplitudeJets.amplitude χ j l m G σ s T Δ b u r₁ r₂ x a p.2 p.1

def integrated {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (G : Space → ℂ) (κ : ℝ → ℂ)
    (σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (z : Space) : ℂ :=
  ∫v : ℝ,joint χ j l m G κ σ s T Δ b u r₁ r₂ x a (z,v)

lemma contDiff_joint {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (σ u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (joint χ j l m G κ σ s T Δ b u r₁ r₂ x a) := by
  have hp := CarrierTransverseAmplitudeJets.contDiff_joint χ j l m hG σ hs hΔ hDT hb u r₁ r₂ x a
  have hc : ContDiff ℝ ∞ (ShortPacketIdentity.centerPhase (-1) b) := by
    unfold ShortPacketIdentity.centerPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  exact ((hκ.comp contDiff_snd).mul (hc.comp contDiff_snd)).mul hp

lemma joint_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (G : Space → ℂ) (κ : ℝ → ℂ)
    (σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (p : Space×ℝ)
    (hp : p∉tsupport G×ˢtsupport κ) : joint χ j l m G κ σ s T Δ b u r₁ r₂ x a p=0 := by
  by_cases hz : p.1∈tsupport G
  · have hv : p.2∉tsupport κ := fun hv => hp ⟨hz,hv⟩
    simp [joint,image_eq_zero_of_notMem_tsupport hv]
  · simp [joint,CarrierTransverseAmplitudeJets.amplitude,AdmissibleShortLocalizedJointJets.localized,image_eq_zero_of_notMem_tsupport hz]

lemma support_integrated_subset {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (G : Space → ℂ) (κ : ℝ → ℂ) (σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) :
    Function.support (integrated χ j l m G κ σ s T Δ b u r₁ r₂ x a) ⊆ tsupport G := by
  intro z hz
  by_contra hn
  apply hz
  unfold integrated
  apply integral_eq_zero_of_ae
  filter_upwards [] with v
  exact joint_zero χ j l m G κ σ s T Δ b u r₁ r₂ x a (z,v) (fun h => hn h.1)

lemma contDiff_integrated {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) {s T Δ b : ℝ}
    (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (σ u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (integrated χ j l m G κ σ s T Δ b u r₁ r₂ x a) :=
  JointSmoothIntegral.contDiff_integral_uniform_support (volume : Measure ℝ)
    (contDiff_joint χ j l m hG hκ hs hΔ hDT hb σ u r₁ r₂ x a) hκc
    (fun z v hv => joint_zero χ j l m G κ σ s T Δ b u r₁ r₂ x a (z,v) (fun h => hv h.2))

/-- The actual compact residual-phase integral is smoothly differentiated under the integral.
All its transverse jets have only the explicit polynomial loss Δ^N(1+|x|)^N. -/
theorem exists_bound {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
      Function.support κ ⊆ Icc v₀ v₁ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      (∀z∈tsupport G,0≤u+z 3 ∧ scaled a z∈A) → ∀z : Space,
      ‖iteratedFDeriv ℝ N (integrated χ j l m G κ σ s T Δ b u r₁ r₂ x a) z‖ ≤
        C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
  obtain ⟨C,hC,hb⟩ := CarrierTransverseAmplitudeJets.exists_bound hG hGc v₀ v₁ hA 0 N j l m
  refine ⟨C,hC,?_⟩
  intro κ hκ hκc hκs q χ σ s T Δ b u r₁ r₂ x a hσ hs hΔ hDT hbt hpar z
  have hDT' : Δ≤T := by nlinarith
  have hJ := contDiff_joint χ j l m hG hκ hs hΔ hDT' hbt.le σ u r₁ r₂ x a
  have hmajor := ((hκ.continuous.integrable_of_hasCompactSupport (μ := volume) hκc).norm).const_mul
    (C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2 : ℝ))
  have hh := CompactIntegralJet.norm_le (volume : Measure ℝ) hJ hGc hκc
    (joint_zero χ j l m G κ σ s T Δ b u r₁ r₂ x a) N z hmajor (fun v => by
      have hf := (CarrierTransverseAmplitudeJets.contDiff_joint χ j l m hG σ hs hΔ hDT' hbt.le
        u r₁ r₂ x a).comp (contDiff_id.prodMk (contDiff_const (c := v)))
      have he := iteratedFDeriv_const_smul_apply' (x := z)
        (f := CarrierTransverseAmplitudeJets.amplitude χ j l m G σ s T Δ b u r₁ r₂ x a v)
        (a := κ v*ShortPacketIdentity.centerPhase (-1) b v)
        (hf.contDiffAt.of_le (by simp : (N:ℕ∞ω)≤∞))
      change iteratedFDeriv ℝ N (fun z => joint χ j l m G κ σ s T Δ b u r₁ r₂ x a (z,v)) z=_ at he
      have hcn : ‖ShortPacketIdentity.centerPhase (-1) b v‖=1 := by
        simp [ShortPacketIdentity.centerPhase,Complex.norm_exp]
      rw [he,norm_smul,norm_mul,hcn,mul_one]
      by_cases hv : κ v=0
      · simp [hv]
      · have h := hb χ σ s T Δ b u r₁ r₂ x a hσ hs hΔ hDT hbt hpar v (hκs hv) z
        simp only [pow_zero,div_one] at h
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left h (norm_nonneg (κ v)))
  change ‖iteratedFDeriv ℝ N (integrated χ j l m G κ σ s T Δ b u r₁ r₂ x a) z‖≤_ at hh
  exact hh.trans_eq (integral_const_mul _ _)

end DirichletWeylBound.CarrierTransverseIntegralJets
