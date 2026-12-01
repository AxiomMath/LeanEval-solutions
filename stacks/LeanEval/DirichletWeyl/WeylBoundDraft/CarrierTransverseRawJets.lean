module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseIntegralJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseDensityJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierTransverseRawJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart AdmissibleShortTransverseTransform

open AdmissibleShortTransverseDensityJets CarrierTransverseRemainder

/-- Exact logarithmic weight of the original eta=1 packet, with its Jacobian unchanged. -/
lemma weighted_original_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (Ψ : Space → ℂ) (κ : ℝ → ℂ) (ρ : Fin 4 → ℝ)
    (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) :
    CompactLogMellin.weighted (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) ρ=
      CarrierTransverseIntegralJets.integrated χ j l m (weight Ψ ρ) κ σ (-1) T Δ b u r₁ r₂ x a := by
  funext z
  unfold CompactLogMellin.weighted
  rw [original_eq]
  unfold CarrierTransverseIntegralJets.integrated CarrierTransverseIntegralJets.joint
    CarrierTransverseAmplitudeJets.amplitude CarrierTransversePhaseJets.phase
    AdmissibleShortLocalizedJointJets.localized AdmissibleShortTransverseJointJets.body weight
    CompactLogMellin.weighted integrand
  simp only [Complex.real_smul]
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  ring

lemma contDiff_original {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) {T Δ b : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (σ u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) := by
  have hf := CarrierTransverseIntegralJets.contDiff_integrated χ j l m (contDiff_weight hΨ (fun _ => 0))
    hκ hκc (by norm_num : (-1:ℝ)^2=1) hΔ hDT hb σ u r₁ r₂ x a
  rw [←weighted_original_eq] at hf
  have he : CompactLogMellin.weighted (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) (fun _ => 0)=
      original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a := by
    funext z
    simp [CompactLogMellin.weighted]
  rw [he] at hf
  exact hf

lemma compact_original {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨc : HasCompactSupport Ψ) (κ : ℝ → ℂ)
    (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) :
    HasCompactSupport (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) := by
  apply HasCompactSupport.of_support_subset_isCompact hΨc
  intro z hz
  by_contra hn
  apply hz
  rw [original_eq,image_eq_zero_of_notMem_tsupport hn,zero_mul,zero_mul]

/-- Actual finite logarithmic derivative mass of the original residual-phase raw packet,
with explicit polynomial x/Delta loss and true cutoff L1 mass. No density-jet premise is assumed. -/
theorem exists_mass_bound {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (ρ : Fin 4 → ℝ) (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
      Function.support κ ⊆ Icc v₀ v₁ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      (∀z∈tsupport Ψ,0≤u+z 3 ∧ scaled a z∈A) →
      (∫z : Space,‖iteratedFDeriv ℝ N
        (CompactLogMellin.weighted (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) ρ) z‖) ≤
        C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
  obtain ⟨C,hC,hb⟩ := CarrierTransverseIntegralJets.exists_bound
    (contDiff_weight hΨ ρ) (compact_weight hΨc ρ) v₀ v₁ hA N j l m
  let L : ℝ := (volume (tsupport Ψ)).toReal
  have hL : 0≤L := ENNReal.toReal_nonneg
  refine ⟨C*(L+1),by positivity,?_⟩
  intro κ hκ hκc hκs q χ σ T Δ b u r₁ r₂ x a hσ hΔ hDT hbt hpar
  let f := CompactLogMellin.weighted (original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a) ρ
  have hf : ContDiff ℝ ∞ f := CompactLogMellin.contDiff_weighted
    (contDiff_original χ j l m hΨ hκ hκc hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ x a) ρ
  have hfc : HasCompactSupport f := CompactLogMellin.compact_weighted
    (compact_original χ j l m hΨc κ σ T Δ b u r₁ r₂ x a) ρ
  have hi : Integrable (fun z => ‖iteratedFDeriv ℝ N f z‖) :=
    ((hf.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hfc.iteratedFDeriv N)).norm
  have hpoint (z : Space) : ‖iteratedFDeriv ℝ N f z‖≤C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
    dsimp only [f]
    rw [weighted_original_eq]
    exact hb κ hκ hκc hκs χ σ (-1) T Δ b u r₁ r₂ x a hσ (by norm_num) hΔ hDT hbt
      (fun z hz => hpar z (support_weight Ψ ρ hz)) z
  have hsupp : tsupport f⊆tsupport Ψ := by
    apply closure_mono
    intro z hz h0
    exact hz (by simp [f,CompactLogMellin.weighted,original_eq,h0])
  have hzero (z : Space) (hz : z∉tsupport Ψ) : ‖iteratedFDeriv ℝ N f z‖=0 := by
    have he : iteratedFDeriv ℝ N f z=0 := by
      by_contra hn
      exact hz (hsupp (support_iteratedFDeriv_subset N hn))
    simp [he]
  change (∫z : Space,‖iteratedFDeriv ℝ N f z‖)≤_
  calc
    _ = ∫z in tsupport Ψ,‖iteratedFDeriv ℝ N f z‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫_z : Space in tsupport Ψ,C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const hΨc.measure_lt_top.ne)
        hΨc.measurableSet (fun z _ => hpoint z)
    _ = L*(C*(Δ*(1+|x|))^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖)) := by
      rw [setIntegral_const,smul_eq_mul]
      rfl
    _ ≤ _ := by
      have hk : 0≤∫v : ℝ,‖κ v‖ := integral_nonneg (fun _ => norm_nonneg _)
      have hp : 0≤(Δ*(1+|x|))^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by positivity
      have hh := mul_le_mul_of_nonneg_right (show L*C≤C*(L+1) by nlinarith) hp
      nlinarith [hh]

end DirichletWeylBound.CarrierTransverseRawJets
