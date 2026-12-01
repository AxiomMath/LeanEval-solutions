module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLocalizedIntegralJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseDensityJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart AdmissibleShortTransverseTransform

/-- The exact logarithmic Mellin weight, including the reciprocal modulus square. -/
def weight (Ψ : Space → ℂ) (ρ : Fin 4 → ℝ) (z : Space) : ℂ :=
  CompactLogMellin.weighted (fun z => Ψ z*(Real.exp (2*z 3):ℂ)) ρ z

lemma contDiff_weight {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (ρ : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (weight Ψ ρ) := by
  have he : ContDiff ℝ ∞ (fun z : Space => (Real.exp (2*z 3):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (ProductMellin.contDiff_coordinate 3)).exp)
  exact CompactLogMellin.contDiff_weighted (hΨ.mul he) ρ

lemma compact_weight {Ψ : Space → ℂ} (hΨ : HasCompactSupport Ψ) (ρ : Fin 4 → ℝ) :
    HasCompactSupport (weight Ψ ρ) := CompactLogMellin.compact_weighted hΨ.mul_right ρ

lemma support_weight (Ψ : Space → ℂ) (ρ : Fin 4 → ℝ) : tsupport (weight Ψ ρ) ⊆ tsupport Ψ := by
  apply closure_mono
  intro z hz h0
  exact hz (by simp [weight,CompactLogMellin.weighted,h0])

lemma weighted_density_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (Ψ : Space → ℂ) (κ : ℝ → ℂ) (ρ : Fin 4 → ℝ)
    (c σ s T Δ b u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ) :
    CompactLogMellin.weighted (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) ρ=
      AdmissibleShortLocalizedIntegralJets.integrated χ j l m (weight Ψ ρ) κ c σ s T Δ b u r₁ r₂ y a := by
  funext z
  unfold CompactLogMellin.weighted density AdmissibleShortTransverseKernel.inner
    AdmissibleShortLocalizedIntegralJets.integrated AdmissibleShortLocalizedIntegralJets.joint
    AdmissibleShortLocalizedTransverseJets.localized AdmissibleShortTransversePhysicalJets.body weight
    CompactLogMellin.weighted
  simp only [Complex.real_smul]
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  ring

/-- Actual finite logarithmic derivative mass of the transverse density, uniform in y,
from the physical Gaussian and the true cutoff L1 mass. No density-jet premise is assumed. -/
theorem exists_mass_bound {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    (ρ : Fin 4 → ℝ) (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
      Function.support κ ⊆ Icc v₀ v₁ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (c σ s T Δ b u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ),
      0<c → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      (∀z∈tsupport Ψ,0≤u+z 3 ∧ scaled a z∈A) →
      (∫z : Space,‖iteratedFDeriv ℝ N
        (CompactLogMellin.weighted (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) ρ) z‖) ≤
        C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortLocalizedIntegralJets.exists_bound
    (contDiff_weight hΨ ρ) (compact_weight hΨc ρ) v₀ v₁ hA N j l m
  let L : ℝ := (volume (tsupport Ψ)).toReal
  have hL : 0≤L := ENNReal.toReal_nonneg
  refine ⟨C*(L+1),by positivity,?_⟩
  intro κ hκ hκc hκs q χ c σ s T Δ b u r₁ r₂ y a hc hσ hs hΔ hDT hbt hpar
  let f := CompactLogMellin.weighted (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) ρ
  have hf : ContDiff ℝ ∞ f := CompactLogMellin.contDiff_weighted
    (contDiff_density χ j l m hΨ hκ hκc hc hs hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ y a) ρ
  have hfc : HasCompactSupport f := CompactLogMellin.compact_weighted
    (compact_density χ j l m hΨc κ c σ s T Δ b u r₁ r₂ a y) ρ
  have hi : Integrable (fun z => ‖iteratedFDeriv ℝ N f z‖) :=
    ((hf.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hfc.iteratedFDeriv N)).norm
  have hpoint (z : Space) : ‖iteratedFDeriv ℝ N f z‖≤C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
    dsimp only [f]
    rw [weighted_density_eq]
    exact hb κ hκ hκc hκs χ c σ s T Δ b u r₁ r₂ y a hc hσ hs hΔ hDT hbt
      (fun z hz => hpar z (support_weight Ψ ρ hz)) z
  have hsupp : tsupport f⊆tsupport Ψ := by
    apply closure_mono
    intro z hz h0
    exact hz (by simp [f,CompactLogMellin.weighted,density,h0])
  have hzero (z : Space) (hz : z∉tsupport Ψ) : ‖iteratedFDeriv ℝ N f z‖=0 := by
    have he : iteratedFDeriv ℝ N f z=0 := by
      by_contra hn
      exact hz (hsupp (support_iteratedFDeriv_subset N hn))
    simp [he]
  change (∫z : Space,‖iteratedFDeriv ℝ N f z‖)≤_
  calc
    _ = ∫z in tsupport Ψ,‖iteratedFDeriv ℝ N f z‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫_z : Space in tsupport Ψ,C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const hΨc.measure_lt_top.ne)
        hΨc.measurableSet (fun z _ => hpoint z)
    _ = L*(C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖)) := by
      rw [setIntegral_const,smul_eq_mul]
      rfl
    _ ≤ _ := by
      have hk : 0≤∫v : ℝ,‖κ v‖ := integral_nonneg (fun _ => norm_nonneg _)
      have hp : 0≤Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by positivity
      have hh := mul_le_mul_of_nonneg_right (show L*C≤C*(L+1) by nlinarith) hp
      nlinarith [hh]

end DirichletWeylBound.AdmissibleShortTransverseDensityJets
