module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseDensityJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformIntegralJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformLogProfileOperations

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortUniformDensityJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart AdmissibleShortTransverseTransform

open AdmissibleShortTransverseDensityJets
/-- Actual finite logarithmic derivative mass of the transverse density, uniform in y,
from the physical Gaussian and the true cutoff L1 mass. No density-jet premise is assumed. -/
theorem exists_mass_bound {P : Type*} (F : UniformLogProfileFamily P)
    (ρ : Fin 4 → ℝ) (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀α : P,∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
      Function.support κ ⊆ Icc v₀ v₁ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (c σ s T Δ b u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ),
      0<c → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      (∀z∈tsupport (F.value α),0≤u+z 3 ∧ scaled a z∈A) →
      (∫z : Space,‖iteratedFDeriv ℝ N
        (CompactLogMellin.weighted (density χ j l m (F.value α) κ c σ s T Δ b u r₁ r₂ a y) ρ) z‖) ≤
        C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortUniformIntegralJets.exists_bound (UniformLogProfileOperations.mellinWeight F ρ) v₀ v₁ hA N j l m
  let L : ℝ := (volume F.supportSet).toReal
  have hL : 0≤L := ENNReal.toReal_nonneg
  refine ⟨C*(L+1),by positivity,?_⟩
  intro α
  have hΨ := F.smooth α
  have hΨc := F.compact_value α
  intro κ hκ hκc hκs q χ c σ s T Δ b u r₁ r₂ y a hc hσ hs hΔ hDT hbt hpar
  let f := CompactLogMellin.weighted (density χ j l m (F.value α) κ c σ s T Δ b u r₁ r₂ a y) ρ
  have hf : ContDiff ℝ ∞ f := CompactLogMellin.contDiff_weighted
    (contDiff_density χ j l m hΨ hκ hκc hc hs hΔ (by nlinarith : Δ≤T) hbt.le σ u r₁ r₂ y a) ρ
  have hfc : HasCompactSupport f := CompactLogMellin.compact_weighted
    (compact_density χ j l m hΨc κ c σ s T Δ b u r₁ r₂ a y) ρ
  have hi : Integrable (fun z => ‖iteratedFDeriv ℝ N f z‖) :=
    ((hf.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport (hfc.iteratedFDeriv N)).norm
  have hpoint (z : Space) : ‖iteratedFDeriv ℝ N f z‖≤C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
    dsimp only [f]
    rw [weighted_density_eq]
    have hh := hb α κ hκ hκc hκs χ c σ s T Δ b u r₁ r₂ y a hc hσ hs hΔ hDT hbt
      (fun z hz => hpar z (support_weight (F.value α) ρ
        (by simpa only [UniformLogProfileOperations.mellinWeight_value] using hz))) z
    simpa only [UniformLogProfileOperations.mellinWeight_value] using hh
  have hsupp : tsupport f⊆tsupport (F.value α) := by
    apply closure_mono
    intro z hz h0
    exact hz (by simp [f,CompactLogMellin.weighted,density,h0])
  have hzero (z : Space) (hz : z∉F.supportSet) : ‖iteratedFDeriv ℝ N f z‖=0 := by
    have he : iteratedFDeriv ℝ N f z=0 := by
      by_contra hn
      exact hz (F.support α (hsupp (support_iteratedFDeriv_subset N hn)))
    simp [he]
  change (∫z : Space,‖iteratedFDeriv ℝ N f z‖)≤_
  calc
    _ = ∫z in F.supportSet,‖iteratedFDeriv ℝ N f z‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫_z : Space in F.supportSet,C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) :=
      setIntegral_mono_on hi.integrableOn (integrableOn_const F.compact.measure_lt_top.ne)
        F.compact.measurableSet (fun z _ => hpoint z)
    _ = L*(C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖)) := by
      rw [setIntegral_const,smul_eq_mul]
      rfl
    _ ≤ _ := by
      have hk : 0≤∫v : ℝ,‖κ v‖ := integral_nonneg (fun _ => norm_nonneg _)
      have hp : 0≤Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by positivity
      have hh := mul_le_mul_of_nonneg_right (show L*C≤C*(L+1) by nlinarith) hp
      nlinarith [hh]

end DirichletWeylBound.AdmissibleShortUniformDensityJets
