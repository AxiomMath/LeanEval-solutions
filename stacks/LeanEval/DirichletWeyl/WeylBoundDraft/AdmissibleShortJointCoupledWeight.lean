module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialJointCoupledWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCompactWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortJointCoupledWeight
open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open JointCoupledWeight AdmissibleShortCompactWeight
open CompactCoupledWeight (Cutoff measurable_spatial)
open scoped ContDiff Topology
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- A compact parameter cutoff makes the actual spectral derivative envelopes global. -/
theorem hasFTaylorSeries_localized {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    (T : ℝ) {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) {c : H → ℝ} {s : H → Space}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (hp : ∀ p, 0 < c p)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → PolynomialCoupledJets.JetsOn (Ici a) B)
    {ψ : H → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψK : HasCompactSupport ψ) :
    HasFTaylorSeriesUpTo ∞
      (fun p => ∫ t, (spectralFactor T Δ t) * ((ψ p : ℂ) * family φ χ d c s B t p))
      (fun p k => ∫ t, iteratedFDeriv ℝ k
        (fun z => (spectralFactor T Δ t) * ((ψ z : ℂ) * family φ χ d c s B t z)) p) := by
  let F := fun t p => (ψ p : ℂ) * family φ χ d c s B t p
  have hF (t : ℝ) : ContDiff ℝ ∞ (F t) :=
    (Complex.ofRealCLM.contDiff.comp hψ).mul (contDiff_family φ χ hd hc hs hp B hB t)
  have he : PolynomialCoupledJets.JetsOn (tsupport ψ) F := PolynomialParameterJets.mul
    (fun _ => Complex.ofRealCLM.contDiff.comp hψ) (contDiff_family φ χ hd hc hs hp B hB)
    (PolynomialCoupledJets.fixed hψK (Complex.ofRealCLM.contDiff.comp hψ))
    (PolynomialJointCoupledWeight.family_jets φ χ hd hc hs hp B hB hb hψK)
  have hall : PolynomialCoupledJets.JetsOn univ F := by
    intro n
    obtain ⟨C,A,hC,hbF⟩ := he n
    refine ⟨C,A,hC,?_⟩
    intro k hk t p _
    by_cases hpK : p ∈ tsupport ψ
    · exact hbF k hk t p hpK
    · have hz : iteratedFDeriv ℝ k (F t) p = 0 := by
        by_contra hn
        apply hpK
        apply closure_mono _ (support_iteratedFDeriv_subset k hn)
        intro z hz h0
        exact hz (by simp only [F,h0,Complex.ofReal_zero,zero_mul])
      rw [hz,norm_zero]
      positivity
  have hmeas (p : H) : StronglyMeasurable
      (fun t => (spectralFactor T Δ t) * F t p) := by
    apply Measurable.stronglyMeasurable
    exact (continuous_factor T Δ).measurable.mul
      (measurable_const.mul (measurable_spatial φ χ hd (hp p) B hm (s p)))
  have hG (t : ℝ) : ContDiff ℝ ∞ (fun p => (spectralFactor T Δ t) * F t p) :=
    contDiff_const.mul (hF t)
  apply JointSmoothIntegral.hasFTaylorSeries_integral_of_dominated_jets volume
    (fun t p => (spectralFactor T Δ t) * F t p) hG
  · intro k p
    exact (JointSmoothIntegral.stronglyMeasurable_iteratedFDeriv _ hmeas hG k p).aestronglyMeasurable
  · intro k
    obtain ⟨C,A,hC,hbF⟩ := hall k
    refine ⟨fun t => C*(‖spectralFactor T Δ t‖ * (1+|t|)^A),
      (integrable_envelope T hΔ A).const_mul C, ?_⟩
    intro t p
    change ‖iteratedFDeriv ℝ k ((spectralFactor T Δ t) • F t) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((hF t).of_le (by simp)).contDiffAt,
      norm_smul]
    calc
      _ ≤ ‖spectralFactor T Δ t‖ * (C*(1+|t|)^A) :=
        mul_le_mul_of_nonneg_left (hbF k le_rfl t p (mem_univ _)) (norm_nonneg _)
      _ = _ := by ring

/-- Smoothness in arbitrary finite-dimensional parameters comes from the localized derivative integrals. -/
theorem contDiff_integrated_comp {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    (T : ℝ) {Δ d : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) {c : H → ℝ} {s : H → Space}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (hp : ∀ p, 0 < c p)
    (B : ℝ → ℝ → ℂ) (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → PolynomialCoupledJets.JetsOn (Ici a) B) :
    ContDiff ℝ ∞ (fun p => integrated φ χ T Δ d (c p) B (s p)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let ψ : ContDiffBump p := ⟨1,2,by norm_num,by norm_num⟩
  have hj := hasFTaylorSeries_localized φ χ T hΔ hd hc hs hp B hB hm hb
    ψ.contDiff ψ.hasCompactSupport
  apply hj.contDiff.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ψ.eventuallyEq_one] with z hz
  simp only [hz,Pi.one_apply,Complex.ofReal_one,one_mul,family,integrated,integrand]

end DirichletWeylBound.AdmissibleShortJointCoupledWeight
