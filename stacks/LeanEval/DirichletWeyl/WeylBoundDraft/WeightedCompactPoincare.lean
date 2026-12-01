module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.LaplacianProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedCompactPoincare
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen CompactPoincareLaplacian
open CompactQuotientGreen MobiusLaplacian LaplacianProduct MeasureTheory Complex Filter
open scoped Topology ContDiff ComplexConjugate

variable {q : ℕ}

def wterm (ρ : effectiveGamma0 q →* ℂ) (φ : ℂ → ℂ) (g : effectiveGamma0 q)
    (z : UpperHalfPlane) : ℂ := (ρ g)⁻¹ * term q φ g z

def wseries (ρ : effectiveGamma0 q →* ℂ) (φ : ℂ → ℂ) (z : UpperHalfPlane) : ℂ :=
  ∑' g, wterm ρ φ g z

def wchart (ρ : effectiveGamma0 q →* ℂ) (φ : ℂ → ℂ) (w : ℂ) : ℂ :=
  wseries ρ φ (UpperHalfPlane.ofComplex w)

theorem character_ne_zero (ρ : effectiveGamma0 q →* ℂ) (g : effectiveGamma0 q) : ρ g ≠ 0 := by
  intro h
  have hh := ρ.map_mul g g⁻¹
  simp [h] at hh

theorem wfinite_locally (ρ : effectiveGamma0 q →* ℂ) {φ : ℂ → ℂ}
    (hs : SeedSupport φ) (z : UpperHalfPlane) :
    ∃ s : Finset (effectiveGamma0 q), ∀ᶠ w in 𝓝 z, ∀ g ∉ s, wterm ρ φ g w = 0 := by
  obtain ⟨s, hs⟩ := finite_locally q hs z
  refine ⟨s, hs.mono ?_⟩
  intro w hw g hg
  simp only [wterm, hw g hg, mul_zero]

theorem wchart_finite_locally (ρ : effectiveGamma0 q →* ℂ) {φ : ℂ → ℂ}
    (hs : SeedSupport φ) {z : ℂ} (hz : z ∈ upper) :
    ∃ s : Finset (effectiveGamma0 q),
      ∀ᶠ w in 𝓝 z, ∀ g ∉ s, wterm ρ φ g (UpperHalfPlane.ofComplex w) = 0 := by
  obtain ⟨s, hs⟩ := wfinite_locally ρ hs (UpperHalfPlane.ofComplex z)
  exact ⟨s, (ofComplex_continuousAt hz).eventually hs⟩

theorem continuous_wseries (ρ : effectiveGamma0 q →* ℂ) {φ : ℂ → ℂ}
    (hs : SeedSupport φ) (hφ : Continuous φ) : Continuous (wseries ρ φ) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨s, hs⟩ := wfinite_locally ρ hs z
  have hc (g : effectiveGamma0 q) : Continuous (wterm ρ φ g) :=
    continuous_const.mul (continuous_term q hφ g)
  apply (continuous_finsetSum s (fun g _ => hc g)).continuousAt.congr_of_eventuallyEq
  filter_upwards [hs] with w hw
  exact tsum_eq_sum hw

theorem contDiffAt_wterm (ρ : effectiveGamma0 q →* ℂ) {φ : ℂ → ℂ} {k : WithTop ℕ∞}
    (hφ : ContDiff ℝ k φ) (g : effectiveGamma0 q) {z : ℂ} (hz : z ∈ upper) :
    ContDiffAt ℝ k (fun w => wterm ρ φ g (UpperHalfPlane.ofComplex w)) z :=
  contDiffAt_const.mul (contDiffAt_term q hφ g hz)

theorem contDiffOn_wchart (ρ : effectiveGamma0 q →* ℂ) {φ : ℂ → ℂ}
    (hs : SeedSupport φ) {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ) :
    ContDiffOn ℝ k (wchart ρ φ) upper := by
  intro z hz
  exact (LocallyFiniteDerivatives.contDiffAt_tsum
    (fun g => contDiffAt_wterm ρ hφ g hz) (wchart_finite_locally ρ hs hz)).contDiffWithinAt

theorem iteratedFDeriv_wchart (ρ : effectiveGamma0 q →* ℂ) {φ : ℂ → ℂ}
    (hs : SeedSupport φ) (n : ℕ) (hφ : ContDiff ℝ n φ) {z : ℂ} (hz : z ∈ upper) :
    iteratedFDeriv ℝ n (wchart ρ φ) z = ∑' g : effectiveGamma0 q,
      iteratedFDeriv ℝ n (fun w => wterm ρ φ g (UpperHalfPlane.ofComplex w)) z :=
  LocallyFiniteDerivatives.iteratedFDeriv_tsum n
    (fun g => contDiffAt_wterm ρ hφ g hz) (wchart_finite_locally ρ hs hz)

/-- The exact character factor survives reindexing the genuine full group sum. -/
theorem wseries_smul (ρ : effectiveGamma0 q →* ℂ) (φ : ℂ → ℂ)
    (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    wseries ρ φ (g • z) = ρ g * wseries ρ φ z := by
  have he (a : effectiveGamma0 q) : wterm ρ φ a (g • z) = ρ g * wterm ρ φ (a*g) z := by
    simp only [wterm, term, map_mul, mul_smul]
    field_simp [character_ne_zero ρ g, character_ne_zero ρ a]
  simp only [wseries, he, tsum_mul_left]
  congr 1
  exact (Equiv.mulRight g).tsum_eq (fun a => wterm ρ φ a z)

/-- The actual Laplacian commutes with each constant character coefficient. -/
theorem hypLap_wterm (ρ : effectiveGamma0 q →* ℂ) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (g : effectiveGamma0 q) {z : ℂ} (hz : z ∈ upper) :
    hypLap (fun w => wterm ρ φ g (UpperHalfPlane.ofComplex w)) z =
      wterm ρ (hypLap φ) g (UpperHalfPlane.ofComplex z) := by
  rw [show (fun w => wterm ρ φ g (UpperHalfPlane.ofComplex w)) =
    (fun w => (ρ g)⁻¹ * term q φ g (UpperHalfPlane.ofComplex w)) from rfl,
    hypLap_const_mul (contDiffAt_term q (hφ.of_le (by simp)) g hz), hypLap_term q hφ g hz]
  rfl

theorem hypLap_wchart (ρ : effectiveGamma0 q →* ℂ) {φ : ℂ → ℂ}
    (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ) {z : ℂ} (hz : z ∈ upper) :
    hypLap (wchart ρ φ) z = wchart ρ (hypLap φ) z := by
  obtain ⟨s, hloc⟩ := wchart_finite_locally ρ hs hz
  have he := LocallyFiniteDerivatives.tsum_eventually_eq_sum hloc
  rw [show wchart ρ φ = (fun w => ∑' g, wterm ρ φ g (UpperHalfPlane.ofComplex w)) from rfl,
    hypLap_congr he, hypLap_sum s _ (fun g _ => contDiffAt_wterm ρ (hφ.of_le (by simp)) g hz)]
  change (∑ g ∈ s, hypLap (fun w => wterm ρ φ g (UpperHalfPlane.ofComplex w)) z) =
    ∑' g, wterm ρ (hypLap φ) g (UpperHalfPlane.ofComplex z)
  simp_rw [hypLap_wterm ρ hφ _ hz]
  symm
  apply tsum_eq_sum
  intro g hg
  rw [← hypLap_wterm ρ hφ g hz]
  have he0 : (fun w => wterm ρ φ g (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝 z] fun _ => 0 :=
    hloc.mono (fun _ hw => hw g hg)
  rw [hypLap_congr he0, hypLap_zero]

theorem Delta_wseries (ρ : effectiveGamma0 q →* ℂ) {φ : ℂ → ℂ}
    (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ) (z : UpperHalfPlane) :
    Delta (wseries ρ φ) z = wseries ρ (hypLap φ) z := by
  simpa only [Delta, coord, wchart, UpperHalfPlane.ofComplex_apply] using! hypLap_wchart ρ hs hφ z.im_pos

end DirichletWeylBound.WeightedCompactPoincare
