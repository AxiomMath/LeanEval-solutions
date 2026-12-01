module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCompactCurve
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticCompactPairHolomorphy
open Complex MeasureTheory Set PoincareUnfolding EisensteinContinuation
open EisensteinCriticalDomain EisensteinRegularizedContinuation EisensteinCoefficientUniform
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
  (τ : UpperHalfPlane → UpperHalfPlane) (hτ : Continuous τ)
  (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
  (hs : Function.support φ ⊆ Icc a b)

/-- Actual compact pairing after a fixed geometric transport. -/
def pair (s : ℂ) : ℂ := ∫ z in cuspStrip,
  conj (PoincareSeries.seed n φ z) * continuedE χ s ((τ z).re, (τ z).im)

/-- The same original pairing with its actual Eisenstein pole removed. -/
def regularizedPair (s : ℂ) : ℂ := ∫ z in cuspStrip,
  conj (PoincareSeries.seed n φ z) * regularizedE χ s ((τ z).re, (τ z).im)

lemma regularizedPair_eq {s : ℂ} (hs1 : s ≠ 1) :
    regularizedPair χ τ n φ s = (s - 1) * pair χ τ n φ s := by
  unfold regularizedPair pair
  simp_rw [regularizedE_eq χ hs1]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by ring)

include hτ hφ ha hs in
lemma analytic_integral (F : ℂ → UpperHalfPlane → ℂ) (hF : ∀ s, Continuous (F s))
    {D : Set ℂ} (hD : IsOpen D) (hA : ∀ z, AnalyticOnNhd ℂ (fun s => F s z) D)
    (hB : ∀ S : Set ℂ, IsCompact S → S ⊆ D → ∀ K : Set UpperHalfPlane, IsCompact K →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ S, ∀ z ∈ K, ‖F s z‖ ≤ B) :
    AnalyticOnNhd ℂ (fun s => ∫ z in cuspStrip,
      conj (PoincareSeries.seed n φ z) * F s (τ z)) D := by
  apply ComplexIntegralHolomorphy.analyticOnNhd_integral
    (fun s z => conj (PoincareSeries.seed n φ z) * F s (τ z))
    (fun s => ((PoincareSeries.continuous_seed n φ hφ).star.mul ((hF s).comp hτ)).aestronglyMeasurable) hD
  · exact ae_of_all _ (fun z => (analyticOnNhd_const.mul (hA (τ z))).differentiableOn)
  · intro S hS hSD
    obtain ⟨B, hB, hb⟩ := hB S hS hSD (τ '' compactStrip a b)
      ((isCompact_compactStrip ha).image hτ)
    refine ⟨fun z => ‖PoincareSeries.seed n φ z‖ * B,
      (ContinuedEisensteinCompact.integrable_seed n φ hφ ha hs).norm.mul_const B, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_cuspStrip] with z hz s hsz
    rw [norm_mul, norm_conj]
    by_cases hzero : φ z.im = 0
    · simp [PoincareSeries.seed, hzero]
    · exact mul_le_mul_of_nonneg_left
        (hb s hsz (τ z) ⟨z, ⟨⟨hz.1, hz.2.le⟩, hs hzero⟩, rfl⟩) (norm_nonneg _)

include hτ hφ ha hs in
lemma analytic_regularizedPair : AnalyticOnNhd ℂ (regularizedPair χ τ n φ) spectralDomain := by
  apply analytic_integral τ hτ n φ hφ ha hs
    (fun s z => regularizedE χ s (z.re, z.im))
    (EisensteinCompactCurve.continuous_regularized χ) isOpen_spectralDomain
    (fun z => analyticOnNhd_regularizedE χ z.im_pos)
  intro S hS hSD K hK
  obtain ⟨c, d, hc, hband⟩ := CompactContinuedEisenstein.height_band hK
  obtain ⟨B, hB, hb⟩ := EisensteinCompactFull.regularized_bound χ hS hSD (b := d) hc
  exact ⟨B, hB, fun s hs z hz => hb s hs (z.re, z.im) (hband z hz)⟩

include hτ hφ ha hs in
lemma analytic_pair_good : AnalyticOnNhd ℂ (pair χ τ n φ) (goodDomain χ) := by
  apply analytic_integral τ hτ n φ hφ ha hs
    (fun s z => continuedE χ s (z.re, z.im))
    (ContinuedEisensteinCompact.continuous_spatial χ) (isOpen_goodDomain χ)
    (fun z => EisensteinCriticalLine.analyticOnNhd_continuedE_good χ z.im_pos)
  intro S hS hSD K hK
  obtain ⟨c, d, hc, hband⟩ := CompactContinuedEisenstein.height_band hK
  obtain ⟨B, hB, hb⟩ := EisensteinCompactFull.good_bound χ hS hSD (b := d) hc
  exact ⟨B, hB, fun s hs z hz => hb s hs (z.re, z.im) (hband z hz)⟩

end DirichletWeylBound.QuadraticCompactPairHolomorphy
