module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticEisensteinMajorant
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticMellinContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticPoincareMellin
open Complex Real MeasureTheory Set PoincareSeries NonholomorphicEisenstein PoincareUnfolding
open HyperbolicQuotient PoincareMellinSynthesis
open scoped ContDiff ComplexConjugate

lemma pair_eq_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support ψ ⊆ Icc a b) {s : ℂ} (hs1 : 1 < s.re) :
    ContinuedEisensteinCompact.pair χ 0 ψ s =
      ∫ z in gamma0Domain q, eisenstein χ s z * conj (PoincareSeries.series χ 0 ψ z) := by
  have he (z : UpperHalfPlane) : EisensteinContinuation.continuedE χ s (z.re,z.im) = eisenstein χ s z := by
    rw [EisensteinContinuation.continuedE_eq_eisenstein χ hs1 z.re z.im z.im_pos]
    congr 1
  have hu := poincare_unfold_cuspStrip χ 0 ψ (eisenstein χ s)
    (fun g z => eisenstein_smul χ s g z)
    (seedPair_integrable_cuspStrip 0 ψ (eisenstein χ s) hψ (continuous_eisenstein χ hs1) ha hs)
  have hu' := congrArg (starRingEnd ℂ) hu
  rw [← integral_conj, ← integral_conj] at hu'
  unfold ContinuedEisensteinCompact.pair
  simp_rw [he]
  simpa only [seedPair, map_mul, starRingEnd_self_apply, mul_comm] using hu'.symm

lemma integrable_mixed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b d e : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc d e)
    (c : ℝ) (hc : 1 < c) :
    Integrable (fun p : ℝ × UpperHalfPlane => weight φ c p.1 * eisenstein χ ((c : ℂ) + I * p.1) p.2 *
      conj (PoincareSeries.series χ 0 ψ p.2)) (volume.prod (volume.restrict (gamma0Domain q))) := by
  have hE : Continuous (fun p : ℝ × UpperHalfPlane => eisenstein χ ((c : ℂ) + I * p.1) p.2) := by
    change Continuous ((fun p : UpperHalfPlane × ℂ => eisenstein χ p.2 p.1) ∘
      (fun p : ℝ × UpperHalfPlane => (p.2, (c : ℂ) + I * p.1)))
    apply (NonholomorphicEisenstein.continuousOn_eisenstein χ).comp_continuous (by fun_prop)
    intro p
    simpa using hc
  have hP := continuous_series χ 0 ψ hd (PoincareGram.zero_below_support hψs) hψ
  have hcont := (((continuous_weight φ hφ.continuous ha hφs c).comp continuous_fst).mul hE).mul
    (hP.comp continuous_snd).star
  apply ((integrable_weight φ hφ ha hφs c).norm.mul_prod
    (QuadraticEisensteinMajorant.integrable_original_majorant χ hχ ψ hψ hd hψs c hc)).mono'
    hcont.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p => by
    dsimp only [Pi.mul_apply, Function.comp_apply, Pi.star_apply]
    rw [norm_mul, norm_mul, norm_star]
    calc
      _ = ‖weight φ c p.1‖ * (‖PoincareSeries.series χ 0 ψ p.2‖ *
          ‖eisenstein χ ((c : ℂ) + I * p.1) p.2‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (QuadraticEisensteinMajorant.norm_eisenstein_vertical_le χ hχ c hc p.1 p.2) (norm_nonneg _)) (norm_nonneg _))

/-- Genuine original-domain weak Mellin synthesis, with absolute Fubini and actual compact pairing. -/
lemma gram_mellin {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b d e : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc d e)
    (c : ℝ) (hc : 1 < c) :
    PoincareGram.gram χ 0 0 φ ψ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      weight φ c t * ContinuedEisensteinCompact.pair χ 0 ψ ((c : ℂ) + I * t) := by
  have hi := integrable_mixed χ hχ φ ψ hφ hψ ha hd hφs hψs c hc
  unfold PoincareGram.gram
  simp_rw [PoincareMellinSynthesis.series_inversion χ φ hφ ha hφs c hc]
  calc
    _ = (2 * Real.pi : ℂ)⁻¹ * ∫ z in gamma0Domain q, ∫ t : ℝ,
        weight φ c t * eisenstein χ ((c : ℂ) + I * t) z * conj (PoincareSeries.series χ 0 ψ z) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by dsimp only; rw [integral_mul_const]; ring)
    _ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, ∫ z in gamma0Domain q,
        weight φ c t * eisenstein χ ((c : ℂ) + I * t) z * conj (PoincareSeries.series χ 0 ψ z) := by
      congr 1
      exact (integral_integral_swap hi).symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun t => ?_)
      dsimp only
      simp_rw [mul_assoc]
      rw [integral_const_mul, ← pair_eq_integral χ ψ hψ hd hψs (by simpa using hc)]

end DirichletWeylBound.QuadraticPoincareMellin
