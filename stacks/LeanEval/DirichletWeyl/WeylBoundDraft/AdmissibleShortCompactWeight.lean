module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PolynomialCompactWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTest

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortCompactWeight

open Complex MeasureTheory Set Filter CoupledPoissonWeight CoupledPoissonDomination
open CompactCoupledWeight PolynomialCoupledJets
open scoped ContDiff

/-- The original short spectral density, with the GL₂ weights left inside the integral. -/
def spectralFactor (T Δ t : ℝ) : ℂ := (t : ℂ)*AdmissibleShortTest.test T Δ (t : ℂ)

def integrand {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (B : ℝ → ℝ → ℂ) (t : ℝ) (x : Space) : ℂ :=
  spectralFactor T Δ t*spatial φ χ t d c (B t) x

def integrated {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (B : ℝ → ℝ → ℂ) (x : Space) : ℂ := ∫ t, integrand φ χ T Δ d c B t x

lemma continuous_factor (T Δ : ℝ) : Continuous (spectralFactor T Δ) :=
  Complex.continuous_ofReal.mul (AdmissibleShortTest.continuous_real T Δ)

lemma integrable_envelope (T : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    Integrable (fun t : ℝ => ‖spectralFactor T Δ t‖*(1+|t|)^N) := by
  have hi := BesselTransformSmooth.shortTest_allPolynomialMoments T hΔ (N+3)
  have hn (t : ℝ) : ‖spectralFactor T Δ t‖*(1+|t|)^N≤
      (2/(T^2+1/4))*((1+|t|)^(N+3)*‖SpectralTest.shortTest T Δ (t:ℂ)‖) := by
    rw [spectralFactor,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (AdmissibleShortTest.norm_real_le T Δ t) (abs_nonneg t)) (by positivity)).trans
    calc
      _ ≤ (1+|t|)*((2/(T^2+1/4))*(1+|t|)^2*‖SpectralTest.shortTest T Δ (t:ℂ)‖)*(1+|t|)^N := by
        gcongr
        linarith [abs_nonneg t]
      _ = _ := by rw [pow_add];ring
  apply (hi.const_mul (2/(T^2+1/4))).mono'
    ((continuous_factor T Δ).norm.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [] with t
  change ‖‖spectralFactor T Δ t‖*(1+|t|)^N‖≤_
  rw [Real.norm_of_nonneg (by positivity)]
  exact (hn t).trans_eq (by ring)

lemma contDiff_integrand {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q) (T Δ t : ℝ)
    {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0)) : ContDiff ℝ ∞ (integrand φ χ T Δ d c B t) :=
  contDiff_const.mul (contDiff_spatial φ χ t hd hc (B t) (hB t))

/-- All parameter derivatives have genuine integrable short-test envelopes. -/
lemma dominatedJets {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q) (T : ℝ)
    {Δ d c : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → JetsOn (Ici a) B) : DominatedJets (integrand φ χ T Δ d c B) := by
  have hmeas (x : Space) : StronglyMeasurable (fun t => integrand φ χ T Δ d c B t x) :=
    ((continuous_factor T Δ).measurable.mul (measurable_spatial φ χ hd hc B hm x)).stronglyMeasurable
  have hs (t : ℝ) := contDiff_integrand φ χ T Δ t hd hc B hB
  refine ⟨fun k x => (stronglyMeasurable_iteratedFDeriv _ hmeas hs k x).aestronglyMeasurable,?_⟩
  intro k
  obtain ⟨C,N,hC,hh⟩ := PolynomialCompactWeight.spatial_all φ χ hd hc B hB hb k
  refine ⟨fun t => C*(‖spectralFactor T Δ t‖*(1+|t|)^N),
    (integrable_envelope T hΔ N).const_mul C,?_⟩
  intro t x
  have he : integrand φ χ T Δ d c B t = spectralFactor T Δ t • spatial φ χ t d c (B t) := rfl
  rw [he,iteratedFDeriv_const_smul_apply
    ((contDiff_spatial φ χ t hd hc (B t) (hB t)).of_le (by simp)).contDiffAt,norm_smul]
  calc
    _ ≤ ‖spectralFactor T Δ t‖*(C*(1+|t|)^N) :=
      mul_le_mul_of_nonneg_left (hh k le_rfl t x (mem_univ _)) (norm_nonneg _)
    _ = _ := by ring

lemma hasCompactSupport_integrated {q : ℕ} (φ : Cutoff) (χ : DirichletCharacter ℂ q)
    (T Δ d c : ℝ) (B : ℝ → ℝ → ℂ) : HasCompactSupport (integrated φ χ T Δ d c B) := by
  apply φ.compact.mono
  intro x hx h0
  apply hx
  change (∫ t, integrand φ χ T Δ d c B t x) = 0
  simp only [integrand,spatial,h0,Complex.ofReal_zero,zero_mul,mul_zero,integral_zero]

lemma integrable_integrand {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q) (T : ℝ)
    {Δ d c : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → JetsOn (Ici a) B) (x : Space) :
    Integrable (fun t => integrand φ χ T Δ d c B t x) := by
  have hj := dominatedJets φ χ T hΔ hd hc B hB hm hb
  obtain ⟨g,hg,hgF⟩ := hj.2 0
  have hi : Integrable (fun t => iteratedFDeriv ℝ 0 (integrand φ χ T Δ d c B t) x) :=
    hg.mono' (hj.1 0 x) (Eventually.of_forall (fun t => hgF t x))
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Space) ℂ (fun i => Fin.elim0 i)).integrable_comp hi
  change Integrable (fun t : ℝ => iteratedFDeriv ℝ 0 (integrand φ χ T Δ d c B t) x (fun i => Fin.elim0 i)) at h
  simpa only [iteratedFDeriv_zero_apply] using h

lemma contDiff_integrated {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q) (T : ℝ)
    {Δ d c : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → JetsOn (Ici a) B) : ContDiff ℝ ∞ (integrated φ χ T Δ d c B) := by
  have hj := dominatedJets φ χ T hΔ hd hc B hB hm hb
  exact contDiff_integral_of_dominated_jets _ (fun t => contDiff_integrand φ χ T Δ t hd hc B hB) hj.1 hj.2

def schwartz {q : ℕ} [NeZero q] (φ : Cutoff) (χ : DirichletCharacter ℂ q) (T : ℝ)
    {Δ d c : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (hc : 0 < c) (B : ℝ → ℝ → ℂ)
    (hB : ∀ t, ContDiffOn ℝ ∞ (B t) (Ioi 0))
    (hm : ∀ x : ℝ, 0 < x → Measurable (fun t => B t x))
    (hb : ∀ a : ℝ, 0 < a → JetsOn (Ici a) B) : SchwartzMap Space ℂ :=
  (hasCompactSupport_integrated φ χ T Δ d c B).toSchwartzMap
    (contDiff_integrated φ χ T hΔ hd hc B hB hm hb)

end DirichletWeylBound.AdmissibleShortCompactWeight
