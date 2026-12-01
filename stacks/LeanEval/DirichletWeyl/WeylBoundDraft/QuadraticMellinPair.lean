module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactScalarMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticScatteringRemoval
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticCompactRegularization
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticScatteringMean

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticMellinPair
open Complex MeasureTheory Set PoincareUnfolding
open scoped ComplexConjugate

/-- The actual positive-half-line pairing against a height power. -/
def power (φ : ℝ → ℂ) (s : ℂ) : ℂ := mellin (fun y => conj (φ y)) (s - 1)

lemma support_conj (φ : ℝ → ℂ) : Function.support (fun y => conj (φ y)) = Function.support φ := by
  ext y
  simp

lemma power_kernel (φ : ℝ → ℂ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ (s - 1 - 1) * conj (φ y) = conj (φ y) * (y : ℂ) ^ s / (y : ℂ) ^ 2 := by
  have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  rw [show s - 1 - 1 = s - (2 : ℂ) by ring, cpow_sub _ _ hyC, cpow_ofNat]
  ring

lemma power_eq_integral (φ : ℝ → ℂ) (s : ℂ) :
    power φ s = ∫ y in Ioi (0 : ℝ), conj (φ y) * (y : ℂ) ^ s / (y : ℂ) ^ 2 := by
  unfold power mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simpa only [smul_eq_mul] using power_kernel φ s hy

lemma integrable_power (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) (s : ℂ) :
    IntegrableOn (fun y : ℝ => conj (φ y) * (y : ℂ) ^ s / (y : ℂ) ^ 2) (Ioi 0) := by
  have hi := CompactScalarMellin.convergent (f := fun y => conj (φ y)) (Complex.continuous_conj.comp hφ) ha
    (by rw [support_conj]; exact hs) (s - 1)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simpa only [smul_eq_mul] using power_kernel φ s hy

lemma differentiable_power (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) : Differentiable ℂ (power φ) := by
  exact (CompactScalarMellin.differentiable (f := fun y => conj (φ y)) (Complex.continuous_conj.comp hφ) ha
    (by rw [support_conj]; exact hs)).comp (by fun_prop)

lemma pair_coordinates {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) (s : ℂ) :
    ContinuedEisensteinCompact.pair χ 0 φ s = ∫ y in Ioi (0 : ℝ),
      conj (φ y) / (y : ℂ) ^ 2 * EisensteinContinuation.constantTerm χ s y := by
  let F : UpperHalfPlane → ℂ := fun z => EisensteinContinuation.continuedE χ s (z.re, z.im)
  have hi := (seedPair_integrable_cuspStrip 0 φ F hφ
    (ContinuedEisensteinCompact.continuous_spatial χ s) ha hs)
  have hip : IntegrableOn (fun z => conj (PoincareSeries.seed 0 φ z) * F z) cuspStrip := by
    apply hi.norm.mono' (((PoincareSeries.continuous_seed 0 φ hφ).star.mul
      (ContinuedEisensteinCompact.continuous_spatial χ s)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun z => by simp [seedPair, F])
  rw [ContinuedEisensteinCompact.pair, cuspStrip_integral_coordinates _ hip]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [← QuadraticScatteringMean.integral_continued χ s hy,
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x _
  simp only [complexLift, F, PoincareSeries.seed, Int.cast_zero, zero_mul, Complex.exp_zero,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy,
    UpperHalfPlane.re, UpperHalfPlane.im, Complex.real_smul]
  push_cast
  ring_nf

/-- The exact original compact strip pairing is the sum of two genuine Mellin transforms. -/
lemma pair_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) (s : ℂ) :
    ContinuedEisensteinCompact.pair χ 0 φ s = power φ s +
      (EisensteinContinuation.scatteringFactor χ s * riemannZeta (2 * s - 1)) * power φ (1 - s) := by
  rw [pair_coordinates χ φ hφ ha hs s, power_eq_integral, power_eq_integral,
    ← integral_const_mul, ← integral_add (integrable_power φ hφ ha hs s)
      ((integrable_power φ hφ ha hs (1 - s)).const_mul _)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  unfold EisensteinContinuation.constantTerm
  ring

/-- This formula agrees with the actual compact pairing away from the central removable point. -/
def regularPair (q : ℕ) (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  power φ s + QuadraticScatteringRemoval.scalar q s * power φ (1 - s)

lemma regularPair_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) {s : ℂ} (hs0 : 0 < s.re) (hhalf : s ≠ 1 / 2) :
    regularPair q φ s = ContinuedEisensteinCompact.pair χ 0 φ s := by
  rw [regularPair, QuadraticScatteringRemoval.scalar_eq_actual χ hχ hs0 hhalf,
    pair_eq χ φ hφ ha hs]

lemma regularPair_half (q : ℕ) (hq : q ≠ 0) (φ : ℝ → ℂ) : regularPair q φ (1 / 2) = 0 := by
  rw [regularPair, QuadraticScatteringRemoval.scalar_half q hq,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by ring]
  ring

lemma differentiable_regularPair (q : ℕ) (hq : q ≠ 0) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Icc a b)
    {s : ℂ} (hs0 : 1 / 2 ≤ s.re) (hs1 : s ≠ 1) : DifferentiableAt ℂ (regularPair q φ) s := by
  have hp := differentiable_power φ hφ ha hs
  exact (hp s).add ((QuadraticScatteringRemoval.differentiable_scalar q hq hs0 hs1).mul
    ((hp (1 - s)).comp s (by fun_prop)))

end DirichletWeylBound.QuadraticMellinPair
