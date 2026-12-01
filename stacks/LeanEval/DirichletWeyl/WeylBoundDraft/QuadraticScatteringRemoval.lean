module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringHorizontalKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticScatteringRemoval
open Complex

/-- A genuine removal of the apparent singularity at the central spectral point. -/
def regularBase (s : ℂ) : ℂ :=
  2 * (Real.sqrt Real.pi : ℂ) * Gamma (s + 1 / 2) / Gamma s *
    riemannZeta (2 * s - 1) / riemannZeta₁ (2 * s)

lemma base_eq_regular {s : ℂ} (hs : 0 < s.re) (hs0 : s ≠ 1 / 2) :
    ScatteringHorizontalKernel.base s = regularBase s := by
  have hz : s - 1 / 2 ≠ 0 := sub_ne_zero.mpr hs0
  have hs1 : 2 * s ≠ 1 := by intro h; apply hs0; linear_combination h / 2
  have hg : Gamma (s + 1 / 2) = (s - 1 / 2) * Gamma (s - 1 / 2) := by
    convert Complex.Gamma_add_one (s - 1 / 2) hz using 1
    congr 1
    ring
  unfold ScatteringHorizontalKernel.base regularBase
  rw [ScatteringGammaStrip.gamma_ratio hs, hg]
  simp only [div_eq_mul_inv]
  rw [inv_riemannZeta_eq_sub_mul_of_ne_one hs1]
  ring

lemma regularBase_half : regularBase (1 / 2) = -1 := by
  have hp : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  unfold regularBase
  norm_num only [show (1 / 2 : ℂ) + 1 / 2 = 1 by ring,
    show 2 * (1 / 2 : ℂ) = 1 by ring, sub_self, Gamma_one,
    Complex.Gamma_one_half_eq, riemannZeta_zero, riemannZeta₁_one]
  rw [← hsqrt]
  field_simp

lemma regularized_zeta_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · simp [hs1, riemannZeta₁_one]
  have hz := riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_eq_inv_sub_mul hs1] at hz
  exact (mul_ne_zero_iff.mp hz).2

lemma differentiable_gamma {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gamma s := by
  apply Complex.differentiableAt_Gamma
  intro n h
  have hi := congrArg Complex.re h
  simp at hi
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- The formula is holomorphic across every critical spectral point, including t=0. -/
lemma differentiable_regularBase {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ regularBase s := by
  have hs0 : 0 < s.re := by linarith
  have htwo : DifferentiableAt ℂ (fun s : ℂ => 2 * s) s := by fun_prop
  have hplus : DifferentiableAt ℂ (fun s : ℂ => Gamma (s + 1 / 2)) s :=
    (differentiable_gamma (s := s + 1 / 2) (by simp; linarith)).comp s (by fun_prop)
  have hminus : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (2 * s - 1)) s := by
    apply (differentiableAt_riemannZeta ?_).comp s (by fun_prop)
    intro h
    apply hs1
    linear_combination h / 2
  unfold regularBase
  exact (((hplus.const_mul _).div (differentiable_gamma hs0) (Gamma_ne_zero_of_re_pos hs0)).mul hminus).div
    ((differentiable_riemannZeta₁ (2 * s)).comp s htwo)
    (regularized_zeta_ne_zero (by simp; linarith))

/-- Keep the literal level-dependent Euler quotient used in the original series. -/
def levelFactor (q : ℕ) (s : ℂ) : ℂ :=
  (q.totient : ℂ) / (q : ℂ) ^ (2 * s) /
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(2 * s))))

lemma levelFactor_half (q : ℕ) (hq : q ≠ 0) : levelFactor q (1 / 2) = 1 := by
  have he := congrArg (fun x : ℝ => (x : ℂ)) (ScatteringEulerFactors.totient_ratio q hq)
  push_cast at he
  have hqn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  unfold levelFactor
  norm_num only [show 2 * (1 / 2 : ℂ) = 1 by ring, cpow_one, cpow_neg_one]
  rw [← he, div_self (div_ne_zero hφ hqn)]

/-- The quadratic scalar with the correct removable central value. -/
def scalar (q : ℕ) (s : ℂ) : ℂ := regularBase s * levelFactor q s

lemma scalar_half (q : ℕ) (hq : q ≠ 0) : scalar q (1 / 2) = -1 := by
  rw [scalar, regularBase_half, levelFactor_half q hq, mul_one]

lemma scalar_eq_actual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) {s : ℂ} (hs : 0 < s.re) (hs0 : s ≠ 1 / 2) :
    scalar q s = EisensteinContinuation.scatteringFactor χ s * riemannZeta (2 * s - 1) := by
  have hs1 : 2 * s ≠ 1 := by intro h; apply hs0; linear_combination h / 2
  have hL := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs1
  rw [scalar, ← base_eq_regular hs hs0]
  unfold ScatteringHorizontalKernel.base levelFactor EisensteinContinuation.scatteringFactor
  simp only [EisensteinScattering.squareIndicator, hχ, ite_true, one_mul]
  rw [ScatteringGammaStrip.gamma_ratio hs]
  change _ = _ / DirichletCharacter.LFunctionTrivChar q (2 * s) * _
  rw [hL]
  ring

lemma scalar_eq_critical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) {t : ℝ} (ht : t ≠ 0) :
    scalar q (EisensteinCriticalDomain.criticalPoint t) = QuadraticScatteringScalar.scalar χ t := by
  rw [scalar_eq_actual χ hχ (by simp) ?_]
  · unfold QuadraticScatteringScalar.scalar
    rw [show 2 * EisensteinCriticalDomain.criticalPoint t - 1 = 2 * I * (t : ℂ) by
      unfold EisensteinCriticalDomain.criticalPoint; ring]
  · intro h
    have hi := congrArg Complex.im h
    simp at hi
    exact ht hi

lemma euler_nonzero (q : ℕ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(2 * s)))) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  obtain ⟨hpos, hb⟩ := ScatteringHorizontalEuler.factor_lower
    (Nat.prime_of_mem_primeFactors hp) (s := 2 * s) (by simp; linarith)
  exact norm_pos_iff.mp (hpos.trans_le hb)

lemma differentiable_levelFactor (q : ℕ) (hq : q ≠ 0) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    DifferentiableAt ℂ (levelFactor q) s := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hd : DifferentiableAt ℂ (fun s : ℂ => (q : ℂ) ^ (2 * s)) s :=
    (show DifferentiableAt ℂ (fun s : ℂ => 2 * s) s by fun_prop).const_cpow (.inl hqC)
  have hp : DifferentiableAt ℂ (fun s : ℂ =>
      ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(2 * s)))) s := by
    apply DifferentiableAt.fun_finsetProd
    intro p hp
    apply (differentiableAt_const (1 : ℂ)).sub
    exact (show DifferentiableAt ℂ (fun s : ℂ => -(2 * s)) s by fun_prop).const_cpow
      (.inl (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))
  unfold levelFactor
  exact ((differentiableAt_const _).div hd (Complex.cpow_ne_zero_iff.mpr (.inl hqC))).div hp (euler_nonzero q hs)

lemma differentiable_scalar (q : ℕ) (hq : q ≠ 0) {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (scalar q) s :=
  (differentiable_regularBase hs hs1).mul (differentiable_levelFactor q hq hs)

/-- At the correct removable value the two genuine constant powers cancel. -/
lemma corrected_mean_half (q : ℕ) (hq : q ≠ 0) (y : ℝ) :
    (y : ℂ) ^ (1 / 2 : ℂ) + scalar q (1 / 2) * (y : ℂ) ^ (1 - (1 / 2 : ℂ)) = 0 := by
  rw [scalar_half q hq, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring]
  ring

lemma norm_scalar_critical_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) (t : ℝ) :
    ‖scalar q (EisensteinCriticalDomain.criticalPoint t)‖ ≤ 1 := by
  by_cases ht : t = 0
  · subst t
    rw [show EisensteinCriticalDomain.criticalPoint 0 = (1 / 2 : ℂ) by
      simp [EisensteinCriticalDomain.criticalPoint]]
    rw [scalar_half q (NeZero.ne q)]
    norm_num
  · rw [scalar_eq_critical χ hχ ht]
    exact QuadraticScatteringScalar.norm_le_one χ hχ t ht

end DirichletWeylBound.QuadraticScatteringRemoval
