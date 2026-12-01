module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringHorizontalReciprocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringHorizontalEuler
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScatteringGammaStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticScatteringScalar
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReciprocalL

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScatteringHorizontalKernel
open Complex Real

/-- The actual full-level meromorphic scattering coefficient off its pole. -/
def base (s : ℂ) : ℂ :=
  (Gammaℝ (2 * s - 1) / Gammaℝ (2 * s)) *
    riemannZeta (2 * s - 1) / riemannZeta (2 * s)

lemma quadratic_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    EisensteinContinuation.scatteringFactor χ s * riemannZeta (2 * s - 1) =
      base s * ((q.totient : ℂ) / (q : ℂ) ^ (2 * s) /
        (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-(2 * s))))) := by
  have hs1 : 2 * s ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hL := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs1
  unfold EisensteinContinuation.scatteringFactor base
  simp only [EisensteinScattering.squareIndicator, hχ, ite_true, one_mul]
  rw [ScatteringGammaStrip.gamma_ratio (by linarith)]
  change _ / DirichletCharacter.LFunctionTrivChar q (2 * s) * _ = _
  rw [hL]
  ring

lemma norm_quadratic_le_base {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖EisensteinContinuation.scatteringFactor χ s * riemannZeta (2 * s - 1)‖ ≤ ‖base s‖ := by
  rw [quadratic_eq χ hχ hs, norm_mul]
  exact (mul_le_mul_of_nonneg_left
    (ScatteringHorizontalEuler.norm_level_factor_le q (NeZero.ne q) (by simp; linarith))
    (norm_nonneg _)).trans_eq (mul_one _)

lemma gammaReal_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) : Gammaℝ s ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
  have hi := congrArg Complex.im hn
  simp at hi
  exact hs hi

lemma base_reflected {s : ℂ} (hs : s.im ≠ 0) :
    base s = (Gammaℝ (2 - 2 * s) / Gammaℝ (2 * s)) *
      riemannZeta (2 - 2 * s) / riemannZeta (2 * s) := by
  have h1 : (2 * s - 1).im ≠ 0 := by simpa using mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hs
  have h2 : (2 - 2 * s).im ≠ 0 := by simpa using neg_ne_zero.mpr (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hs)
  have hz1 : 2 * s - 1 ≠ 0 := by intro h; exact h1 (by rw [h]; simp)
  have hz2 : 2 - 2 * s ≠ 0 := by intro h; exact h2 (by rw [h]; simp)
  have he : Gammaℝ (2 * s - 1) * riemannZeta (2 * s - 1) =
      Gammaℝ (2 - 2 * s) * riemannZeta (2 - 2 * s) := by
    rw [← CompletedZetaScattering.completed_eq_product hz1 (gammaReal_ne_zero_of_im_ne_zero h1),
      ← completedRiemannZeta_one_sub (2 * s - 1),
      show 1 - (2 * s - 1) = 2 - 2 * s by ring,
      CompletedZetaScattering.completed_eq_product hz2 (gammaReal_ne_zero_of_im_ne_zero h2)]
  unfold base
  calc
    _ = (Gammaℝ (2 * s - 1) * riemannZeta (2 * s - 1)) /
        Gammaℝ (2 * s) / riemannZeta (2 * s) := by ring
    _ = _ := by rw [he]; ring

lemma norm_zeta_numerator {s : ℂ} (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 3 / 2)
    (hsim : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 45 * (1 + |s.im|) ^ 2 := by
  have hd : 1 ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    simp only [sub_im, one_im, sub_zero] at h
    exact hsim.trans h
  have hs : s ≠ 1 := by intro h; norm_num [h] at hd
  have hn : ‖s‖ ≤ 2 + |s.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at h
    linarith
  rw [riemannZeta_eq_inv_sub_mul hs, norm_mul, norm_inv]
  calc
    _ ≤ ‖riemannZeta₁ s‖ := by
      simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hd) (norm_nonneg (riemannZeta₁ s))
    _ ≤ 5 * (1 + ‖s‖) ^ 2 := ZetaStripKernel.norm_regularized_le (by linarith)
    _ ≤ 5 * (3 * (1 + |s.im|)) ^ 2 := by gcongr; linarith [abs_nonneg s.im]
    _ = _ := by ring

/-- The horizontal singularity is integrable; its constant is absolute. -/
lemma exists_reciprocal_strip_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ σ t : ℝ,
    1 / 2 < σ → 1 ≤ |t| →
    ‖(riemannZeta (2 * ((σ : ℂ) + I * t)))⁻¹‖ ≤
      C * (1 + (σ - 1 / 2) ^ (-(3 / 4 : ℝ))) * (1 + |t|) := by
  let C := 90 + rightLineMajorant 2
  have hM := rightLineMajorant_nonneg 2
  have hC : 90 ≤ C := by dsimp [C]; linarith
  refine ⟨C, by linarith, ?_⟩
  intro σ t hσ ht
  have hw : 0 ≤ (σ - 1 / 2) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  by_cases hσ1 : σ ≤ 1
  · have h := ScatteringHorizontalReciprocal.norm_inverse (x := 2 * σ - 1) (t := 2 * t)
      (by linarith) (by linarith) (by rw [abs_mul]; norm_num; linarith)
    have he : 1 + ((2 * σ - 1 : ℝ) : ℂ) + I * ((2 * t : ℝ) : ℂ) =
        2 * ((σ : ℂ) + I * t) := by push_cast; ring
    rw [he] at h
    have hp : (2 * σ - 1) ^ (-(3 / 4 : ℝ)) ≤ (σ - 1 / 2) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    calc
      _ ≤ 45 * (2 * σ - 1) ^ (-(3 / 4 : ℝ)) * (1 + |2 * t|) := h
      _ ≤ 45 * (σ - 1 / 2) ^ (-(3 / 4 : ℝ)) * (2 * (1 + |t|)) := by
        gcongr
        rw [abs_mul]
        norm_num
        linarith
      _ ≤ C * (1 + (σ - 1 / 2) ^ (-(3 / 4 : ℝ))) * (1 + |t|) := by
        have hch : 90 * (σ - 1 / 2) ^ (-(3 / 4 : ℝ)) ≤
            C * (1 + (σ - 1 / 2) ^ (-(3 / 4 : ℝ))) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hch (by positivity : 0 ≤ 1 + |t|)]
  · have hσ2 : 1 ≤ σ := le_of_not_ge hσ1
    have h := ReciprocalL.norm_inv_LFunction_le (a := 2) (by norm_num)
      (1 : DirichletCharacter ℂ 1) (s := 2 * ((σ : ℂ) + I * t)) (by simp; linarith)
    simp only [DirichletCharacter.LFunction_modOne_eq] at h
    apply h.trans
    calc
      rightLineMajorant 2 ≤ C := by dsimp [C]; linarith
      _ ≤ C * (1 + (σ - 1 / 2) ^ (-(3 / 4 : ℝ))) := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])

/-- Uniform actual full-level scattering growth across the entire contour strip. -/
lemma exists_base_strip_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ,
    1 / 2 < σ → σ ≤ 5 / 4 → 1 ≤ |t| →
    ‖base ((σ : ℂ) + I * t)‖ ≤
      C * (1 + (σ - 1 / 2) ^ (-(3 / 4 : ℝ))) * (1 + |t|) ^ 3 := by
  obtain ⟨G, hG, hgL, hgR⟩ := ScatteringGammaStrip.exists_gamma_strip_bound
  obtain ⟨R, hR, hr⟩ := exists_reciprocal_strip_bound
  have hG0 : 0 ≤ G := by linarith
  have hR0 : 0 ≤ R := by linarith
  refine ⟨G * 180 * R, by positivity, ?_⟩
  intro σ t hσ hσ1 ht
  have hi : (((σ : ℂ) + I * t)).im ≠ 0 := by
    simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add]
    intro h
    simp [h] at ht
    norm_num at ht
  have bound (u : ℂ) (hu0 : 1 / 2 ≤ u.re) (hu1 : u.re ≤ 3 / 2)
      (hui : |u.im| = 2 * |t|)
      (hgamma : ‖Gammaℝ u / Gammaℝ (2 * ((σ : ℂ) + I * t))‖ ≤ G) :
      ‖(Gammaℝ u / Gammaℝ (2 * ((σ : ℂ) + I * t))) *
          riemannZeta u / riemannZeta (2 * ((σ : ℂ) + I * t))‖ ≤
        G * 180 * R * (1 + (σ - 1 / 2) ^ (-(3 / 4 : ℝ))) * (1 + |t|) ^ 3 := by
    have hz : ‖riemannZeta u‖ ≤ 180 * (1 + |t|) ^ 2 := by
      calc
        _ ≤ 45 * (1 + |u.im|) ^ 2 := norm_zeta_numerator hu0 hu1 (by rw [hui]; linarith)
        _ ≤ 45 * (2 * (1 + |t|)) ^ 2 := by rw [hui]; gcongr; linarith
        _ = _ := by ring
    rw [div_eq_mul_inv, norm_mul, norm_mul]
    calc
      _ ≤ G * (180 * (1 + |t|) ^ 2) *
          (R * (1 + (σ - 1 / 2) ^ (-(3 / 4 : ℝ))) * (1 + |t|)) := by
        exact mul_le_mul (mul_le_mul hgamma hz (norm_nonneg _) hG0)
          (hr σ t hσ ht) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  by_cases hσL : σ ≤ 3 / 4
  · rw [base_reflected hi]
    apply bound
    · simp; linarith
    · simp; linarith
    · simp [abs_mul]
    · exact hgL σ t hσ.le hσL
  · unfold base
    apply bound
    · simp; linarith
    · simp; linarith
    · simp [abs_mul]
    · exact hgR σ t (le_of_not_ge hσL) hσ1

end DirichletWeylBound.ScatteringHorizontalKernel
