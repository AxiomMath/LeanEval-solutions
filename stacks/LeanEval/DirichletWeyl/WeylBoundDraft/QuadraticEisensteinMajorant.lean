module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareMellinSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantVector
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticEisensteinMajorant
open Complex Real MeasureTheory Set PoincareSeries NonholomorphicEisenstein PoincareUnfolding
open HyperbolicQuotient
open scoped ComplexConjugate

lemma term_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ : ℝ → ℂ) (u : LeftCoset q) (z : UpperHalfPlane) :
    term χ 0 φ u z = φ (u.out.val • z).im := by
  rw [term_out]
  simp [matrixTerm, seed, QuadraticConstantVector.nebentypus_one χ hχ]

lemma term_norm_seed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ : ℝ → ℂ) (u : LeftCoset q) (z : UpperHalfPlane) :
    term χ 0 (fun y => (‖φ y‖ : ℂ)) u z = (‖term χ 0 φ u z‖ : ℂ) := by
  rw [term_zero χ hχ, term_zero χ hχ]

lemma norm_series_le_norm_seed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (hs : ∀ y < a, φ y = 0) (z : UpperHalfPlane) :
    ‖PoincareSeries.series χ 0 φ z‖ ≤ ‖PoincareSeries.series χ 0 (fun y => (‖φ y‖ : ℂ)) z‖ := by
  unfold PoincareSeries.series
  simp_rw [term_norm_seed χ hχ]
  rw [← Complex.ofReal_tsum, norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
  exact norm_tsum_le_tsum_norm (summable_norm_term χ 0 φ ha hs z)

lemma summand_real_eq_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (c : ℝ) (u : LeftCoset q) (z : UpperHalfPlane) :
    summand χ (c : ℂ) u z = (‖summand χ (c : ℂ) u z‖ : ℂ) := by
  simp only [summand_canonical, QuadraticConstantVector.nebentypus_one χ hχ, inv_one, one_mul]
  rw [norm_cpow_eq_rpow_re_of_pos ((canonicalRepresentative u).val • z).im_pos, ofReal_re,
    Complex.ofReal_cpow ((canonicalRepresentative u).val • z).im_pos.le]

lemma norm_eisenstein_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (c : ℝ) (z : UpperHalfPlane) :
    ‖eisenstein χ (c : ℂ) z‖ = ∑' u : LeftCoset q, ‖summand χ (c : ℂ) u z‖ := by
  rw [eisenstein_eq_tsum]
  conv_lhs => arg 1; congr; ext u; rw [summand_real_eq_norm χ hχ]
  rw [← Complex.ofReal_tsum, norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]

/-- The actual quadratic Eisenstein series on each convergent vertical line has a height-independent majorant. -/
lemma norm_eisenstein_vertical_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (c : ℝ) (hc : 1 < c) (t : ℝ) (z : UpperHalfPlane) :
    ‖eisenstein χ ((c : ℂ) + I * t) z‖ ≤ ‖eisenstein χ (c : ℂ) z‖ := by
  rw [eisenstein_eq_tsum, norm_eisenstein_real χ hχ]
  have h := norm_tsum_le_tsum_norm (summable_norm_summand χ
    (s := (c : ℂ) + I * t) (by simpa using hc) z)
  simpa only [PoincareMellinSynthesis.norm_summand_vertical] using h

/-- Positive compact-seed unfolding supplies the actual original-domain Fubini majorant. -/
lemma integrable_original_majorant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support ψ ⊆ Icc a b) (c : ℝ) (hc : 1 < c) :
    IntegrableOn (fun z : UpperHalfPlane => ‖PoincareSeries.series χ 0 ψ z‖ *
      ‖eisenstein χ (c : ℂ) z‖) (gamma0Domain q) := by
  have hz : ∀ y < a, ψ y = 0 := by
    intro y hy
    by_contra hn
    exact (not_le_of_gt hy) (hs hn).1
  have hψn : Continuous (fun y => (‖ψ y‖ : ℂ)) := Complex.continuous_ofReal.comp hψ.norm
  have hsn : Function.support (fun y => (‖ψ y‖ : ℂ)) ⊆ Icc a b := by
    intro y hy
    apply hs
    intro h
    apply hy
    simp [h]
  have hE : Continuous (eisenstein χ (c : ℂ)) := continuous_eisenstein χ (by simpa using hc)
  have hu := compact_seed_poincare_unfolding χ 0 (fun y => (‖ψ y‖ : ℂ)) (eisenstein χ (c : ℂ))
    (fun g z => eisenstein_smul χ (c : ℂ) g z) hψn hE ha hsn
  apply hu.1.norm.mono' (((continuous_series χ 0 ψ ha hz hψ).norm.mul hE.norm).aestronglyMeasurable.restrict)
  exact Filter.Eventually.of_forall (fun z => by
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_norm, norm_mul, norm_conj]
    exact mul_le_mul_of_nonneg_right (norm_series_le_norm_seed χ hχ ψ ha hz z) (norm_nonneg _))

end DirichletWeylBound.QuadraticEisensteinMajorant
