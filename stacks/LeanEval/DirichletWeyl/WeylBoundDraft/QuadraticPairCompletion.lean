module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticMellinPair

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticPairCompletion
open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate

/-- Pole regularization at one combined with the actual removable critical value. -/
def completedPair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (φ : ℝ → ℂ) (s : ℂ) : ℂ :=
  if s = 1 then QuadraticCompactRegularization.pair χ φ 1
  else (s - 1) * QuadraticMellinPair.regularPair q φ s

lemma eq_original {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) {s : ℂ} (hs0 : 1 / 2 < s.re) :
    completedPair χ φ s = QuadraticCompactRegularization.pair χ φ s := by
  by_cases h1 : s = 1
  · subst s
    simp [completedPair]
  · rw [completedPair, ite_eq_right h1, QuadraticCompactRegularization.pair_eq χ φ h1,
      QuadraticMellinPair.regularPair_eq χ hχ φ hφ ha hs (by linarith) ?_]
    intro h
    norm_num [h] at hs0

lemma eq_mul_regularPair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (φ : ℝ → ℂ) {s : ℂ} (hs : s ≠ 1) :
    completedPair χ φ s = (s - 1) * QuadraticMellinPair.regularPair q φ s := by
  simp [completedPair, hs]

lemma differentiable_completedPair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) {s : ℂ} (hs0 : 1 / 2 ≤ s.re) :
    DifferentiableAt ℂ (completedPair χ φ) s := by
  by_cases h1 : s = 1
  · subst s
    have he : completedPair χ φ =ᶠ[𝓝 1] QuadraticCompactRegularization.pair χ φ := by
      have hnh : ∀ᶠ u : ℂ in 𝓝 1, (1 / 2 : ℝ) < u.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      filter_upwards [hnh] with u hu
      exact eq_original χ hχ φ hφ ha hs hu
    have hd := (QuadraticCompactRegularization.analytic_pair χ φ hφ ha hs 1 (by
      change (1 / 2 : ℝ) < (1 : ℂ).re
      norm_num)).differentiableAt
    exact hd.congr_of_eventuallyEq he
  · have he : completedPair χ φ =ᶠ[𝓝 s]
        fun u => (u - 1) * QuadraticMellinPair.regularPair q φ u := by
      filter_upwards [continuousAt_id.eventually_ne h1] with u hu
      exact eq_mul_regularPair χ φ hu
    have hd := (differentiableAt_id.sub_const (1 : ℂ)).mul
      (QuadraticMellinPair.differentiable_regularPair q (NeZero.ne q) φ hφ ha hs hs0 h1)
    exact hd.congr_of_eventuallyEq he

lemma value_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Icc a b) :
    completedPair χ φ 1 = conj (QuadraticConstantPairing.moment φ) /
      (QuadraticConstantVector.covolume q : ℂ) := by
  rw [completedPair, ite_eq_left rfl]
  exact QuadraticCompactRegularization.pair_one χ hχ φ hφ ha hs

lemma value_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (φ : ℝ → ℂ) :
    completedPair χ φ (1 / 2) = 0 := by
  rw [eq_mul_regularPair χ φ (by norm_num),
    QuadraticMellinPair.regularPair_half q (NeZero.ne q), mul_zero]

end DirichletWeylBound.QuadraticPairCompletion
