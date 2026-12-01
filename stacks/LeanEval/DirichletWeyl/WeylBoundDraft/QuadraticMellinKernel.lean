module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPairBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactScalarMellinDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticMellinKernel
open Complex Real MeasureTheory Set
open scoped ContDiff ComplexConjugate

/-- The literal weak Mellin synthesis integrand after the central removable correction. -/
def kernel (q : ℕ) (φ ψ : ℝ → ℂ) (s : ℂ) : ℂ :=
  mellin φ (-s) * QuadraticMellinPair.regularPair q ψ s

/-- The actual pole-regularized weak synthesis integrand. -/
def completedKernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (φ ψ : ℝ → ℂ) (s : ℂ) : ℂ :=
  mellin φ (-s) * QuadraticPairCompletion.completedPair χ ψ s

lemma weight_one (φ : ℝ → ℂ) : mellin φ (-1) = QuadraticConstantPairing.moment φ := by
  unfold mellin QuadraticConstantPairing.moment
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring, cpow_neg, cpow_ofNat, smul_eq_mul]
  ring

lemma completed_eq_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (φ ψ : ℝ → ℂ) {s : ℂ} (hs : s ≠ 1) :
    completedKernel χ φ ψ s = (s - 1) * kernel q φ ψ s := by
  rw [completedKernel, QuadraticPairCompletion.eq_mul_regularPair χ ψ hs, kernel]
  ring

lemma value_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hψ : Continuous ψ) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support ψ ⊆ Icc a b) :
    completedKernel χ φ ψ 1 = QuadraticConstantPairing.moment φ *
      conj (QuadraticConstantPairing.moment ψ) / (QuadraticConstantVector.covolume q : ℂ) := by
  rw [completedKernel, weight_one, QuadraticPairCompletion.value_one χ hχ ψ hψ ha hs]
  ring

lemma value_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (φ ψ : ℝ → ℂ) :
    completedKernel χ φ ψ (1 / 2) = 0 := by
  rw [completedKernel, QuadraticPairCompletion.value_half, mul_zero]

lemma differentiable_completedKernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) : DifferentiableAt ℂ (completedKernel χ φ ψ) s := by
  exact (((CompactScalarMellin.differentiable hφ ha hφs) (-s)).comp s
    differentiableAt_id.neg).mul
      (QuadraticPairCompletion.differentiable_completedPair χ hχ ψ hψ hc hψs hs)

/-- The actual compact smooth test removes the cubic scattering height growth on horizontal edges. -/
lemma exists_horizontal_bound (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 →
      ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 5 / 4 → 1 ≤ |t| →
        ‖kernel q φ ψ ((σ : ℂ) + I * t)‖ ≤
          C * ScatteringHorizontalBound.weight σ / (1 + |t|) ^ 2 := by
  obtain ⟨A, hA, htest⟩ := CompactScalarMellinDecay.uniform_decay hφ ha hφs (-(5 / 4)) (-(1 / 2)) 5
  obtain ⟨B, hB, hpair⟩ := QuadraticPairBounds.exists_horizontal_bound ψ hψ hc hψs
  refine ⟨A * B, by positivity, ?_⟩
  intro q _ χ hχ σ t hσ hσ1 ht
  have he : -((σ : ℂ) + I * t) = ((-σ : ℝ) : ℂ) + I * ((-t : ℝ) : ℂ) := by push_cast; ring
  have hm : ‖mellin φ (-((σ : ℂ) + I * t))‖ ≤ A / (1 + |t|) ^ 5 := by
    rw [he]
    simpa only [abs_neg] using htest (-σ) ⟨by linarith, by linarith⟩ (-t)
  rw [kernel, norm_mul]
  calc
    _ ≤ (A / (1 + |t|) ^ 5) *
        (B * ScatteringHorizontalBound.weight σ * (1 + |t|) ^ 3) :=
      mul_le_mul hm (hpair q χ hχ σ t hσ hσ1 ht) (norm_nonneg _) (by positivity)
    _ = _ := by
      have hH : (1 + |t|) ≠ 0 := by positivity
      field_simp

end DirichletWeylBound.QuadraticMellinKernel
