module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualProductMellinShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualPrincipalLines
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open scoped Topology ContDiff

lemma coefficient_ne_zero : (((2*π:ℝ)^4:ℂ)⁻¹) ≠ 0 := by
  apply inv_ne_zero
  exact_mod_cast (pow_pos (by positivity : (0:ℝ)<2*π) 4).ne'

/-- The actual plus principal integral is invariant between strong right lines. -/
theorem plus_integral_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ τ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) (hτ : ∀ i, 1 < τ i) :
    (∫ t : Space 4, verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) σ t *
      DualAllPrimes.principal χ (verticalLine σ t)) =
    ∫ t : Space 4, verticalSpectrum (HActualMellin.plusWeight χ T d k e ψ) τ t *
      DualAllPrimes.principal χ (verticalLine τ t) := by
  have h1 := ActualProductMellinShift.plus_sum_eq_mixed_lines hq χ hχ hT hd k e hψ ha hs
    σ (fun _ => 3/4) hσ (by norm_num)
  have h2 := ActualProductMellinShift.plus_sum_eq_mixed_lines hq χ hχ hT hd k e hψ ha hs
    τ (fun _ => 3/4) hτ (by norm_num)
  exact add_right_cancel (mul_left_cancel₀ coefficient_ne_zero (h1.symm.trans h2))

/-- The actual minus principal integral is invariant, preserving the original minus dual sign. -/
theorem minus_integral_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ}
    (hT : 0 < T) (hd : 0 < d) (k : DyadicSeries.Scale) (e : Signs)
    {ψ : Space 4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : Fin 4 → ℝ}
    (ha : ∀ i, 0 < a i) (hs : Function.support ψ ⊆ box a b)
    (σ τ : Fin 4 → ℝ) (hσ : ∀ i, 1 < σ i) (hτ : ∀ i, 1 < τ i) :
    (∫ t : Space 4, verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) σ t *
      DualAllPrimes.principal χ (verticalLine σ t)) =
    ∫ t : Space 4, verticalSpectrum (HActualMellin.minusWeight χ T d k e ψ) τ t *
      DualAllPrimes.principal χ (verticalLine τ t) := by
  have h1 := ActualProductMellinShift.minus_sum_eq_mixed_lines hq χ hχ hT hd k e hψ ha hs
    σ (fun _ => 3/4) hσ (by norm_num)
  have h2 := ActualProductMellinShift.minus_sum_eq_mixed_lines hq χ hχ hT hd k e hψ ha hs
    τ (fun _ => 3/4) hτ (by norm_num)
  exact add_right_cancel (mul_left_cancel₀ coefficient_ne_zero (h1.symm.trans h2))

end DirichletWeylBound.ActualPrincipalLines
