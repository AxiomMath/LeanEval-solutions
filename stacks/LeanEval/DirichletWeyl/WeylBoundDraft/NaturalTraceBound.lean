module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalTraceMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalRealCubicMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalTraceBound
open Complex MeasureTheory NaturalMomentComparison
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Genuine positivity of central values is an explicit premise, separate from the proved reality. -/
lemma low_cusp_nonneg (T : ℝ) (hT : 0<T) (B : OriginalCubicSpectralBasis.Basis χ)
    (hp : χ.IsPrimitive) (hsign : ∀ k,0≤(B.central k).re) :
    0≤(∑'k,InfiniteWeightedAFESpectral.cuspMoment T χ B k).re := by
  rw [Complex.re_tsum (InfiniteWeightedAFESpectral.summable_cusp T hT χ B hp).of_norm]
  apply tsum_nonneg
  intro k
  rw [InfiniteWeightedAFESpectral.cuspMoment,OriginalRealCubicMoment.term_real hp B,Complex.ofReal_re]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (OriginalLowSpectralWeight.nonneg T hT (B.positive k)))
    (pow_nonneg (hsign k) _)

lemma short_cusp_nonneg (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : OriginalCubicSpectralBasis.Basis χ)
    (hp : χ.IsPrimitive) (hsign : ∀ k,0≤(B.central k).re) :
    0≤(∑'k,InfiniteWeightedShortAFESpectral.cuspMoment T Δ χ B k).re := by
  rw [Complex.re_tsum (InfiniteWeightedShortAFESpectral.summable_cusp T Δ hΔ hT χ B hp).of_norm]
  apply tsum_nonneg
  intro k
  rw [InfiniteWeightedShortAFESpectral.cuspMoment,OriginalRealCubicMoment.term_real hp B,Complex.ofReal_re]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (OriginalShortSpectralWeight.nonneg T Δ hΔ hT (B.positive k)))
    (pow_nonneg (hsign k) _)

/-- The exact loss from a lower bound on the signed residual in a real trace identity. -/
lemma of_real_trace {G C R M A E : ℝ} (hid : G=C+(2*Real.pi)⁻¹*M+R)
    (hc : 0≤C) (hg : G≤A) (hr : -E≤R) : M≤(2*Real.pi)*(A+E) := by
  have hp : 0<2*Real.pi := by positivity
  have h : (2*Real.pi)⁻¹*M≤A+E := by linarith
  calc
    M=(2*Real.pi)*((2*Real.pi)⁻¹*M) := by field_simp
    _≤_ := mul_le_mul_of_nonneg_left h hp.le

/-- The actual LOW trace bounds its natural moment, retaining the exact signed residual obligation. -/
theorem low_bound (T : ℝ) (hT : 0<T) (B : OriginalCubicSpectralBasis.Basis χ)
    (hp : χ.IsPrimitive) (hχ : χ^2≠1) (hsign : ∀ k,0≤(B.central k).re)
    (A E : ℝ) (hg : (∑'p,InfiniteWeightedAFEConvergence.geometry T χ p).re≤A)
    (hr : -E≤(∑'p,InfiniteWeightedAFEConvergence.residual T hT χ hχ p).re) :
    moment χ (fun t => (SpectralTest.lowTest T (t:ℂ)).re)≤(2*Real.pi)*(A+E) :=
  of_real_trace (NaturalTraceMoment.low_identity χ T hT B hp hχ)
    (low_cusp_nonneg χ T hT B hp hsign) hg hr

/-- The actual NEWshort trace bounds its natural moment, retaining the exact signed residual obligation. -/
theorem short_bound (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (B : OriginalCubicSpectralBasis.Basis χ)
    (hp : χ.IsPrimitive) (hχ : χ^2≠1) (hsign : ∀ k,0≤(B.central k).re)
    (A E : ℝ) (hg : (∑'p,InfiniteWeightedShortAFEConvergence.geometry T Δ χ p).re≤A)
    (hr : -E≤(∑'p,InfiniteWeightedShortAFEConvergence.residual T Δ hΔ hT χ hχ p).re) :
    moment χ (fun t => (AdmissibleShortTest.test T Δ (t:ℂ)).re)≤(2*Real.pi)*(A+E) :=
  of_real_trace (NaturalTraceMoment.short_identity χ T Δ hΔ hT B hp hχ)
    (short_cusp_nonneg χ T Δ hΔ hT B hp hsign) hg hr

end DirichletWeylBound.NaturalTraceBound
