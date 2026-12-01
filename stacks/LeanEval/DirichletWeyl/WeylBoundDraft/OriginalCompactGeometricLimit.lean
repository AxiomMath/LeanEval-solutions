module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCompactTransformLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCommonSpectralDiagonal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCompactGeometricLimit
open Complex MeasureTheory Set Filter PositiveSeedApproximation PositiveHeightCutoff
open OriginalPoincareBessel OriginalFrickeCommonBessel
open scoped Topology ComplexConjugate

/-- The exact compact diagonal-plus-offdiagonal expression, including its genuine height cutoff. -/
def geometry {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (N : ℕ) (hN : 0<N) (f : ℝ→ℂ) (k : ℕ) : ℝ :=
  HyperbolicSeedDiagonal.mass (approximation k f)*(∑i∈s,‖a i‖^2)+
    (CommonBesselGeometry.offDiagonal s (fun i => a i*conj (χ (n i:ZMod q))) n (approximation k f) χ
      (div_pos (one_div_pos.mpr (radius_pos k)) (show (0:ℝ)<N from by exact_mod_cast hN))).re

/-- Fatou transfers the original continuous spectral term to the limit of the literal compact
geometric expressions. The modulus sums retain their actual k-dependent cutoffs. -/
theorem bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2≠1) {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (N : ℕ) (hN : 0<N) (hn : ∀i,0<n i) (hnN : ∀i,n i≤N)
    (hinj : Set.InjOn n (s:Set κ)) {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0))
    (hi : ∀t:ℝ,IntegrableOn (fun y => f y/(y:ℂ)^2*conj (profile (I*(t:ℂ)) 1 y)) (Ioi 0)) :
    (∫⁻t:ℝ,ENNReal.ofReal (ActualFrickeDensity.actualDensity χ t*weight f t*‖heckePolynomial χ s a n t‖^2)) ≤
      liminf (fun k : ℕ => ENNReal.ofReal (2*Real.pi*geometry χ s a n N hN f k)) atTop := by
  apply (OriginalCompactTransformLimit.lintegral_density_le_liminf χ hχ s a n N hN hn hnN hf hi).trans
  refine liminf_le_liminf ?_ (isBoundedUnder_of ⟨0,fun _ => zero_le⟩)
    (isCoboundedUnder_ge_of_le _ (fun _ => le_top))
  apply Eventually.of_forall
  intro k
  have hint := OriginalFrickeCommonBessel.integrable_density χ s a n N hN hn hnN
    (approximation k f) (PositiveSeedApproximation.continuous k hf)
    (one_div_pos.mpr (radius_pos k)) (radius_pos k).le (PositiveSeedApproximation.support k f) hχ
  rw [←ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (fun t =>
    mul_nonneg (mul_nonneg (ActualFrickeDensity.nonneg χ t) (weight_nonneg _ _)) (sq_nonneg _)))]
  apply ENNReal.ofReal_le_ofReal
  have h := OriginalCommonSpectralDiagonal.bound χ hχ s a n N hN hn hnN hinj
    (approximation k f) (PositiveSeedApproximation.continuous k hf)
    (one_div_pos.mpr (radius_pos k)) (radius_pos k).le (PositiveSeedApproximation.support k f)
  rw [mul_comm (2*Real.pi)]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)).mp
  simpa only [geometry,div_eq_mul_inv,mul_comm] using h

end DirichletWeylBound.OriginalCompactGeometricLimit
